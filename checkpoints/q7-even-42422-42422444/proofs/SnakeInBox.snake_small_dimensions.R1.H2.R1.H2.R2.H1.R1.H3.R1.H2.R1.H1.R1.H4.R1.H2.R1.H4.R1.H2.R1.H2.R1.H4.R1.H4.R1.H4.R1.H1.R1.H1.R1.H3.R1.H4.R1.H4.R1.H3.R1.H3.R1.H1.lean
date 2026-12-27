import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s39339 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 7674737329858134196246) (lf 57349)) (node (lf 35736342732825) (lf 125353654517846) (lf 35736342732825) (lf 35736342732825)) (node (lf 855786745484361882) (lf 8634112148975479734316) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 127558718357668) (lf 1044917586049024008) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 79174032212100) (lf 3219847) (lf 7305766425083811184672) (lf 79174032212100)) (node (lf 11745419427) (lf 1026919677798285336) (lf 11745419427) (lf 11745419427)) (node (lf 13624729795) (lf 8486340043499488362550) (lf 13624729795) (lf 13624729795)) (node (lf 13503516619794991923246) (lf 8191237149027105013768) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14026940553) (lf 85771236081692) (lf 8191291214212866113584) (lf 14026940553)) (node (lf 97318390292621) (lf 8412490002516081475612) (lf 97318390292621) (lf 97318390292621)) (node (lf 13960249484) (lf 8486529196882861523002) (lf 13960249484) (lf 13960249484)) (node (lf 16510730430) (lf 7453250294686092181516) (lf 16510730430) (lf 16510730430))) (node (node (lf 85231410240267290920763402) (lf 1026920779927552054) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12282388643) (lf 1026906485001322524) (lf 12282388643) (lf 12282388643)) (node (lf 6376087579) (lf 125352379449430) (lf 6376087579) (lf 6376087579)) (node (lf 3309861) (lf 7674701299961603538964) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335429) (lf 3195229) (lf 828753601236353050) (lf 1335429)) (node (lf 2885984291) (lf 119855828107354) (lf 2885984291) (lf 2885984291)) (node (lf 35738356211759) (lf 837768492509249588) (lf 35738356211759) (lf 35738356211759)) (node (lf 135805324288199) (lf 7674566185375712411656) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 86321394720901) (lf 98959536357387) (lf 127555698196516) (lf 86321394720901)) (node (lf 15637733513) (lf 102259413696536) (lf 15637733513) (lf 15637733513)) (node (lf 1613957) (lf 1053942375476953142) (lf 1613957) (lf 1613957)) (node (lf 8855513644349823500462) (lf 6272559594774731063308) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161191059) (lf 1026915279751708683) (lf 1071971072872398928) (lf 14161191059)) (node (lf 7449468971) (lf 6863008536317934354460) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 981890277923536960) (lf 13893198023) (lf 13893198023)) (node (lf 3547567) (lf 6051207677487115059220) (lf 3547567) (lf 3547567))) (node (node (lf 8043618172539877081226) (lf 981886982677020730) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 828761849185206420) (lf 8855247897879028072492) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 52232909938719) (lf 1035953266674679908) (lf 52232909938719) (lf 52232909938719)) (node (lf 3457325) (lf 7231817313704694988822) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3408231) (lf 7674737332057157451802) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 1080992560946429963) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819292319) (lf 981883680853655604) (lf 12819292319) (lf 12819292319)) (node (lf 15638257893) (lf 7231871349203642138632) (lf 15638257893) (lf 15638257893))) (node (node (lf 1187979) (lf 128652189450264) (lf 127555698212902) (lf 1187979)) (node (lf 1044936280432214152) (lf 119852807815192) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 126457193447558) (lf 8855464076158700388406) (lf 126457193447558) (lf 126457193447558)) (node (lf 974931) (lf 6493929530858903093260) (lf 974931) (lf 974931))) (node (node (lf 10537312403) (lf 98965106786356) (lf 10537312403) (lf 10537312403)) (node (lf 62126769446959) (lf 8633913981795782049820) (lf 62126769446959) (lf 62126769446959)) (node (lf 1974481) (lf 1035933475465379904) (lf 1974481) (lf 1974481)) (node (lf 3244303) (lf 6051252713483388846100) (lf 3244303) (lf 3244303))) (node (node (lf 10537361557) (lf 981890277923356683) (lf 10537361557) (lf 10537361557)) (node (lf 135802102669463) (lf 8486340038001930223660) (lf 135802102669463) (lf 135802102669463)) (node (lf 1859683) (lf 7231754255613330292744) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 6272631657866327261206) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3457393) (lf 1044928582776078368) (lf 1105927)) (node (lf 11611185285) (lf 85769960259608) (lf 11611185285) (lf 11611185285)) (node (lf 12953526433) (lf 981883682867068980) (lf 12953526433) (lf 12953526433)) (node (lf 130857656139946) (lf 7674638242969750470664) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1140957193) (lf 85766739034119) (lf 1044943976610185258) (lf 1140957193)) (node (lf 6862972516324592599178) (lf 1035953265466703896) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291233317385788735498) (lf 1026922976333332538) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147447) (lf 6272613637970259607564) (lf 8121147447) (lf 8121147447))) (node (node (lf 100615985488019) (lf 1080962874132037643) (lf 100615985488019) (lf 100615985488019)) (node (lf 16174817457) (lf 1080949679992668188) (lf 16174817457) (lf 16174817457)) (node (lf 1613973) (lf 1080989262411497544) (lf 1613973) (lf 1613973)) (node (lf 3162395) (lf 7305658332095684329492) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 119855827861576) (lf 6375596055) (lf 6375596055)) (node (lf 12953526453) (lf 94566053642284) (lf 12953526453) (lf 12953526453)) (node (lf 15772442787) (lf 7674512142180183867400) (lf 15772442787) (lf 15772442787)) (node (lf 3473729) (lf 7674638250666331865110) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548869) (lf 3211601) (lf 1044957169407737878) (lf 548869)) (node (lf 10625473221738958618640) (lf 128649974693899) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1532061) (lf 6863008549512073887796) (lf 1532061) (lf 1532061)) (node (lf 61029808136231) (lf 828747002958528520) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 352267) (lf 94567060045835) (lf 8191237162221244547104) (lf 352267)) (node (lf 15503581351) (lf 98964099989528) (lf 15503581351) (lf 15503581351)) (node (lf 15235375299) (lf 864791188845625398) (lf 15235375299) (lf 15235375299)) (node (lf 132507192090799) (lf 8191246156226359771144) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7674638256168252833928) (lf 819749693805658123) (lf 936853188446388286) (lf 7674638256168252833928)) (node (lf 11879686309) (lf 774704905868115996) (lf 11879686309) (lf 11879686309)) (node (lf 6376005711) (lf 8634112156672061128762) (lf 6376005711) (lf 6376005711)) (node (lf 3162371) (lf 7231916387398939181068) (lf 3162371) (lf 3162371))) (node (node (lf 120407194837147) (lf 1053942377423388726) (lf 120407194837147) (lf 120407194837147)) (node (lf 6863008549520194945170) (lf 8855491083462813499420) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12765570287405265141786) (lf 128650914381910) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227943) (lf 7453376399873705295892) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3244383) (lf 7305676349792728727578) (lf 1204363)) (node (lf 3422871587) (lf 1035953267949748324) (lf 3422871587) (lf 3422871587)) (node (lf 11732417495893667069982) (lf 8633913994989921583156) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 127008828350631) (lf 6272631650169745866760) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11610988677) (lf 102263909990424) (lf 7674737337554715590692) (lf 11610988677)) (node (lf 12416491657) (lf 1035930175722176536) (lf 12416491657) (lf 12416491657)) (node (lf 47833655337027) (lf 1026920777310191670) (lf 47833655337027) (lf 47833655337027)) (node (lf 202317723713584) (lf 7231790286609372577804) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12013756563) (lf 1053936877918584843) (lf 7674728344649111994430) (lf 12013756563)) (node (lf 11879702699) (lf 8043600157037493141532) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 1080969471202082880) (lf 16040714439) (lf 16040714439)) (node (lf 3227913) (lf 7231799298206673846292) (lf 3227913) (lf 3227913))) (node (node (lf 2214830107) (lf 1053944574500093963) (lf 2214830107) (lf 2214830107)) (node (lf 65424633159703) (lf 819749695013699628) (lf 65424633159703) (lf 65424633159703)) (node (lf 12913148743045081579550) (lf 1053968764695822438) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244337) (lf 6051252714582900473878) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3391851) (lf 7010501426313609642016) (lf 4630814725)) (node (lf 55528894275619) (lf 131949449314315) (lf 55528894275619) (lf 55528894275619)) (node (lf 175926223028272) (lf 1080962874132201524) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925227) (lf 1044926382142177288) (lf 1925227) (lf 1925227))) (node (node (lf 1695889) (lf 9329115160) (lf 7674728331454972461094) (lf 1695889)) (node (lf 58827831877675) (lf 131948912115736) (lf 58827831877675) (lf 58827831877675)) (node (lf 40136939708425) (lf 1035927977907241014) (lf 40136939708425) (lf 40136939708425)) (node (lf 679987) (lf 7453160222693544607756) (lf 679987) (lf 679987))) (node (node (lf 12147925125) (lf 98961818288139) (lf 12147925125) (lf 12147925125)) (node (lf 11215908654132681342992) (lf 864776896133988380) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 125351037157448) (lf 1728595) (lf 1728595)) (node (lf 3178773) (lf 828750302298767380) (lf 3178773) (lf 3178773))) (node (node (lf 10805813389) (lf 1035933474257109003) (lf 10805813389) (lf 10805813389)) (node (lf 135802505322663) (lf 864785691287486508) (lf 135802505322663) (lf 135802505322663)) (node (lf 6778806307) (lf 1044912088490803208) (lf 6778806307) (lf 6778806307)) (node (lf 3506491) (lf 8191093041535610290198) (lf 3506491) (lf 3506491)))) (node (node (node (lf 581639) (lf 3473779) (lf 7674638256163890004000) (lf 581639)) (node (lf 15369281669) (lf 94562832187416) (lf 15369281669) (lf 15369281669)) (node (lf 1597507) (lf 1026919679140855860) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 882806691161735176) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 85771235803164) (lf 891813893100847152) (lf 2214731785)) (node (lf 8633913991695749628042) (lf 1053968763756265496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15772246211) (lf 102262635036730) (lf 15772246211) (lf 15772246211)) (node (lf 2023655) (lf 8191075021639542636556) (lf 2023655) (lf 2023655))) (node (node (lf 100066162565254) (lf 98965375615028) (lf 100066162565254) (lf 100066162565254)) (node (lf 1466419) (lf 1035913683047989276) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 126451891093576) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293467) (lf 7453250299084138692628) (lf 3293467) (lf 3293467))) (node (node (lf 12819112095) (lf 125351037042699) (lf 12819112095) (lf 12819112095)) (node (lf 1414164371814629418) (lf 1053936877918928940) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 195719848542276) (lf 5682272789415183171592) (lf 195719848542276) (lf 195719848542276)) (node (lf 3227973) (lf 891813891356016662) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 6493974574551758274586) (lf 548875)) (node (lf 12953329823) (lf 1026940568519524359) (lf 12953329823) (lf 12953329823)) (node (lf 1482925) (lf 8043600170231632674868) (lf 1482925) (lf 1482925)) (node (lf 13208400238163494748198) (lf 8191047997842755108872) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1400971) (lf 126452897726475) (lf 1044943975939096608) (lf 1400971)) (node (lf 8486322024707295297670) (lf 100061329932312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55530236715013) (lf 8486367065097252634678) (lf 55530236715013) (lf 55530236715013)) (node (lf 16175194287) (lf 8191291192222633558024) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422724115) (lf 864785690750451723) (lf 999906881764573252) (lf 3422724115)) (node (lf 792728653582860428) (lf 810733699665920028) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 1080966173204283450) (lf 7449731147) (lf 7449731147)) (node (lf 3260675) (lf 936849886958714892) (lf 3260675) (lf 3260675))) (node (node (lf 102815008776339) (lf 100064618807350) (lf 102815008776339) (lf 102815008776339)) (node (lf 169328347856916) (lf 6862999537914772619308) (lf 169328347856916) (lf 169328347856916)) (node (lf 122060489244874) (lf 8855464095949909688410) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162411) (lf 7674755343157132083220) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3514795) (lf 7453277323980437848090) (lf 1597587)) (node (lf 11476967587) (lf 125353386246244) (lf 11476967587) (lf 11476967587)) (node (lf 12953575599) (lf 864790090273521716) (lf 12953575599) (lf 12953575599)) (node (lf 135805189808295) (lf 7305649318299359805448) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385041) (lf 9060401176) (lf 828759099599880230) (lf 385041)) (node (lf 15637881009) (lf 105557948629016) (lf 15637881009) (lf 15637881009)) (node (lf 56630687899719) (lf 100063611895862) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507191877809) (lf 8191020978444014092300) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 15944596496403) (lf 94566053412875) (lf 1044943978355015748) (lf 15944596496403)) (node (lf 11745452199) (lf 8855256896282189807644) (lf 11745452199) (lf 11745452199)) (node (lf 62127843385361) (lf 8634058116775067467840) (lf 62127843385361) (lf 62127843385361)) (node (lf 3178765) (lf 1044917586854330388) (lf 3178765) (lf 3178765))) (node (node (lf 2214830101) (lf 102263910498362) (lf 2214830101) (lf 2214830101)) (node (lf 11437512780695877238806) (lf 8486322023603420708908) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827023) (lf 5534653800828964536328) (lf 1827023) (lf 1827023)) (node (lf 3391797) (lf 828750302432985110) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221568645) (lf 3162479) (lf 7231871362397781671968) (lf 13221568645)) (node (lf 55528894275589) (lf 837755296490422296) (lf 55528894275589) (lf 55528894275589)) (node (lf 175926222913568) (lf 1035926877187522612) (lf 175926222913568) (lf 175926222913568)) (node (lf 1630363545428901930) (lf 7305676339897124077576) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1302663) (lf 810733698323546119) (lf 8191246172719034187814) (lf 1302663)) (node (lf 90068884532267569981440010) (lf 126450683002904) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1477220814650114056) (lf 864793387868880954) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2023603) (lf 5903651734897633214476) (lf 2023603) (lf 2023603))) (node (node (lf 30238650343447) (lf 981883684142137396) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030849709) (lf 8633941003393546321948) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794259) (lf 8053768264) (lf 1794259) (lf 1794259)) (node (lf 3211543) (lf 8191075026037589147668) (lf 3211543) (lf 3211543))) (node (node (lf 2214846491) (lf 1080969471201902603) (lf 2214846491) (lf 2214846491)) (node (lf 9076653869361651925158) (lf 8486367059599694495788) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504023779) (lf 6051198663690790535176) (lf 15504023779) (lf 15504023779)) (node (lf 3244351) (lf 7674593214670058078230) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1630343) (lf 3375481) (lf 855785095008075808) (lf 1630343)) (node (lf 30239724199971) (lf 1053936877918584856) (lf 30239724199971) (lf 30239724199971)) (node (lf 6644342851) (lf 8855491096656953032756) (lf 6644342851) (lf 6644342851)) (node (lf 62129856897103) (lf 999900281473581064) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5436088337) (lf 1035913683047514123) (lf 7305766433879904206896) (lf 5436088337)) (node (lf 24741897609229) (lf 131949449314328) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027415749) (lf 1053944574500323386) (lf 14027415749) (lf 14027415749)) (node (lf 25233924214) (lf 1044925282898968588) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143619768329) (lf 864791188308672523) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187603) (lf 8412697168098940895260) (lf 3557187603) (lf 3557187603)) (node (lf 65426780905495) (lf 1026940568519524438) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178785) (lf 7674638249566820237332) (lf 3178785) (lf 3178785))) (node (node (lf 14966579355) (lf 131950455947336) (lf 14966579355) (lf 14966579355)) (node (lf 12819325099) (lf 8486484153190006341676) (lf 12819325099) (lf 12819325099)) (node (lf 195719848296484) (lf 6272568599774962565128) (lf 195719848296484) (lf 195719848296484)) (node (lf 3227975) (lf 1071957876451164182) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 828752501724708890) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 1035947770391609434) (lf 12953329809) (lf 12953329809)) (node (lf 1564735) (lf 8855256909476329340980) (lf 1564735) (lf 1564735)) (node (lf 128108608643239) (lf 828750301493461000) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 9887580933094851559428) (lf 94567060045848) (lf 7305658340891777351716) (lf 9887580933094851559428)) (node (lf 12416589991) (lf 1053942375476805656) (lf 12416589991) (lf 12416589991)) (node (lf 1614019) (lf 100061330079798) (lf 1614019) (lf 1614019)) (node (lf 16040943823) (lf 5682263784414951669772) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570224147) (lf 94563771711499) (lf 127556637884486) (lf 5570224147)) (node (lf 4228259887) (lf 8486313007608072929308) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 1035933474257174592) (lf 14027448523) (lf 14027448523)) (node (lf 3350935) (lf 7674737324360576057356) (lf 3350935) (lf 3350935))) (node (node (lf 6862900449933387776138) (lf 102263641784378) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416622757) (lf 8043591158634331406380) (lf 12416622757) (lf 12416622757)) (node (lf 745501) (lf 1053962167626055770) (lf 745501) (lf 745501)) (node (lf 3309867) (lf 8781587009179482718228) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3457381) (lf 999900282681540634) (lf 1409359877)) (node (lf 12013854883) (lf 1080990361923141643) (lf 12013854883) (lf 12013854883)) (node (lf 12819325111) (lf 8633941016587685855284) (lf 12819325111) (lf 12819325111)) (node (lf 9076843046387410583718) (lf 6272640657369000624136) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 385055) (lf 119856096296984) (lf 891813892429758502) (lf 385055)) (node (lf 1044936280432230564) (lf 1053947873035026456) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 98531217821735768226848774) (lf 8855419040162426601526) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132507124760752) (lf 5903633720499123699724) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 29138736029701) (lf 837768490630152203) (lf 8191291226307494019142) (lf 29138736029701)) (node (lf 16040452263) (lf 837755298369716252) (lf 16040452263) (lf 16040452263)) (node (lf 12396716465226540187664) (lf 8634103152771341254720) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3293453) (lf 7305604288900155785236) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397525) (lf 105562176667712) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015777091751) (lf 837764093523214380) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827025) (lf 6124949611188743929864) (lf 1827025) (lf 1827025)) (node (lf 3522869) (lf 7674566193072293806102) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074183301) (lf 3342703) (lf 1044926383752790048) (lf 11074183301)) (node (lf 11611185315) (lf 1026906483658555416) (lf 11611185315) (lf 11611185315)) (node (lf 106115691389105) (lf 8412697181293080428596) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407411962027) (lf 1044928581165465608) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695903) (lf 837755296490422279) (lf 891813892698193962) (lf 1695903)) (node (lf 129204227498147) (lf 1035947767908483096) (lf 129204227498147) (lf 129204227498147)) (node (lf 58829979607107) (lf 8486367067296275890234) (lf 58829979607107) (lf 58829979607107)) (node (lf 135255098540210) (lf 828747003226963980) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 84023517438318590189256710) (lf 1053941275965161479) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16174686381) (lf 981870486714122268) (lf 16174686381) (lf 16174686381)) (node (lf 14698569875) (lf 1080983764853276744) (lf 14698569875) (lf 14698569875)) (node (lf 3326231) (lf 7305649324896429572116) (lf 3326231) (lf 3326231))) (node (node (lf 2080595991) (lf 5771952135) (lf 2080595991) (lf 2080595991)) (node (lf 9076653868811560468630) (lf 94563771940908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772475619) (lf 7010429355525432049672) (lf 15772475619) (lf 15772475619)) (node (lf 3350935) (lf 7453250300183650320406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3473785) (lf 936849888300892192) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 864790088797028376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13356277955) (lf 837769591081353270) (lf 13356277955) (lf 13356277955)) (node (lf 13503521126143666995278) (lf 7305766411889671651336) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 11879456909) (lf 1053928084040663068) (lf 1044942877501194288) (lf 11879456909)) (node (lf 1351104630041640972) (lf 7084324429206577840156) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13960298692) (lf 8486484160886587736122) (lf 13960298692) (lf 13960298692)) (node (lf 16577847487) (lf 6494019602851450667020) (lf 16577847487) (lf 16577847487))) (node (node (lf 1261025489527685128) (lf 981884783385329718) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12550840499) (lf 981870488727535644) (lf 12550840499) (lf 12550840499)) (node (lf 12618104422856248573974) (lf 119854821228630) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326241) (lf 936849887495585812) (lf 3326241) (lf 3326241))) (node (node (lf 8191210140627843104918) (lf 119855827861590) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911276715) (lf 8486529189186280128556) (lf 105015911276715) (lf 105015911276715)) (node (lf 128108474179749) (lf 7305586267904576503816) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457353) (lf 7674728322658879438870) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 90117) (lf 3260747) (lf 8191246163922941165590) (lf 90117)) (node (lf 35736342732817) (lf 126452897726550) (lf 35736342732817) (lf 35736342732817)) (node (lf 1581243) (lf 1035922480349102124) (lf 1581243) (lf 1581243)) (node (lf 1892455) (lf 5903651732698609958920) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3416479) (lf 1044939577892519968) (lf 1138699)) (node (lf 12282290339) (lf 1035926877187244056) (lf 12282290339) (lf 12282290339)) (node (lf 14161600707) (lf 8633913996089433210934) (lf 14161600707) (lf 14161600707)) (node (lf 132507192090855) (lf 1044942874816839688) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879587985) (lf 810742494416699403) (lf 1044949474571059248) (lf 11879587985)) (node (lf 11611234469) (lf 8486276978811053899804) (lf 11611234469) (lf 11611234469)) (node (lf 1695823) (lf 8634103149472806371386) (lf 1695823) (lf 1695823)) (node (lf 16510599358) (lf 7674611223571009454092) (lf 16510599358) (lf 16510599358))) (node (node (lf 85232590831888008332066826) (lf 1035927976698888199) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12282388627) (lf 8634112140179386712092) (lf 12282388627) (lf 12282388627)) (node (lf 6107521051) (lf 1080990361923141718) (lf 6107521051) (lf 6107521051)) (node (lf 3326245) (lf 1044939577087213588) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597573) (lf 3342685) (lf 7305658335394219212826) (lf 1597573)) (node (lf 3422855203) (lf 119854821228555) (lf 3422855203) (lf 3422855203)) (node (lf 35738356211743) (lf 8043618184630142189620) (lf 35738356211743) (lf 35738356211743)) (node (lf 128108608413863) (lf 8191075019440519381000) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10537279629) (lf 98965375057944) (lf 7305766427282834440228) (lf 10537279629)) (node (lf 12416589989) (lf 102260353220632) (lf 12416589989) (lf 12416589989)) (node (lf 15369543813) (lf 1080963973643829302) (lf 15369543813) (lf 15369543813)) (node (lf 1974385) (lf 6493920523659648335884) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 1026915282369413164) (lf 127558248497246) (lf 10403111059)) (node (lf 4228243495) (lf 7084369465202851627036) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 1026926274868330560) (lf 14966972619) (lf 14966972619)) (node (lf 3383707) (lf 6124994653782087483412) (lf 3383707) (lf 3383707))) (node (node (lf 1286173) (lf 1026922976333217799) (lf 1286173) (lf 1286173)) (node (lf 1499191) (lf 810742498980167724) (lf 1499191) (lf 1499191)) (node (lf 12913148743045081579550) (lf 8855491123045232099428) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522861) (lf 7305604289999667413014) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630618117) (lf 3424615) (lf 1044943975536443418) (lf 4630618117)) (node (lf 1351717) (lf 128651921129578) (lf 1351717) (lf 1351717)) (node (lf 7084410014100092207262) (lf 1026919677798449204) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16175145191) (lf 7305658325498614562824) (lf 16175145191) (lf 16175145191))) (node (node (lf 1187975) (lf 131950455947288) (lf 1071957877524906022) (lf 1187975)) (node (lf 1400875) (lf 125351037042712) (lf 1400875) (lf 1400875)) (node (lf 126457663250566) (lf 1026920778652483638) (lf 126457663250566) (lf 126457663250566)) (node (lf 974899) (lf 828744804203675660) (lf 974899) (lf 974899))) (node (node (lf 12147925139) (lf 98965375221812) (lf 12147925139) (lf 12147925139)) (node (lf 35737416605713) (lf 8855274910680699322396) (lf 35737416605713) (lf 35737416605713)) (node (lf 1712273) (lf 1053947873974894656) (lf 1712273) (lf 1712273)) (node (lf 3260687) (lf 6125039689778361270292) (lf 3260687) (lf 3260687))) (node (node (lf 10537361549) (lf 981890281211904064) (lf 10537361549) (lf 10537361549)) (node (lf 105015642841255) (lf 8633913990591875072044) (lf 105015642841255) (lf 105015642841255)) (node (lf 6913040483) (lf 7305541231908302716936) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 6493992586751244533782) (lf 3391803) (lf 3391803)))) (node (node (node (lf 73735) (lf 3482023) (lf 7231916398394055458848) (lf 73735)) (node (lf 15369347237) (lf 810742494416699416) (lf 15369347237) (lf 15369347237)) (node (lf 12953460897) (lf 8486529193584326639668) (lf 12953460897) (lf 12953460897)) (node (lf 130857655943338) (lf 8191147077034557440008) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 2214731789) (lf 85770967253020) (lf 7674755355251759988778) (lf 2214731789)) (node (lf 8633859947400709554314) (lf 1053967664244621336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698537163) (lf 1035930175722291258) (lf 14698537163) (lf 14698537163)) (node (lf 7986798679) (lf 828750301761896460) (lf 7986798679) (lf 7986798679))) (node (node (lf 819742003734659206) (lf 1080962875944468532) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16174686353) (lf 85769960620060) (lf 16174686353) (lf 16174686353)) (node (lf 14094467220) (lf 125352379449416) (lf 14094467220) (lf 14094467220)) (node (lf 3195163) (lf 7674593213570546450452) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 119856096297032) (lf 6375858207) (lf 6375858207)) (node (lf 105565532897460) (lf 981879282807259180) (lf 105565532897460) (lf 105565532897460)) (node (lf 8634112179769926238370) (lf 8191020976244990836744) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522881) (lf 1044931880639922198) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548871) (lf 3244369) (lf 6051252716781923729434) (lf 548871)) (node (lf 10625612834976808796176) (lf 131950455947350) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1581237) (lf 7084369478396991160372) (lf 1581237) (lf 1581237)) (node (lf 65427854647335) (lf 7231817306008113594376) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 614411) (lf 100064618266635) (lf 1044942876427452448) (lf 614411)) (node (lf 15503646887) (lf 837769590141796376) (lf 15503646887) (lf 15503646887)) (node (lf 8338874188302428700867) (lf 864791189785149494) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175194343) (lf 1044943974328483848) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 819749699509993516) (lf 127556101013566) (lf 1204243)) (node (lf 97318390243469) (lf 6715425576528734748700) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 1035930176930496570) (lf 7449747535) (lf 7449747535)) (node (lf 3187075) (lf 1044931879968833548) (lf 3187075) (lf 3187075))) (node (node (lf 102814874558611) (lf 1053942375476805643) (lf 102814874558611) (lf 102814874558611)) (node (lf 1482805) (lf 1053928082765594652) (lf 1482805) (lf 1482805)) (node (lf 122610245066907) (lf 131949449314390) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 7674737328758622568468) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 3277151) (lf 7453250302382673575962) (lf 1335435)) (node (lf 6644097059) (lf 1053967664244621323) (lf 6644097059) (lf 6644097059)) (node (lf 11732412989545260630046) (lf 8855274923874838855732) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 135805726941383) (lf 6493992579054663139336) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11611119757) (lf 105562176487448) (lf 1044943976207532068) (lf 11611119757)) (node (lf 15637880997) (lf 1053944574500093976) (lf 15637880997) (lf 15637880997)) (node (lf 56629748359235) (lf 1035927976699150390) (lf 56629748359235) (lf 56629748359235)) (node (lf 202317723467824) (lf 7305577262904345001996) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14161240211) (lf 1053936880133685292) (lf 7674737351848366751806) (lf 14161240211)) (node (lf 11879702695) (lf 8412535038512355262492) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 105561170034752) (lf 16040845519) (lf 16040845519)) (node (lf 3260681) (lf 7305586274501646270484) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 1080966172666970123) (lf 15944730714125) (lf 15944730714125)) (node (lf 11437260579116744491030) (lf 819749695953223724) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14967070927) (lf 1080990362460094566) (lf 14967070927) (lf 14967070927)) (node (lf 3260721) (lf 6125039690877872898070) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9463472261) (lf 3441003) (lf 7305649331493499338784) (lf 9463472261)) (node (lf 29140078338053) (lf 774704900767711256) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926223028256) (lf 98964100153396) (lf 175926223028256) (lf 175926223028256)) (node (lf 61030076604459) (lf 6494019600652427411464) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302667) (lf 774704900767711239) (lf 8191237165519779430438) (lf 1302667)) (node (lf 90067113590792198824411146) (lf 8053653528) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453641) (lf 8855491097756464660534) (lf 44535120453641) (lf 44535120453641)) (node (lf 1666396739890462770) (lf 7674521151578461880332) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 810733704834072708) (lf 981883680853491719) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11216124826914795126800) (lf 8043645193033766928412) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107619411) (lf 126450683002952) (lf 6107619411) (lf 6107619411)) (node (lf 3195157) (lf 7231844334202947633172) (lf 3195157) (lf 3195157))) (node (node (lf 10537312397) (lf 1053947873035026439) (lf 10537312397) (lf 10537312397)) (node (lf 135802505322647) (lf 864785692227010604) (lf 135802505322647) (lf 135802505322647)) (node (lf 7181492323) (lf 5534689829625983565832) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 828753600967917590) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122439) (lf 3506547) (lf 8191147090228696973344) (lf 1122439)) (node (lf 125905692565637) (lf 981879282806915096) (lf 125905692565637) (lf 125905692565637)) (node (lf 4765294659) (lf 8634112153373526245428) (lf 4765294659) (lf 4765294659)) (node (lf 62129856929895) (lf 891813890416492552) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473609) (lf 981870486713761799) (lf 909828291610361904) (lf 3288473609)) (node (lf 1417261) (lf 1080990361923141656) (lf 1417261) (lf 1417261)) (node (lf 15772377291) (lf 981886979388653626) (lf 15772377291) (lf 15772377291)) (node (lf 2023607) (lf 6272631652368769122316) (lf 2023607) (lf 2023607))) (node (node (lf 819742003734659206) (lf 837769590141796359) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691421747) (lf 1053928081825906716) (lf 3691421747) (lf 3691421747)) (node (lf 65427317907527) (lf 1080992560946430024) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326235) (lf 828759098391920660) (lf 3326235) (lf 3326235))) (node (node (lf 14966595743) (lf 125353654517832) (lf 14966595743) (lf 14966595743)) (node (lf 1414164371814629402) (lf 1080958476085805100) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 195719848542244) (lf 5903633718300100444168) (lf 195719848542244) (lf 195719848542244)) (node (lf 3342661) (lf 936849887629803542) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3359063) (lf 7305631313796454940698) (lf 286739)) (node (lf 106113677893777) (lf 1026940568519524363) (lf 106113677893777) (lf 106113677893777)) (node (lf 1482909) (lf 8412535051706494795828) (lf 1482909) (lf 1482909)) (node (lf 13208400242012120989734) (lf 6051252706886319079432) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1663115) (lf 9060679691) (lf 7674755349754201849888) (lf 1663115)) (node (lf 11879637157) (lf 981884780365135896) (lf 11879637157) (lf 11879637157)) (node (lf 1459205866317692932) (lf 8633941017687197483062) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16040943847) (lf 1044949471886704648) (lf 16040943847) (lf 16040943847))) (node (node (lf 5570207763) (lf 94567060275244) (lf 127556503666756) (lf 5570207763)) (node (lf 1433647) (lf 810733700605444124) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 105558888218688) (lf 6375989319) (lf 6375989319)) (node (lf 3293443) (lf 127555697999884) (lf 3293443) (lf 3293443))) (node (node (lf 120407194820755) (lf 864793387331960843) (lf 120407194820755) (lf 120407194820755)) (node (lf 1387137825643986964) (lf 7084360466799689891884) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122060489244826) (lf 1026940569861783642) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195179) (lf 1044946174157078548) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597603) (lf 3375461) (lf 1044931880908357658) (lf 1597603)) (node (lf 12013838499) (lf 125352379449355) (lf 12013838499) (lf 12013838499)) (node (lf 12953575583) (lf 8043645206227906461748) (lf 12953575583) (lf 12953575583)) (node (lf 9076870068535266394310) (lf 7674584199774221926408) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647185) (lf 119852807421959) (lf 7305703377987562766374) (lf 647185)) (node (lf 15637815433) (lf 981890277923356696) (lf 15637815433) (lf 15637815433)) (node (lf 56630687883331) (lf 8412697182392592056374) (lf 56630687883331) (lf 56630687883331)) (node (lf 132506789224625) (lf 1044916486805815308) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 29138736029715) (lf 94567329103916) (lf 8191291225207982391364) (lf 29138736029715)) (node (lf 12819226795) (lf 819740902141902876) (lf 12819226795) (lf 12819226795)) (node (lf 1513254010252492816) (lf 8855419045659984740416) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3195149) (lf 6051225691885624573972) (lf 3195149) (lf 3195149))) (node (node (lf 2214830093) (lf 105562176553024) (lf 2214830093) (lf 2214830093)) (node (lf 11437512784544503480342) (lf 8633895976193365557292) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1826975) (lf 5682227753418909384712) (lf 1826975) (lf 1826975)) (node (lf 3424565) (lf 7010483406417541988374) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000375941) (lf 3260783) (lf 7305658338692754096160) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 864776894657298456) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575609) (lf 1053941275965440052) (lf 12953575609) (lf 12953575609)) (node (lf 1630361895557480490) (lf 7453250292487068925960) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433735) (lf 810733698323546123) (lf 1044943976341749798) (lf 1433735)) (node (lf 96218878664867) (lf 128649974693912) (lf 96218878664867) (lf 96218878664867)) (node (lf 1477224663142154248) (lf 864793388808405050) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1859795) (lf 6051225687487578062860) (lf 1859795) (lf 1859795))) (node (node (lf 47830836387863) (lf 1026919677798285323) (lf 47830836387863) (lf 47830836387863)) (node (lf 16174686383) (lf 8855301932278463594524) (lf 16174686383) (lf 16174686383)) (node (lf 1728707) (lf 1026940568519524424) (lf 1728707) (lf 1728707)) (node (lf 3227927) (lf 1044923084412551188) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 105562176946240) (lf 2214846487) (lf 2214846487)) (node (lf 9076653869361651925142) (lf 8633941012189639344172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15772459235) (lf 6124985639985762959368) (lf 15772459235) (lf 15772459235)) (node (lf 3277119) (lf 8191102048734865047574) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122313) (lf 3408249) (lf 882806692772347936) (lf 1122313)) (node (lf 56628540137507) (lf 94566053412888) (lf 56628540137507) (lf 56628540137507)) (node (lf 5033746499) (lf 1053941276905127988) (lf 5033746499) (lf 5033746499)) (node (lf 62129856897071) (lf 127555697967112) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5436219409) (lf 1035913685531148316) (lf 7305793455477668479024) (lf 5436219409)) (node (lf 26941055082509) (lf 6641602571436743295004) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027415693) (lf 1080966172667199546) (lf 14027415693) (lf 14027415693)) (node (lf 25233924214) (lf 8781388846397831544844) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143619751945) (lf 100064618414134) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959873587) (lf 8486484144393913319452) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672326) (lf 1035947767908483158) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211553) (lf 1044931880505704468) (lf 3211553) (lf 3211553))) (node (node (lf 12819095703) (lf 131950724382792) (lf 12819095703) (lf 12819095703)) (node (lf 12819325083) (lf 8634058105779951190060) (lf 12819325083) (lf 12819325083)) (node (lf 128108474425541) (lf 6493929528659879837704) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260743) (lf 7305766419586253045782) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 7305649328194964455450) (lf 1106053)) (node (lf 864779649745649808) (lf 1053962166686400523) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 35738356244535) (lf 819754096281436212) (lf 35738356244535) (lf 35738356244535)) (node (lf 135805726957799) (lf 7231844327605877866504) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 9887652990688889487364) (lf 94567328481304) (lf 7453250307880231714852) (lf 9887652990688889487364)) (node (lf 15637815463) (lf 1080963973643681816) (lf 15637815463) (lf 15637815463)) (node (lf 15369543875) (lf 981884780365283382) (lf 15369543875) (lf 15369543875)) (node (lf 16040943791) (lf 5903624713299868942348) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 94567328825388) (lf 1071965575314260038) (lf 10134659219)) (node (lf 7449485359) (lf 8633886960198017777692) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 1053947873035092032) (lf 14027448519) (lf 14027448519)) (node (lf 3449251) (lf 1044943974596919308) (lf 3449251) (lf 3449251))) (node (node (lf 8043492070650799079562) (lf 102260353220619) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416622741) (lf 8412526040109193527340) (lf 12416622741) (lf 12416622741)) (node (lf 23354621980) (lf 1080983765390327898) (lf 23354621980) (lf 23354621980)) (node (lf 3375405) (lf 5903651740395191353366) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483101701) (lf 3506533) (lf 127555698114586) (lf 2483101701)) (node (lf 15235080355) (lf 126452897874022) (lf 15235080355) (lf 15235080355)) (node (lf 12819325103) (lf 8855301945472603127860) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266164902) (lf 6494001586253917896712) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 647199) (lf 125353386082328) (lf 909828290939273254) (lf 647199)) (node (lf 1044931881714614408) (lf 1080969471201902616) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 98531217821735768159698950) (lf 981884782378696758) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1085498367650955440) (lf 6051207673089068548108) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 29139004465157) (lf 837768496066019380) (lf 1044949476047454278) (lf 29139004465157)) (node (lf 16040583343) (lf 8043618171436002656284) (lf 16040583343) (lf 16040583343)) (node (lf 1712335) (lf 8855464081656258527296) (lf 1712335) (lf 1712335)) (node (lf 3326221) (lf 7453178241490100633620) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397517) (lf 105558888153099) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015777091735) (lf 837764094462738476) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826977) (lf 6272523563778688778248) (lf 1826977) (lf 1826977)) (node (lf 3359031) (lf 8191075027137100775446) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 6494019613846566944800) (lf 13221666949)) (node (lf 12148056227) (lf 1035913683047514136) (lf 12148056227) (lf 12148056227)) (node (lf 106115691389089) (lf 8486484157588052852788) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407411765419) (lf 828759097586614280) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695919) (lf 837755296490422283) (lf 936849888971980842) (lf 1695919)) (node (lf 129205167038635) (lf 1053962166686400536) (lf 129205167038635) (lf 129205167038635)) (node (lf 12175256455500754599946) (lf 864793391090106426) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023543) (lf 7305604284502109274124) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546404981246148614) (lf 1053941277911760948) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106114751766673) (lf 1026906483658915868) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728709) (lf 119854821228616) (lf 1728709) (lf 1728709)) (node (lf 3408153) (lf 7674584206371291693076) (lf 3408153) (lf 3408153))) (node (node (lf 4228112411) (lf 9060401224) (lf 4228112411) (lf 4228112411)) (node (lf 106115288719541) (lf 981879282807144492) (lf 106115288719541) (lf 106115288719541)) (node (lf 15504007363) (lf 7231790284410349322248) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 828759098526138390) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79791760533807327459983364) (lf 3506553) (lf 999900283084193824) (lf 79791760533807327459983364)) (node (lf 10847144912192639614982) (lf 98960878764056) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13624713411) (lf 837769592020877366) (lf 13624713411) (lf 13624713411)) (node (lf 110620845065368920025317422) (lf 7674701293364533772296) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14026940557) (lf 85769960259591) (lf 7674737344151785357360) (lf 14026940557)) (node (lf 1351106279510409228) (lf 774704902646890524) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114362766885004) (lf 8634058113476532584506) (lf 114362766885004) (lf 114362766885004)) (node (lf 16577716415) (lf 828755799320117260) (lf 16577716415) (lf 16577716415))) (node (node (lf 1261025489527668744) (lf 981884783653765174) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12148170915) (lf 8486529180390187106332) (lf 12148170915) (lf 12148170915)) (node (lf 1794139) (lf 1035953265466703958) (lf 1794139) (lf 1794139)) (node (lf 3178789) (lf 999900282278887444) (lf 3178789) (lf 3178789))) (node (node (lf 1318945) (lf 119856096297046) (lf 1318945) (lf 1318945)) (node (lf 105015911276699) (lf 8634103141776224976940) (lf 105015911276699) (lf 105015911276699)) (node (lf 127558718603460) (lf 7453160220494521352200) (lf 127558718603460) (lf 127558718603460)) (node (lf 3490121) (lf 8191237156723686408214) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 1044943975268007958) (lf 155653)) (node (lf 35736342700049) (lf 126450683002891) (lf 35736342700049) (lf 35736342700049)) (node (lf 1532085) (lf 1053936878858616876) (lf 1532085) (lf 1532085)) (node (lf 61029808365607) (lf 6125012661583527231496) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 106507) (lf 3383707) (lf 7305793446681575456800) (lf 106507)) (node (lf 15503515811) (lf 1053941275965161496) (lf 15503515811) (lf 15503515811)) (node (lf 15235342531) (lf 8855274924974350483510) (lf 15235342531) (lf 15235342531)) (node (lf 16175194347) (lf 7453376393276635529224) (lf 16175194347) (lf 16175194347))) (node (node (lf 14027071633) (lf 810742500255236140) (lf 891817192172601406) (lf 14027071633)) (node (lf 95119232770189) (lf 8633850931400998748188) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 8855464078357723643962) (lf 5436465227) (lf 5436465227)) (node (lf 15973728446) (lf 1044928581433901068) (lf 15973728446) (lf 15973728446))) (node (node (lf 85232590957989897477251082) (lf 1035927976698888203) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12550824099) (lf 8855473069064303984668) (lf 12550824099) (lf 12550824099)) (node (lf 52232909840411) (lf 126451891093590) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 7305793440084505690132) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204359) (lf 3162463) (lf 6494019610548032061466) (lf 1204359)) (node (lf 6644080675) (lf 119856096542810) (lf 6644080675) (lf 6644080675)) (node (lf 96111964126363120197550110) (lf 8412553066105004310580) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407143526599) (lf 1044923083607244808) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11611021453) (lf 100064618266648) (lf 7305793448880598712356) (lf 11611021453)) (node (lf 11879620745) (lf 981886979388424216) (lf 11879620745) (lf 11879620745)) (node (lf 15369543813) (lf 100063611781174) (lf 15369543813) (lf 15369543813)) (node (lf 62129856716849) (lf 828743704692031500) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013723795) (lf 1035922479140667403) (lf 130857454469230) (lf 12013723795)) (node (lf 7449468967) (lf 819740898920677404) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 1035933474257289280) (lf 16040714443) (lf 16040714443)) (node (lf 3178761) (lf 6493929535256949604372) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236565) (lf 1026922976333217803) (lf 18143888236565) (lf 18143888236565)) (node (lf 30239992635415) (lf 6863008545114027376684) (lf 30239992635415) (lf 30239992635415)) (node (lf 1576312102422429726) (lf 1053967665184194660) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3178801) (lf 7453178242589612261398) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3457383) (lf 1044946174559731738) (lf 2483200005)) (node (lf 29140078338083) (lf 128650914381835) (lf 29140078338083) (lf 29140078338083)) (node (lf 1581121) (lf 1035926877187407924) (lf 1581121) (lf 1581121)) (node (lf 16175145189) (lf 7674593206973476683784) (lf 16175145189) (lf 16175145189))) (node (node (lf 1302673) (lf 8053260295) (lf 7305766428382346068006) (lf 1302673)) (node (lf 58827026571307) (lf 126450682888216) (lf 58827026571307) (lf 58827026571307)) (node (lf 1035941177349128326) (lf 8634112154473037873206) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 811091) (lf 7231799293808627335180) (lf 811091) (lf 811091))) (node (node (lf 10537312389) (lf 98961818288135) (lf 10537312389) (lf 10537312389)) (node (lf 62126769446957) (lf 837755300651417628) (lf 62126769446957) (lf 62126769446957)) (node (lf 16174948497) (lf 1080969471739166784) (lf 16174948497) (lf 16174948497)) (node (lf 3293455) (lf 6272613642368306118676) (lf 3293455) (lf 3293455))) (node (node (lf 88521223348365) (lf 1026926274868150283) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015642841239) (lf 8855274919476792344620) (lf 105015642841239) (lf 105015642841239)) (node (lf 7181475939) (lf 7674476113383164837896) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 7305649325995941199894) (lf 3440955) (lf 3440955)))) (node (node (node (lf 188423) (lf 3359091) (lf 7305703374689027883040) (lf 188423)) (node (lf 12148056197) (lf 819749693805658136) (lf 12148056197) (lf 12148056197)) (node (lf 106115288670369) (lf 8634103146174271488052) (lf 106115288670369) (lf 106115288670369)) (node (lf 129207784521898) (lf 1044931879700398088) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 3288473613) (lf 85766739034123) (lf 1044946175633473578) (lf 3288473613)) (node (lf 8633913991695816810634) (lf 1080989262411497496) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15772278987) (lf 1053944574500208698) (lf 15772278987) (lf 15772278987)) (node (lf 7986798647) (lf 7305631306099873546252) (lf 7986798647) (lf 7986798647))) (node (node (lf 86871553228934) (lf 98965107179572) (lf 86871553228934) (lf 86871553228934)) (node (lf 132504104607889) (lf 981870486714236956) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641470535) (lf 1053968763756265544) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244315) (lf 1044926382947483668) (lf 3244315) (lf 3244315))) (node (node (lf 10805829787) (lf 125351037042695) (lf 10805829787) (lf 10805829787)) (node (lf 1531963) (lf 1026915279752052780) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 1044916486537379848) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 855785094336987158) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3260753) (lf 6125039693076896153626) (lf 155659)) (node (lf 10625612834976808763408) (lf 131950724382806) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1581229) (lf 819754093060210740) (lf 1581229) (lf 1581229)) (node (lf 13208400242012121219142) (lf 7305604282303086018568) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1155211) (lf 9060286475) (lf 7674737335355692335136) (lf 1155211)) (node (lf 127005875298467) (lf 864791188308672536) (lf 127005875298467) (lf 127005875298467)) (node (lf 1613893) (lf 8043645207327418089526) (lf 1613893) (lf 1613893)) (node (lf 132507192058031) (lf 8781541966586139164680) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1543675923) (lf 837764092583575563) (lf 891820490707484740) (lf 1543675923)) (node (lf 11879686285) (lf 6862999529118679597084) (lf 11879686285) (lf 11879686285)) (node (lf 5302214727) (lf 8855491099955487916090) (lf 5302214727) (lf 5302214727)) (node (lf 3195139) (lf 882806691430170636) (lf 3195139) (lf 3195139))) (node (node (lf 120407060603027) (lf 1053942377691824182) (lf 120407060603027) (lf 120407060603027)) (node (lf 29140480991253) (lf 1080949680529866780) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245001371) (lf 8486529214475047567450) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 8191246162823429537812) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3318163) (lf 1044928582373425178) (lf 1597579)) (node (lf 3422904355) (lf 1080989262411497483) (lf 3422904355) (lf 3422904355)) (node (lf 12953575611) (lf 837768494790950964) (lf 12953575611) (lf 12953575611)) (node (lf 135805726941351) (lf 828752500516749320) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 6346382602072256233604) (lf 9060286488) (lf 8191291207615796346916) (lf 6346382602072256233604)) (node (lf 15637717129) (lf 1080966172666970136) (lf 15637717129) (lf 15637717129)) (node (lf 47834058006599) (lf 1053942375477067830) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507192074449) (lf 7453151215494289850380) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7748434236364146507923) (lf 94566053412871) (lf 1044943977952362558) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 8486322014807327686684) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 8412697187890150195264) (lf 1712209) (lf 1712209)) (node (lf 3293449) (lf 7674521155976508391444) (lf 3293449) (lf 3293449))) (node (node (lf 1946378261) (lf 102263642062906) (lf 1946378261) (lf 1946378261)) (node (lf 11437512784544503578662) (lf 8043600165833586163756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827035) (lf 1080992561483350122) (lf 1827035) (lf 1827035)) (node (lf 3309873) (lf 6272613643467817746454) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000343173) (lf 3457387) (lf 7674584212968361459744) (lf 10000343173)) (node (lf 55528894341157) (lf 810733698323546136) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441187619047604256) (lf 981883680853770292) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1630363545429098570) (lf 828755799051681800) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433739) (lf 774704900767711243) (lf 7453376409769309945894) (lf 1433739)) (node (lf 90068884478223274941366282) (lf 119852807929880) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 1053942376416755766) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023651) (lf 8191029985643268849676) (lf 2023651) (lf 2023651))) (node (node (lf 30238247673875) (lf 981883683873701940) (lf 30238247673875) (lf 30238247673875)) (node (lf 11216124835161333678096) (lf 8412580074508629049372) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839151171) (lf 128649974693960) (lf 5839151171) (lf 5839151171)) (node (lf 3227925) (lf 7305631310497920057364) (lf 3227925) (lf 3227925))) (node (node (lf 720662262378037388) (lf 1053947873035026443) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 135801968320663) (lf 8043645201829859950636) (lf 135801968320663) (lf 135801968320663)) (node (lf 6913024067) (lf 5682263782215928414216) (lf 6913024067) (lf 6913024067)) (node (lf 3162431) (lf 7231871356900223533078) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1237127) (lf 3539315) (lf 1044931881311010848) (lf 1237127)) (node (lf 8412526040113556504708) (lf 1026915279751708696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5033730115) (lf 8855473082258443518004) (lf 5033730115) (lf 5033730115)) (node (lf 62129856929871) (lf 909828288926007304) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5435957257) (lf 1026906483658555403) (lf 936849889374634032) (lf 5435957257)) (node (lf 26941055131685) (lf 126451891093528) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314800843) (lf 1026922976333447226) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781943) (lf 7010501415318493364236) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768341) (lf 837769590141796363) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959857203) (lf 1080949679992782876) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 128650914381896) (lf 52232641372183) (lf 52232641372183)) (node (lf 3391773) (lf 7305703368091958116372) (lf 3391773) (lf 3391773))) (node (node (lf 10671579287) (lf 126452897726536) (lf 10671579287) (lf 10671579287)) (node (lf 1414164371814563866) (lf 94566053756972) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1603336999258325028) (lf 6051207670890045292552) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162439) (lf 999900282413105174) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3490135) (lf 7453205266386399789082) (lf 548883)) (node (lf 10805813393) (lf 1026940571136852058) (lf 10805813393) (lf 10805813393)) (node (lf 1417373) (lf 8486322028001467220020) (lf 1417373) (lf 1417373)) (node (lf 131407277777123) (lf 6125039683181291503624) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1155085) (lf 85770966892568) (lf 1044949473497317408) (lf 1155085)) (node (lf 12416508069) (lf 1026920777309929496) (lf 12416508069) (lf 12416508069)) (node (lf 1459221259480481796) (lf 8855301946572114755638) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131407411994831) (lf 1044957168468213768) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812127763) (lf 94567328710700) (lf 936857586492899398) (lf 1812127763)) (node (lf 3288719403) (lf 8043591149838238384156) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 981890277923422272) (lf 7449731143) (lf 7449731143)) (node (lf 3318163) (lf 7305766414088694906892) (lf 3318163) (lf 3318163))) (node (node (lf 120409073901723) (lf 102263641669690) (lf 120409073901723) (lf 120409073901723)) (node (lf 169328347742228) (lf 810742495758942252) (lf 169328347742228) (lf 169328347742228)) (node (lf 122060489179290) (lf 1035947769116541018) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244331) (lf 8191291198819703324692) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 891813891624452122) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 125353654681700) (lf 15235063971) (lf 15235063971)) (node (lf 105015911309487) (lf 8412580087702768582708) (lf 105015911309487) (lf 105015911309487)) (node (lf 9076870068535266394278) (lf 8191093033839028895752) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 253963) (lf 119855827861528) (lf 855785095410728998) (lf 253963)) (node (lf 15637880969) (lf 1026926274868150296) (lf 15637880969) (lf 15637880969)) (node (lf 98530627489893313900199942) (lf 8486484158687564480566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507124957392) (lf 8781316788803793485836) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 29139004465171) (lf 819754091852234759) (lf 1044949475913236548) (lf 29139004465171)) (node (lf 16040452267) (lf 7084387479601361141788) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540187664) (lf 981890279936835648) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3244301) (lf 6272586620770541846548) (lf 3244301) (lf 3244301))) (node (node (lf 1946329101) (lf 105557948629003) (lf 1946329101) (lf 1946329101)) (node (lf 105015777091763) (lf 8855256905078282829868) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967070927) (lf 5903588682303826657288) (lf 14967070927) (lf 14967070927)) (node (lf 3473717) (lf 7231844335302459260950) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 7674593220167616217120) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 85766739034136) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575601) (lf 1080962874132316212) (lf 12953575601) (lf 12953575601)) (node (lf 13355938164155175485482) (lf 7674611221371986198536) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695879) (lf 810733704162213916) (lf 8191291208715307974694) (lf 1695879)) (node (lf 129204361732267) (lf 8053768216) (lf 129204361732267) (lf 129204361732267)) (node (lf 1477224663142137864) (lf 8043645209526441345082) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1859763) (lf 6125012663782550487052) (lf 1859763) (lf 1859763))) (node (node (lf 47832447000599) (lf 1026919680415924276) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607919) (lf 864776898415689756) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728659) (lf 1035947767908483144) (lf 1728659) (lf 1728659)) (node (lf 3277079) (lf 6125057704176870785044) (lf 3277079) (lf 3277079))) (node (node (lf 4228128799) (lf 105561169854475) (lf 4228128799) (lf 4228128799)) (node (lf 9076626847213796245654) (lf 8855301941074556616748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789635) (lf 6493920521460625080328) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 6494019608349008805910) (lf 3309887) (lf 3309887)))) (node (node (node (lf 40133852209157) (lf 3424633) (lf 891813892027105312) (lf 40133852209157)) (node (lf 56628540203047) (lf 819754091852234776) (lf 56628540203047) (lf 56628540203047)) (node (lf 5570617411) (lf 1080962874669400116) (lf 5570617411) (lf 5570617411)) (node (lf 61030076833871) (lf 1071957875511640072) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 9731940489) (lf 1053928081825431559) (lf 7674728336952530599984) (lf 9731940489)) (node (lf 1351106279510458404) (lf 6715389547731715719196) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13624713357) (lf 102262635151418) (lf 13624713357) (lf 13624713357)) (node (lf 3080313) (lf 828753600296828940) (lf 3080313) (lf 3080313))) (node (node (lf 1261025489527685140) (lf 100064618528822) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 3959840787) (lf 8634058096983858167836) (lf 3959840787) (lf 3959840787)) (node (lf 12618104422856248672278) (lf 1053962166686400598) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244321) (lf 855785094202769428) (lf 3244321) (lf 3244321))) (node (node (lf 14966579351) (lf 9060679752) (lf 14966579351) (lf 14966579351)) (node (lf 12550824091) (lf 8855419034664868462636) (lf 12550824091) (lf 12550824091)) (node (lf 128108474425509) (lf 828744803935240200) (lf 128108474425509) (lf 128108474425509)) (node (lf 3293511) (lf 8191210135125922136086) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 7453223280784909303834) (lf 1138821)) (node (lf 1335331) (lf 1053962168901124186) (lf 1335331) (lf 1335331)) (node (lf 35738356244527) (lf 7084387492795500675124) (lf 35738356244527) (lf 35738356244527)) (node (lf 131407277777095) (lf 7305631303900850290696) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9887652997286160605194) (lf 98959536357383) (lf 1044928583044513828) (lf 9887652997286160605194)) (node (lf 12416508041) (lf 100063611633688) (lf 12416508041) (lf 12416508041)) (node (lf 15369543875) (lf 1026920777310076982) (lf 15369543875) (lf 15369543875)) (node (lf 16040911055) (lf 6051198665889813790732) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 981879282806915083) (lf 999913478834339920) (lf 10403094675)) (node (lf 3154468903) (lf 8855247889082935050268) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 1080969471201968192) (lf 14966989007) (lf 14966989007)) (node (lf 3482023) (lf 1044946173620207628) (lf 3482023) (lf 3482023))) (node (node (lf 8043618172539944263818) (lf 981886982408585274) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 101716973625493) (lf 8486313016404165951532) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826911) (lf 8634112179761805312100) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 6272586621870053474326) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630585349) (lf 3539301) (lf 7305793443383040573466) (lf 4630585349)) (node (lf 12013887651) (lf 126451891093515) (lf 12013887651) (lf 12013887651)) (node (lf 12819325087) (lf 864790092555223092) (lf 12819325087) (lf 12819325087)) (node (lf 9076870067985174806694) (lf 828753600028393480) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647215) (lf 125353654517784) (lf 936849888703545382) (lf 647215)) (node (lf 1044936279761125512) (lf 105561169854488) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 113263053914246) (lf 8486529194683838267446) (lf 113263053914246) (lf 113263053914246)) (node (lf 132506722107568) (lf 6124994649384040972300) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 10182728842672787832836) (lf 864790088797028363) (lf 1044957172628963398) (lf 10182728842672787832836)) (node (lf 1450033) (lf 8412553052910864777244) (lf 1450033) (lf 1450033)) (node (lf 16174948559) (lf 1026926276210622528) (lf 16174948559) (lf 16174948559)) (node (lf 3162383) (lf 8191048004439824875540) (lf 3162383) (lf 3162383))) (node (node (lf 10805813403) (lf 105562445103168) (lf 10805813403) (lf 10805813403)) (node (lf 101717107859607) (lf 8043618180232095678508) (lf 101717107859607) (lf 101717107859607)) (node (lf 1712289) (lf 6493884492663606050824) (lf 1712289) (lf 1712289)) (node (lf 3408183) (lf 1044923084546768918) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221798021) (lf 3408241) (lf 7305676353091263610912) (lf 13221798021)) (node (lf 15369281699) (lf 1053928081825431576) (lf 15369281699) (lf 15369281699)) (node (lf 106115691323553) (lf 8634058110177997701172) (lf 106115691323553) (lf 106115691323553)) (node (lf 129207851638955) (lf 7231916385199915925512) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7600842271574581133446) (lf 837755301926486044) (lf 127555698245674) (lf 7600842271574581133446)) (node (lf 129205167055019) (lf 1080983764853276696) (lf 129205167055019) (lf 129205167055019)) (node (lf 12175328513094792527882) (lf 102260353335354) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147495) (lf 7453178237092054122508) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546408279848181766) (lf 1053941275965161483) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 132503030833297) (lf 1035913683047874588) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728661) (lf 1035953265466703944) (lf 1728661) (lf 1728661)) (node (lf 3490073) (lf 6494001592850987663380) (lf 3490073) (lf 3490073))) (node (node (lf 6375596059) (lf 5771952139) (lf 6375596059) (lf 6375596059)) (node (lf 12416639157) (lf 1026915279751938092) (lf 12416639157) (lf 12416639157)) (node (lf 15504007331) (lf 7305577260705321746440) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 7231916392896497319958) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205138888510980100) (lf 3539321) (lf 127555698163744) (lf 9740205138888510980100)) (node (lf 10847144912193109417990) (lf 98961818288152) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14161584323) (lf 8043618185729653817398) (lf 14161584323) (lf 14161584323)) (node (lf 13503521126143666798638) (lf 7305793433487435923464) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10805715081) (lf 85770967646236) (lf 8191246178216592326704) (lf 10805715081)) (node (lf 97318390292645) (lf 774704903586414620) (lf 97318390292645) (lf 97318390292645)) (node (lf 13960298636) (lf 8855419042361449857082) (lf 13960298636) (lf 13960298636)) (node (lf 16040845503) (lf 7010528436916257636364) (lf 16040845503) (lf 16040845503))) (node (node (lf 1269787) (lf 1026920777309929479) (lf 1269787) (lf 1269787)) (node (lf 12148170899) (lf 8634103132980131954716) (lf 12148170899) (lf 12148170899)) (node (lf 6376087635) (lf 1053967664244621398) (lf 6376087635) (lf 6376087635)) (node (lf 3195173) (lf 127555698065428) (lf 3195173) (lf 3195173))) (node (node (lf 35736342749213) (lf 125353386082390) (lf 35736342749213) (lf 35736342749213)) (node (lf 105015911211163) (lf 8855464070661142249516) (lf 105015911211163) (lf 105015911211163)) (node (lf 127558718603428) (lf 7674521149379438624776) (lf 127558718603428) (lf 127558718603428)) (node (lf 3162443) (lf 1044942875756363798) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 1044949472826228758) (lf 286725)) (node (lf 87045020344130017658339344) (lf 126453166162006) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1532077) (lf 1080958476622889004) (lf 1532077) (lf 1532077)) (node (lf 56631493189671) (lf 6272586614173472079880) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 221195) (lf 9059893259) (lf 7674728328156437577760) (lf 221195)) (node (lf 12282355879) (lf 1080962874132037656) (lf 12282355879) (lf 12282355879)) (node (lf 14161633475) (lf 837769594302578742) (lf 14161633475) (lf 14161633475)) (node (lf 132507192090831) (lf 7674737322161552801800) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14027202705) (lf 819749693805658119) (lf 909831590682116158) (lf 14027202705)) (node (lf 11611234445) (lf 8855211860285916020764) (lf 11611234445) (lf 11611234445)) (node (lf 5436465223) (lf 1026922977675739194) (lf 5436465223) (lf 5436465223)) (node (lf 135255903944894) (lf 828759097855049740) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 85232590957989897410068490) (lf 1035927979182309430) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550824083) (lf 1035913684256079900) (lf 12550824083) (lf 12550824083)) (node (lf 50033349713947) (lf 1080992560946430038) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211559) (lf 8191237155624174780436) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335431) (lf 3211615) (lf 828755800259641370) (lf 1335431)) (node (lf 2886000675) (lf 1035953265466703883) (lf 2886000675) (lf 2886000675)) (node (lf 11732417495893935505438) (lf 8486340042399976734772) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 131407143526567) (lf 6125057697579801018376) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10537246853) (lf 102263641554968) (lf 7674728330355460833316) (lf 10537246853)) (node (lf 15637815461) (lf 1026922976333217816) (lf 15637815461) (lf 15637815461)) (node (lf 1630279) (lf 981884780365398070) (lf 1630279) (lf 1630279)) (node (lf 202317723713616) (lf 7010429357724455305228) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14161207443) (lf 1035922481624170540) (lf 7305793463174249873470) (lf 14161207443)) (node (lf 7449600047) (lf 819740899860201500) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 1053947873035206720) (lf 14966972615) (lf 14966972615)) (node (lf 3211529) (lf 828744804740546580) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236557) (lf 1035930175722176523) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638307581975) (lf 7084369473998944649260) (lf 34638307581975) (lf 34638307581975)) (node (lf 1576312102153994270) (lf 1080989262948466788) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3211569) (lf 8191048005539336503318) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3359083) (lf 6272631663363885400096) (lf 4630683653)) (node (lf 55528357404707) (lf 128652189565034) (lf 55528357404707) (lf 55528357404707)) (node (lf 35738356162593) (lf 1053941275965325364) (lf 35738356162593) (lf 35738356162593)) (node (lf 131957033582820) (lf 8191102041038283653128) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1433745) (lf 9060679704) (lf 7305793449980110340134) (lf 1433745)) (node (lf 58826892337187) (lf 128649974579224) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535120453701) (lf 8855473083357955145782) (lf 44535120453701) (lf 44535120453701)) (node (lf 811059) (lf 7305586270103599759372) (lf 811059) (lf 811059))) (node (node (lf 12147990677) (lf 98965106901044) (lf 12147990677) (lf 12147990677)) (node (lf 62126769446929) (lf 864776895194464284) (lf 62126769446929) (lf 62126769446929)) (node (lf 16174948497) (lf 119852807929928) (lf 16174948497) (lf 16174948497)) (node (lf 3326223) (lf 6493974571253223391252) (lf 3326223) (lf 3326223))) (node (node (lf 10805813397) (lf 1026926277485690944) (lf 10805813397) (lf 10805813397)) (node (lf 105015642742935) (lf 837764096744439852) (lf 105015642742935) (lf 105015642742935)) (node (lf 6778806339) (lf 8190984947447971807240) (lf 6778806339) (lf 6778806339)) (node (lf 3473723) (lf 7674584207470803320854) (lf 3473723) (lf 3473723)))) (node (node (node (lf 319495) (lf 3391859) (lf 7453277327278972731424) (lf 319495)) (node (lf 15369412773) (lf 837764092583575576) (lf 15369412773) (lf 15369412773)) (node (lf 869299194036617376) (lf 8855464075059188760628) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1071985919098699946) (lf 855785093397463048) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5435957261) (lf 85770967367708) (lf 882806693846089776) (lf 5435957261)) (node (lf 8633913990596238000266) (lf 125352379449368) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14698504387) (lf 1080966172667084858) (lf 14698504387) (lf 14698504387)) (node (lf 7986667575) (lf 7674566187574735667212) (lf 7986667575) (lf 7986667575))) (node (node (lf 100065692762246) (lf 98964099989515) (lf 100065692762246) (lf 100065692762246)) (node (lf 8855301943827497320592) (lf 1026906483659030556) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641470487) (lf 1080990361923141704) (lf 52232641470487) (lf 52232641470487)) (node (lf 3277083) (lf 828755799856988180) (lf 3277083) (lf 3277083))) (node (node (lf 10805829783) (lf 125353386082376) (lf 10805829783) (lf 10805829783)) (node (lf 34638576050203) (lf 1035922479141011500) (lf 34638576050203) (lf 34638576050203)) (node (lf 55531981545509) (lf 8781316786604770230280) (lf 55531981545509) (lf 55531981545509)) (node (lf 3195205) (lf 882806692101259286) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286731) (lf 3293521) (lf 6272613645666841002010) (lf 286731)) (node (lf 10805829789) (lf 9060679766) (lf 10805829789) (lf 10805829789)) (node (lf 1581213) (lf 819754093999734836) (lf 1581213) (lf 1581213)) (node (lf 13208400242012121219110) (lf 7453178234893030866952) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1269899) (lf 9060401163) (lf 8191246169420499304480) (lf 1269899)) (node (lf 127005875364007) (lf 100060390408216) (lf 127005875364007) (lf 127005875364007)) (node (lf 55530236715075) (lf 8412580088802280210486) (lf 55530236715075) (lf 55530236715075)) (node (lf 16175194319) (lf 1044946173351772168) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812111379) (lf 837764098019508268) (lf 936856486981271620) (lf 1812111379)) (node (lf 11611185293) (lf 7084360458003596869660) (lf 11611185293) (lf 11611185293)) (node (lf 6375989323) (lf 1053944575440011322) (lf 6375989323) (lf 6375989323)) (node (lf 3227907) (lf 891813890684928012) (lf 3227907) (lf 3227907))) (node (node (lf 120409073885339) (lf 1080963973643681803) (lf 120409073885339) (lf 120409073885339)) (node (lf 169328347856932) (lf 6715425585324827770924) (lf 169328347856932) (lf 169328347856932)) (node (lf 120410684874907) (lf 8634103167064992415834) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326247) (lf 1044943975133790228) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3342687) (lf 7305703371390492999706) (lf 1335443)) (node (lf 11208532131) (lf 1080989264223535204) (lf 11208532131) (lf 11208532131)) (node (lf 12953575607) (lf 864790089333997620) (lf 12953575607) (lf 12953575607)) (node (lf 131407143297191) (lf 7231862342004387381256) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253969) (lf 9328721944) (lf 828755801064947750) (lf 253969)) (node (lf 12416589961) (lf 102262634922008) (lf 12416589961) (lf 12416589961)) (node (lf 56630151028807) (lf 1080963973643943990) (lf 56630151028807) (lf 56630151028807)) (node (lf 132507192074417) (lf 7674512144379207122956) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1220629) (lf 94567060668460) (lf 8191246189211708604484) (lf 1220629)) (node (lf 16040468655) (lf 8633895967397272535068) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434569) (lf 8486484164185122619456) (lf 62127843434569) (lf 62127843434569)) (node (lf 3326217) (lf 8191029990041315360788) (lf 3326217) (lf 3326217))) (node (node (lf 18143888187405) (lf 102262634921995) (lf 18143888187405) (lf 18143888187405)) (node (lf 11437512784544503578646) (lf 8412535047308448284716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967070879) (lf 5460866824533992112136) (lf 14967070879) (lf 14967070879)) (node (lf 3375413) (lf 6493974572352735019030) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074084997) (lf 3539307) (lf 828753601639006240) (lf 11074084997)) (node (lf 55528357404677) (lf 819740897712504856) (lf 55528357404677) (lf 55528357404677)) (node (lf 1441187619047604256) (lf 1026919677798563892) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1630363545429098538) (lf 7231889363602151653384) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695883) (lf 774704907143184412) (lf 7674737338654227218470) (lf 1695883)) (node (lf 90068884532267570048622602) (lf 125351037157400) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1477224663142154308) (lf 1080963974181027894) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2023635) (lf 1044917586317459468) (lf 2023635) (lf 2023635))) (node (node (lf 47830433718291) (lf 981883680853491723) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702701) (lf 8486367050803601473564) (lf 11879702701) (lf 11879702701)) (node (lf 5839151123) (lf 131948912230472) (lf 5839151123) (lf 5839151123)) (node (lf 3162391) (lf 7674566191972782178324) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 1080969471201902599) (lf 1302559) (lf 1302559)) (node (lf 7010591510958326464662) (lf 8412580083304722071596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181459523) (lf 5903624711100845686792) (lf 7181459523) (lf 7181459523)) (node (lf 3211583) (lf 7305658333195195957270) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1368199) (lf 3252619) (lf 8781442900588476366880) (lf 1368199)) (node (lf 1368103) (lf 1035922479140667416) (lf 1368103) (lf 1368103)) (node (lf 5570601027) (lf 1035926878395613236) (lf 5570601027) (lf 5570601027)) (node (lf 62129856929839) (lf 936849886690279432) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288604689) (lf 1026906486276390940) (lf 127555698294832) (lf 3288604689)) (node (lf 26941055131661) (lf 128650914381848) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478159274122) (lf 1035930175722405946) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 25233924214) (lf 7453223273088327909388) (lf 25233924214) (lf 25233924214))) (node (node (lf 13745439023113) (lf 837769595577647158) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557187619) (lf 85769960734748) (lf 3557187619) (lf 3557187619)) (node (lf 65427317907479) (lf 131949449314376) (lf 65427317907479) (lf 65427317907479)) (node (lf 3490077) (lf 7453277320681902964756) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 128651921014856) (lf 12819095707) (lf 12819095707)) (node (lf 1414162721943142426) (lf 8412697176895033917484) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1603336999258325028) (lf 6124994647185017716744) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211591) (lf 127555698081814) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548899) (lf 3391835) (lf 1044923084815204378) (lf 548899)) (node (lf 12953329821) (lf 1035947767908483083) (lf 12953329821) (lf 12953329821)) (node (lf 864793395117523100) (lf 8633895980591412068404) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 128108608643271) (lf 6493974564656153624584) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 80999653353768227677749252) (lf 85771235328024) (lf 828753601907441700) (lf 80999653353768227677749252)) (node (lf 15637733541) (lf 1035927976698888216) (lf 15637733541) (lf 15637733541)) (node (lf 1459221259681832964) (lf 864791192066850870) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 131407411994799) (lf 5534689831825006821388) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3422740499) (lf 94567060389932) (lf 999907981276201030) (lf 3422740499)) (node (lf 3288719399) (lf 8412526031313100505116) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 1026926274868215872) (lf 7449862223) (lf 7449862223)) (node (lf 3326211) (lf 1044942875085275148) (lf 3326211) (lf 3326211))) (node (node (lf 120409073868947) (lf 102263910105146) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416622771) (lf 810742496698466348) (lf 12416622771) (lf 12416622771)) (node (lf 120410617757850) (lf 8855491117547673960538) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260715) (lf 1044949472692011028) (lf 3260715) (lf 3260715)))) (node (node (node (lf 872488965) (lf 3424613) (lf 909828290133966874) (lf 872488965)) (node (lf 11476983971) (lf 1053968763756265483) (lf 11476983971) (lf 11476983971)) (node (lf 105015911309471) (lf 8486367063997741006900) (lf 105015911309471) (lf 105015911309471)) (node (lf 8781695141208057757862) (lf 1044925282630533128) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 385031) (lf 119852807421963) (lf 882806693175001126) (lf 385031)) (node (lf 828759099600830600) (lf 1035933474257109016) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217785703672605851654) (lf 8634058111277509328950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507124957360) (lf 5682272791614206427148) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 29139004497941) (lf 819754091852234763) (lf 1044957172494745668) (lf 29139004497941)) (node (lf 12819226791) (lf 837755297430192156) (lf 12819226791) (lf 12819226791)) (node (lf 1513271052884099088) (lf 8486529200181396406336) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 3260685) (lf 6493947549655459119124) (lf 3260685) (lf 3260685))) (node (node (lf 10477894764999764770828) (lf 105562444988480) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 101717107957927) (lf 819749698234925100) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967070879) (lf 6051162634893771505672) (lf 14967070879) (lf 14967070879)) (node (lf 3506485) (lf 7305631311597431685142) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221601413) (lf 3309935) (lf 8191102054232423186464) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 981870486713761816) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575585) (lf 98964100268084) (lf 12953575585) (lf 12953575585)) (node (lf 131407411962059) (lf 8191120055436793167880) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433759) (lf 819740903416971292) (lf 1044931881982099498) (lf 1433759)) (node (lf 102815948431523) (lf 1026940568519524376) (lf 102815948431523) (lf 102815948431523)) (node (lf 1663051) (lf 8412580091001303466042) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 6272586616372495335436) (lf 1728691) (lf 1728691))) (node (node (lf 84022336846697872777953286) (lf 1035926877187244043) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879686289) (lf 85767678918684) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 1053962166686400584) (lf 14698569923) (lf 14698569923)) (node (lf 3293463) (lf 6493992585651732906004) (lf 3293463) (lf 3293463))) (node (node (lf 6375612447) (lf 105562445381696) (lf 6375612447) (lf 6375612447)) (node (lf 9076653869361651826838) (lf 864785694508711980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789603) (lf 828743704423596040) (lf 15369789603) (lf 15369789603)) (node (lf 3326271) (lf 7305676347593705472022) (lf 3326271) (lf 3326271)))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 909828290536620064) (lf 40133852274697)) (node (lf 10846928735012479320070) (lf 837768490630152216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6644359235) (lf 7084387493895012302902) (lf 6644359235) (lf 6644359235)) (node (lf 61030076833839) (lf 7231979435594699227144) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10805715085) (lf 1053928081825431563) (lf 8191237171017337569328) (lf 10805715085)) (node (lf 1351106279510458380) (lf 6862963500321660567580) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027366541) (lf 8412697184591615311930) (lf 14027366541) (lf 14027366541)) (node (lf 16577847519) (lf 7305658327697637818380) (lf 16577847519) (lf 16577847519))) (node (node (lf 1261021641035644936) (lf 100061329932299) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12282405043) (lf 8855419025868775440412) (lf 12282405043) (lf 12282405043)) (node (lf 12618104419007622332438) (lf 1080983764853276758) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3277089) (lf 891813891221798932) (lf 3277089) (lf 3277089))) (node (node (lf 14966841503) (lf 9329115208) (lf 14966841503) (lf 14966841503)) (node (lf 12550758555) (lf 981879284820557868) (lf 12550758555) (lf 12550758555)) (node (lf 125909316706469) (lf 7231799291609604079624) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342663) (lf 7305793441184017317910) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3178845) (lf 6272640667264605274138) (lf 1204357)) (node (lf 2617548835) (lf 1080983764853276683) (lf 2617548835) (lf 2617548835)) (node (lf 35738356244511) (lf 837768491569725492) (lf 35738356244511) (lf 35738356244511)) (node (lf 131407277777063) (lf 7453205256490795139080) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9887652997285959254020) (lf 98965106622488) (lf 1044931881579446308) (lf 9887652997285959254020)) (node (lf 15637880999) (lf 864793387331960856) (lf 15637880999) (lf 15637880999)) (node (lf 1876165) (lf 1035927976699035702) (lf 1876165) (lf 1876165)) (node (lf 16040911023) (lf 6124985642184786214924) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 981879286095626284) (lf 127557308973136) (lf 12013707411)) (node (lf 4228243499) (lf 810733702887145500) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 105561169920064) (lf 16040730831) (lf 16040730831)) (node (lf 3514795) (lf 5903633724897170210836) (lf 3514795) (lf 3514795))) (node (node (lf 8043618171440365453450) (lf 981886979388424203) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12148056213) (lf 8633886968994110799916) (lf 12148056213) (lf 12148056213)) (node (lf 52232909938767) (lf 8855473108646722584676) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440941) (lf 828747003898052630) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409392645) (lf 3359079) (lf 7453376403172240179226) (lf 1409392645)) (node (lf 15235113123) (lf 126453166309478) (lf 15235113123) (lf 15235113123)) (node (lf 12819292335) (lf 98961818452020) (lf 12819292335) (lf 12819292335)) (node (lf 132506789404901) (lf 7010510420318724866056) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 81605370723245044590002182) (lf 126452897726488) (lf 999900283486847014) (lf 81605370723245044590002182)) (node (lf 1044936280432230536) (lf 5771952152) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1035941177349128326) (lf 8634103147273783115830) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974947) (lf 6272568601973985820684) (lf 974947) (lf 974947))) (node (node (lf 10182836931262867980292) (lf 864790093830291508) (lf 1071984267951456326) (lf 10182836931262867980292)) (node (lf 35737416622125) (lf 8486340029205837201436) (lf 35737416622125) (lf 35737416622125)) (node (lf 16174948559) (lf 8634112159970596012096) (lf 16174948559) (lf 16174948559)) (node (lf 3211535) (lf 1044919785877618708) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 981890277923356679) (lf 86322065875085) (lf 86322065875085)) (node (lf 135802102669479) (lf 8412553061706957799468) (lf 135802102669479) (lf 135802102669479)) (node (lf 14899871904) (lf 828739306377019400) (lf 14899871904) (lf 14899871904)) (node (lf 3522871) (lf 8781370837496880168982) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7231862348606289805445) (lf 3441009) (lf 7453250305681208459296) (lf 7231862348606289805445)) (node (lf 125905692565667) (lf 1080949679992307736) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953526449) (lf 8855419039062914973748) (lf 12953526449) (lf 12953526449)) (node (lf 130857656139978) (lf 7305703361494888349704) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1187857) (lf 864776894657298443) (lf 7453376411968333201450) (lf 1187857)) (node (lf 129205167022243) (lf 119854821228568) (lf 129205167022243) (lf 129205167022243)) (node (lf 12175328519692063694858) (lf 981886979388538938) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8121147479) (lf 8781343810401557757964) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279781031942) (lf 1053941278180196404) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953460881) (lf 1053928081825792028) (lf 12953460881) (lf 12953460881)) (node (lf 14161584277) (lf 1053967664244621384) (lf 14161584277) (lf 14161584277)) (node (lf 3522841) (lf 828753600833699860) (lf 3522841) (lf 3522841))) (node (node (lf 4228112407) (lf 9328836680) (lf 4228112407) (lf 4228112407)) (node (lf 12953526455) (lf 1053936877918814252) (lf 12953526455) (lf 12953526455)) (node (lf 15772442819) (lf 7453151213295266594824) (lf 15772442819) (lf 15772442819)) (node (lf 3440961) (lf 7305703369191469744150) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205143287027277830) (lf 3187075) (lf 1071957877122252832) (lf 9740205143287027277830)) (node (lf 88859811120685952352403462) (lf 981883680853491736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15235326147) (lf 8412553067204515938358) (lf 15235326147) (lf 15235326147)) (node (lf 13503521126143398363182) (lf 7674728314962298044424) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11879456905) (lf 85769960259595) (lf 1044943977012838448) (lf 11879456905)) (node (lf 11879686315) (lf 8043555121041219354652) (lf 11879686315) (lf 11879686315)) (node (lf 13557596300) (lf 981886981401952314) (lf 13557596300) (lf 13557596300)) (node (lf 16510730462) (lf 7305676342096147333132) (lf 16510730462) (lf 16510730462))) (node (node (lf 50031738724379) (lf 1026920777309929483) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550856883) (lf 8855464061865049227292) (lf 12550856883) (lf 12550856883)) (node (lf 6376087627) (lf 1080989262411497558) (lf 6376087627) (lf 6376087627)) (node (lf 3227941) (lf 7305766418486741418004) (lf 3227941) (lf 3227941))) (node (node (lf 35736342749209) (lf 125351037157387) (lf 35736342749209) (lf 35736342749209)) (node (lf 102816351084699) (lf 1026915281094344748) (lf 102816351084699) (lf 102816351084699)) (node (lf 125909249589412) (lf 8191029983444245594120) (lf 125909249589412) (lf 125909249589412)) (node (lf 3195211) (lf 7453376400973216923670) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p39339 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a563da87a190c61e82949c0eb241547b6206821a82c701b40f381628f2747b43c952918faa10aa2cfc59f248f491c21544c580e21312921c7530fa148d634287048fab20b43ea478da4861e32402c7d910091d8643f8760a36f0c5c07291b705de48d28cac019232a1e32947c10d02da055a946c08f03e24a1a945c1e701b9488e91182d0a2b702448ad474380a2457a13cc06704f102fe3a180bea403038c9005289820e146c06e5287820e4a1628e80dca50747f404d528186a6037293fc089243549f63f68724a4f7018c045871924bd1fbe3b187eea4f318344338840a3cb11cc39fc0bf23ca1cfa93bc08d012613f292cc47324b1478e8f180bea4eb0c748db526b820e49aa3ffc8810ffd49ae048832901b91cf603180bf0e7a21fc392807d000e46ea1aec35d01b9479644087ff09b51fc605f91e502b11d0605f873d0e8221fc43787250fe249ac25a44ef812613ba939c8070a6549c6037832b01b949be2668532a4cb076c0439264a4db1a9429a526b801201f2934c447168d499e1d391c6a4cb04541d3921aa4c700dc04d525f8a0a018c239925ea4c3018c92fc4cb096d488618e9220a37f46fc05f47478e8e02fa92ec0bf0e7a21fc392807ca4b7018c0b88158a4b3192c27052578e52202a92ac73d017d494e2658532a37746ec13c5247a48e02fa433c88310ce1b2a91ac097246a1e32926c0632499494639487a8a49f03a403fc06300fd493601d8078a49705c40748317238d492603191d8a3e3111c1a651c780c647c4416878d04ee004c00391c6a3e3018c396875723e1478e8f1827ca48f1d0c3e9c8550fa5472e05f91cb0419474600c80bf23a21c323ccc82d0f31491603681f502c91fa643787e88fef1f643fb5243905a1da28fed1fd017d490639f80bea3a70f9c05f91d30301458e05f91630a6548fe05f853922c7458c39e523da4661142103d21f040d48ee394873485970224165523983de0f623e1c8830f8548de40887d90e7548d64168738a40f023407c830b240d48ce43a87de8e2b1c544085195905a1c4a40bc883102d1f068ca87c090eb21dc43a47458e8a02fa918c16d072148be1b68390a45b0fac3edc4490fb61f02915d1a1071d48a62a086b8a44f0db41c751dd81ee4772391c36d07d61c8c3e052258a3e03728d9c5132365477e07a91de90c303140658860a4330db490c5223817e47443c9479190fe1e42910c0bf23c646da3c4c86f0f11487e3ba872990de1ca2905c067241548760b88206a437019405f91e502bd48661c7823b07d5485e44287c0a42b11ec2805213810a0bcc04d5211871e483e8d086f0a41b01348b3520b807201e2399c8810e6546ce8d9834aa41317ac8e0c6cb238220ca903c055015947d60448067044e47d41668787240b22043c951e3a3c61e22901c06723e948060e881a723ff02fc04c91fd8e7a21fc39851df811a012c056478596062c641268b7a8e331fdc38ac0bf0e321d1a385c7850f1a1c2c38a87250fea477a8fdc741017d477e8ef807ca3f302fc25b874123ef21bc3f851f5844e09e28f9c4730ada12ea8f8c079000a055a8f7c09706921ccc8f6c8810f4d47ae04991e98a3203728f3d1e5017d47868f080be8ea721bc3a951e58ea6478e4378740a3c31d0c30b81568f5b1c543d651df801212da24dc49b0bf5477604681c510c11d3e43f874ea3b7019401d80e902e2476603c91b1817e46c4392476790aa1d9a8e1d1c30f09475e0ec8156a3ab21fc3c2476391021d8a3f6c87f0fd9474e3b191d191021cfa8e7c76710aa200a8e6c771041146fe8df8744a39746c43b8419d811e06728e4c11b02c51d563aa88550f15471e0ab8079238b1d3c8e1c87f0e4947064428864a37302448dc516d812645b28dfc277237b1c543c64849910621228ddc78d017e1c543a251b986660b920d0c08f034146de11382768343048c0d051b5869246ce05f87a5236321fc39e486180a602b238ec71d10c146be24f85faa35b14b427c5193811e06823dfc68b0e011c8639087be8477464c3e04239847208ec36c51ab814614028d4c48d0a01469e36e86eea31b46343e051a586da468e3798391234321cc3d8c8830f611c6e43a871b0fbe1122409c8130e471c8c8cfc8710de5467619e8448a3371b8c2588572a33304bc1c85197846600d23edc7230fb5465639187db08951eee44287ba8f671ecc225871b0fbd464e44287aea3230dac1c8518f82aa0eba3aec5450d711c7e38f875ca31b2214438518b910a204a8c4d1830db1461e43b87b2a30b0d941aa80dca30700bc01885e2a30308fc19a82e2a2ff0ccc1704347868e0814228517d86620b8a8bdc49f09f145e627584f8a2ef08c418182e0a2eb024c290848109dd45ce3c2887f0f491f3643f87cc897b01c425e51718fe6185e42a8754846b185c31086d881ab033c06a8034846708cc11a86d8a2df01c429084bca2db148c277516b8a5603728b4c5050a6d459e07e808180d60202412c87f104945960818366a2c721fc40351618dd2191a25fc07108f212fa8afc06b020202028aec51b0979456e19a82e4a2b308dc17051578de217ac8aac873106b220c41a51538dbe1bca8a8c12b0335453e37086f2a29b154c2aa8034a2971bcc361838ea2930d14355514786e6106c1f45145846e0cc41485143868a0bd28a0c4b1099d) (ReplayFast.packedGroup 6 0x4c9e043808b0b3a16b450b8a05146f152c2c44a27946e021c045808501124cf499986cf0d9a1b6c2c88a3d142e166447886f110e61f0c4248651264e4cac334902b1dba289c38283330156127c99685fea66728dc51c80870116022438186ff083219a419d86510d42213c28f87e30f9616fc99983ed03f627244d3844d068a101c492533d946e4cf438186ff0a4a0cec350533d947a1b6c36780870116022499e86f110e6212499386530b261b1c50b83ef0b32269c20488f0a67b022c04487c50f8e21d442386530d7e1bcc51e533b8f460be299cc6cf0e0607bc37f833b0d3203741f9854325ee08542df53278116022432886530cd21b1c3829327266f0fcc4d353358832112a16dc2db0cc14cce043808908320fb421689a6a663021c044840907da269a997c36d07dd4cb611882e2a657022c0449322a65321d44255327810e02241f753258a3a151c06e532181160224334868526414c8e2e28652a643194451b531f8a4a1a8298ec0670fea47dc8de931ba3f6003c13c5319811a03dc06e531788f212f298ac3e70855485690a84eea62712dc93e807ca623079410a9150a61f07ac0829284a61b01942b6886d22e2057a985c5d90cbd109618c84470e8a1f542125309807a132425b9307a4fa01ea982c32f0d624c0e28f86a082c7048c0b15301811e16c42d680dd004a066a97fc1ed024606628a8c58b22a14ae604b92b90411081e22381d5040d4bf60ef83a702ad4bee08e81e50372066297cc47925614bde0cc819d0256164297ac73301354bce8ca8278a37f021c033832303b646fa905c5e124151896312862b0db14bc62a88596902b152c40a8576a5df178c36c52ed865a0d9a975c6eb0dfd121624284830db1474e044831f23a5488e044831f07ce488a974c3a7021a49d43aa8156a5cf146c26252e58d1e1bfa971c21f249a470e8e18276a5c3149c26252df8e4a4b762848830a5b711e48ae52d980da07cc06e51f5806e13348fa807aa5af116422152d58ba617ea969c6850cc54a2e036928aa5a3035c10d52cf806e4aba966c0e1006e01e2965c1f708854b261f381db03014b1e19681f7250d45ae0fb916aa58b176433252c388d612d2960c68701b948960f9806d24494afe01884bca57b082495dc09925731ccc3b9516b867645aa95bc52709854ad62e98664a567495c299521fa43e0822958c52709794abe8fa8078a55b0db41f452ab871e1ec43ee84488e23056430b8710a55303dc10d52a78ada057a8e6c83123994a96104925b0ee94a3e9478442a54707cc0b452a18cca174c2f0826ca53f0f94221529d8e5201f294dc5f9057d4a4640f87aea51f0cec37f528988d612da941c05501ee0c3c93dc1c90159219693a875523ad205640a8864a4df0f942228442a4cb1ca403f52638e5201e2930c7210d95496e3a6813c88ff471403c447d88fe11f436c525983ba20c292ac079238a475a925c7bb0f5d47be072804105e647ba8fac7270e6602628f9c17123ad0f5e3c48276879f0f3c36883d68ed34a443b451ef810a47ba8dbc085236d47c60429282a377019c8dd51e380ce478a391c6e10e45476e286927a8e1701a4385488583a6476a441c0ed24dd2206284853890ff0c648f8487781164962437c32324c921b628791f290d7074c947486980e24a22431c1d324b521660e9924a90af141c9304851810a498a426c31d23e901f6031807c80f3018c03c407b80c601ea0c0c087030109de03382768137021404d409f810a027a166c0890599060e0438182830f021c0c344b780d212da04bc085012d137604584dc896b01a425a44bb80d212ea25cc06909710616043818484f7019c13d427f80ce09fa13ec06704f9057e032815e82b301940ac415b80ca056a0aec06502b9055e032815689b7022c26d44df8116137a04cc08501310276042809c85a3022416844e181161382167c089059d210e43b8842906f21dc41b479d91061e723b6c8830ed91c3e437870e8eff21bc3bf474d90de1d32418c87f24a91c2643f87088ffb21fc42847e590fe1ff23f1c7e50fc51f2e3f287ca8f731f943dc47a38fca1e8a3afc7e50ebd206e418881a902b20c440a47fb90621fea3b7c8310edd211e431884c908b218c42247f990c61fe241cc8631071207e442881e907f22144234821910a20fa3ecc7d9104121563ec8858905f1f6441748118fb220423f5c7d90fd520b641688568f0320b43c0482b90aa20aa3bbc8550eed1c5e44087168e1b220438647e791021f9a3bec8810ef91b2e43686ca90cb21ac365482390d21b2a40fc8650d95166e40f859a9043208c2cd47179042166a00cc71700311c4e38980188e231c4400c470f8e1e0062386c70d00311c263848018840f03a40318206a4eb019c93a51d7822a01948eb529783a24a5a8c0c091230145f6048917ca2ff02448bf5177812245da8aec07122b90a46037829085d3024417442e181220b82171c09105c50b9604882e4a2b302448ac42e781220b9a0b4c06d02d105ae036816a815b0234056416780da059a0b2c06d02c9454604791508337023c0cd4199811e06620cfc08f033d130603884c0898701c4261516f890245ba94cc05122cd45160379144a44b0cec9124207840e01e28e4c06d23914a5e043810f034a0602905c5df00691d2e01c80eb24161c9c440874b0279)) (q (ReplayFast.packedGroup 6 0x5fc5b689a7014607342a193eb8ac2140280cc54327d60fac3e4881b0b12166426b901916d94f0e36f86bf0db61b0c36e8d83141a282c38187010b6616c4334869f0d2603745f58cf3081216645b64beb8a86361c2bd93eb27862fac05293eda42a13f29f5c5430af605fc5b693e9814648549a353e7907e1eba9f2c2190a8616fa9f1c0a509f94f8626b864ca7bf01b40b2802901b94f7643988350bd14f6e34593d98dd21bfa9ebc5c50bd14f56375842f0e054f4e27584fea7a317149a4d3490c994f3e2e28833107e19329e6c66b0b9619329a3c5432033028c27e5011812602449624fad9c7a42dc26490b89e8b42bc85d864b218526862e285eb11bb4d1c41e4897912e103c46e859925e2268279bd0dd1e260bbc8774f35a31615d244bc897278e103c2cc89009e6710643dfc6e90f7d25ee20c87009217024c047859491af0c7441848a988e6474244bc8971152103c48588d725e225ec0bf8093011a0074048808f204e3b6416482f1131a406420592a0921722a420786e11e66166420592f112a2024c04684ff091a127c4858a149e671b84049808d0816235427f848d093e23bc485c24d2711233e33487049183099c2fe48a9a5e2247c2cc840f119d226e43987b1245d225e79a889711521034485840f07c2241444d83731182233a75bc5eb12df20e43da48a991523cd249dc36b026e0e4244bcf35112e22a64b783e1115224ec1b5840f11ba230609b88c10721225e2078896943b144433f88e9905a1d1244bc461112d22e68c39226912f0f8479a93b90126024445c88d711aa225c16488f9256a23bc12688c1244d225e46a8897245e23063dc887d229d225e44b80c1003a02444608fad02aa23a2460c16d02e602046f848b9805200741f0814b05d64ee4049808d012200ac0478f45059222e47998f371d6e3b440b688c111464ad413688bd049a3b4a45cc3e102fe4bc44a8817f005200740a58f4505920bac049808d012200ac50e88b9256a04dc1368a15049a3d040d38e9c9e6f0bbc17881af20220a8c8054f33811a023c74c82ef05e23cdc1518f32a79721cc3d89226a793024c046854109f94efe2e285ea9e8b02449df93c9034e06ac7a253c9a77e02340488ea1034a3b8250eca1d11f1463e373918e9e6b26c479a840f120205fc9e3ca2525e3024c04792f09e6b3cd420789009e6b4f1c9e481a3011a00a400e8091011e0f84464814b12d204dc74c8f3305e23cd29e4c1a3011a00a400e8091011e0a8c1f088c9029625a409b8e991e6e0bbc79a53c7881a24ca9e2c6150db14f0e16483ef0c9e4f0642387c6a77f0234048808f1dae403c0d78f34943b05fc50e53bd8126024496953bb8dc20eba390c7c30f790ebe1d786f30e4221f2925d24b075d4ee601480cb02d54ede34286b88e331c6425a53b58d7e1b142b953b3847a08fc36c53b181120c543a253af80ce087c38453ad8a2211cc30484baa75704543f853a98116143c41853a78646078c8fd53a581ca03bc6da53a3843e094a9d0c1ef07fa06629cfc103273b07a406e539b82064e660f580dca72f14a426142fd86520bf411882e0a6e307a49b85395a0ea43a4882939383d20cb422e8442896704540ec8065248247ec90d870d0f1212cc13f53919e2600fc7be538f88961f743ef87b1271b21d48a5538b809e02029c4c5f1270f455437853858b8a17ba9c1d3290c9d4e06354937f8e3a21e29bed233229d4dee2e185cb197d4c1e98384b4a6f3201400c43b3820a03dc75743ab87561b0c1d953778b0a136a9bac47909f54dce0ec811503014dc61968442a6df496c39a536d81220ccc06e536b821a045474c53698252464a9b3c70d0e4d4d9603c87270e6621423f8c0650fe14d8e177822705954d8602e8034a6bf176c9aec6ed0db11e4e18a83490f260b2a9adc6a506994d660f6812302d54d2e290934aa3cf074c8f3815ca6af07bc1fe833308854d561fe917ea6a7461c3ef53518b8617aa9a7c821106548262e19208a69b04740cc534b890213129a4c5e9106e212a9a3c7b9071d4d162a88562a67b02140449338a66f1544999c49f0ac54cc61bb83a0a643063c51cc4eb0b2d289e24f85fe942f13ac2c84985831e164a4abc8730de5207640e8390924b12342f448f1828a158a448c5d70baa00d240ec6c30de51f2e2a8859086bb0d7450b85ad1122289c1ae8a170b5a261440e87cb010e022499e93210b261c1420c83ed266d22461ae8a170b5a2244041933286bb0d744ab8a389033022c044865086bb4c8447885b10b66261440c87a11122020c04280890a821ae419e835105ee24921a8c35106b923c69908985103a1f2c3828419266216644785321930a20644239320a67b261440c88470d9e4c8437f5327934e16fa51ec705140b1a4434780dd134e151c2df49c98d2203724c2d327130a1c0c20c933d0b7e07ec22b89c9140a28f49a1c6df26831bcc919d23308954cf62a0933c934f085410780dc930b28f43758985267a4c9c4d3934126421c142a085bf0d7207a422b810304354d0651e86db267f212c43a86f2934f4cfc20784092662272420d89a6a67f1f1443a914ea67b4c9c44880831472289c4ab9333142d4ce61a282f6a66713ac2ca93390b21255e043808501121664478840f0826105420489c912ae24944d3836d068a0fbc17b87a10f8d) (q (ReplayFast.packedGroup 6 0x37e40e9806f1c8639ac06980c300c2051c1ce93011c623834024821f010e04541ed86df0dde21e44388845231615cc2a6854b0e1e1c4c45a91fb237a0554285827f276a18321edc8c711fa0554100899107b6274a1d4ca0f1462229c03580711cd63a242dd8e1d01e2045c0378e4300da37e4030897507460ea41d283a70dde39e443988790f621fe4268888f1162516437e86fb1d1a142c302886708de26641ce8e310092087c0a64999928e0f8c917842d13311816038806f0b82181431e8a0292eb01ac03885bb1c3a03c40368df903a6379c73c806b00e201b46fc80d1004a516437e86fb111e25d474694110a16464c90d81151c19379e03580710b763874078806f1c8601b46fc80d301a20094013841912ea4fcc37594111332464c706886f07ce14147288e850cb60ba2518c8a700d601c42d68e88914f045c038806d114e13342648a31227240042dd908d02e2231c45886df0dde21c48c585730a9616b445a4a3180e201b42dc85bd222e400c8478171118e22c436f86ef10e621c43d8918b28c60e6c1c8889e914f045c6f385b900e2229c2b09435221d229e08b8a31004a006c45888c70dbe0e6c44f814b081246944534f51a0f2132c83a4f2fa10a132c8434de79bce3cbc26585611e7b44cc2de90889e5f01c47974de780e2379c797c561225d379e0748a3100de01b42b088b1110e231c89b8ffb2222432c25884ad0dbe15a43778871023211d418b8de3856243da6ecd21f249928c62b0807100da28c4265912f1fee16eca304a31946244cc7fc85bb02e2421a518c5b90b7a3fec0b89088822f045c038806b1bba28c47c584cd01da50dc03580711bba01b47958f8d0b763d340b8806f1ec2231c4438061093e22c445d86df0dde21cc438883523164ed42b985ed0a9a153c01d821f26ce4932518c071022e16e47c64117822e1324265806d146216e42dd8f4f01d250540378f6300da3cb44588887118e12c42b48571095a1bbc438811908ea0c941918f990dfa3e02518c06d1f2a3cbc7c385bd1ea250742788a311e7a51442ad8590946303a427b8eb10457069c967411780d6378c035806f1ba601b46e58dd70b76373c0e985b91bc250dca1f8507098e03c408b84b10ad215c4115860b08ea02140458daf09ea377a305c06b00de374c18b82b11ba908ae035806f1ba6087c11581191ba220cc43885f90bda1bbc518447583a646ea08cc22b0452207a08bc06b00de374c0368dcb00c2223c50784751bb20c8c1d391fb243647dc00a8117023212ec305860728f137660358dd91bcd11d6304832523f647dc25d801508ee11d490d83a9074a51e6377881f10e1376637e8dd8a8ef102c207814aa8eb1584734547380de01ac2b08e40a8e31bd426a946f8ff621ea92ac31700c249043a294090e1a46f43058607022e046413b881f029a21c437788c6a05f01c40368061205e3b1c7ef91b71fad40be074817110b24954817546d8646499a31dc7b1072918de31d86cd0c6d3d6e1558f5aa8d73f9c0b89072a8d34454a33c4c9221d51960e580aca6df06bc9b75013a8ca404c0d58ee4a8cb06bc0d28edaa8c71b243618572a8c305c4842545f80e201b47db816f1e9951769ee86f4a8b713ac32f51e7874e0c8c8f3545980de01c40358e43064a0c8c74686fd1cf102ae0558500a8af087ca0454138dd2504aa2ac47309b5514e0ec93aaa8a30344012819b0812464aa27c2b10d7151361cd840f07c5512e3d8838ea893170c2f4489b91361bd2a23d4471b6a06ac7015447835e06946d95445849a17c29b7d36f013139b60358085011636fc27a8e6ca88750d473547b38f6648baa20c06b1ce550fe0358de4a627005c0039312a87b01b40358e00a87701ac712543980d639a2a1bc071286e132c2668f84a86f01c40358ddd098e376aa13c06d00d6509a0a6c151029a4742a1ac4cb099a4432a19c4cb1d2950c6926872504ea20c2955c36b25554c262359308a85f4a441c7542d91ba4d42a15d2510695509ea1294271bae01b4035942982da37d2a13c06d284a01ac70c5425a84a05c40b98f26a84b3d240b78fb0a84709fc3aa815ea84305bc7f5541f82e241eaa0ec16f02e23d42a0dc06d00d637fc711816d1bc53dee7388fed02de3deaa0cc7b10721505e1d39082a82b05c40b98f2ca82701c4037868b0c755046037806d08720dfc1ec48bf917e22b425888b0a81f01c403785d10c715036037806d085e0f3aa05c72b0fe6132c25a800900f505768e2815ca8130c5c8dd470b8e1609e2a03c6d30dae0902a02c2e9080e0b8aa01c1ed02c9500610f93ff864a09e294ec533253a202a9fec04b01ea02029fdc0d509894fe629484c4a7ef176433353f58d2a176431953f38dd61c029f8c58b23254fbe20480aca78716140c3501983c60c9c2154d8783b204540af4d7780ca07843a24cf381ee06ec0564beb89121b62474c31d04fd19ee474867a941b129402c85fe903748cc37a47c983824d32360c6dd0dbe1b8436d8caf1b061b046bb85ad0e061bfc20c84390cd21a4c6798d870aa21b0c35f85930b2205f426b83eb27821932360c6dd0dbe360c3708caf0d861b6c36086bf278610fc220843919e6283450587c90dfe19a434e869317d603723e4c419141a282c2ce85b10dfa037480c85d92616198426b82c307d21f2440d858902fa) (ReplayFast.packedGroup 6 0xac47b6885924ce0e8c2218f7e9e83034c012801b004e0e6c518814b12ea0ac40d184090382513417083a3205d3cfe069807100c2009400d80271e9a41d4848839b1462052c4ba82b103461024a268ee520ca0b841d191b720b93ca66e384cd0aca045c2ce8071222a3ca47c54f2d874e2162794c9990b7d3c9e0b88f25a43e01e2790c72500f1371e2b2815d022e01c48868f851b8e3c844cc90849e47180c3234f218b3a07ec2df4e958812110a6e3c15d0aca01c40368ff70b7a42140b8852d099e282e3fc88c70ebf21e437a456582ba01c403684c9099615943af94691b8e3f9a3afc56500ee132c26481170a260574037806d14163fe4864913503c215b444782ab05621d7a505c5650992057403685bd14163ca40b88f4a941716f42a0856500ea13240ae8117004a006c74a856d02e2422c1cd8a311416052c1588917081e418c1a289b89d2b144c0368ffd1f6a01b40378fcd00c2009400d839b1462052c4ba82b103823b147ee8fa1010a0c5c9004565822e057426484cb0aca3a362b688b08ad70ac487a45658a2601bc0368ff91f9a221c463854111861bd42de887910e23ed438e80e903ae22fc30188b10ad6159408c94090d553a161d191e28ebf429c87a821f0ebd371e0b88dc58b7a41ca3afce85095650220aec56102b908ae036806b03ae07846f5415d822e371c2898dc50b3a034c06880c300de01843af8e8d03c215b40ae943f1f2e3d9427884f70a8216f47c98eb31ea6022c0708171045628ec8f38f3f1ee63e0c1f9845f06ce105497b415d822e371c6e2875f1d1a15b4246815d09aa1fe443c8e7f8dea283a0aecdc5022e371c3af8e8d0ada0784289806f0562057473f84f709ea3d8c7b88f91011611cc7424e7f80de01847578e9f1d4613c42de8ead1d36022c0b88a3a82bb144c74681e1056215b40378061010a038473f84f10b7a0aac7908f5d1e8e3d5c74a8171249a50c40ae4f2181c200dc042806f00c23c840b88a3b00f23d5439382f325e93c8603780611e8625947a04e9580c23d1c7b78f5702e221b493e924c9cff39fc7b84e8d80da3cb427b85bd1e623a5c78f81d71d1a0ac47924e8d80da01ac6e580e1006e3cc40378f2300c225941558f209d0b0c5c0758061147647ec03a91f724aa12ec0098273243539fe070803700de3d8c03089651eb51d7e24f875e8e2b1c5429b460b80d6182c0368dcb03c2018472bc7471c1720bc2d3475f9b8e132c6e2806b1bca182c08b806d1b9615b40f0806f1ba6144c3af86a30a62191c30182ab263a374425d821f002246ea3afc06b1bca182c0368dcb03c201843af8dcf01e214dc40393a91062377c04284f51b5d1d7e0fd88b1141e05ec3af887d0de9371e6e2811700e2371c2b08f8b00e201ac6ee8f8f1c9e01b479581e10a1203b40378f6100c2382c8fd87470efe1e244088e570a6e1a8c3238603055609e410f8f589caf17942fc8f590076087c12b888504ee0e2c7a683a3074e0f8c22d8f7e9cab087c13b4e4f80de01c47b0831705623db2705c071010a022c75584f51f11379e16491469b8f045c2b080710b7a3d3403580711bba01b4795817101d207842ce80d109e213dc2a08f891d56022c287803704563ce46e392f703464af26e3c06b00e23774074806d1e5601bc7b080d3018601841f28403080e0fcc1b38f7f1eda0e9c212422b82e208aa6e2cdc5022e01c403685611eee3c9c2b68dc70b7a3d226e3c06d1e4e01ac6eb817111613716038806b0ac2290e6eb8f7709963de2115c0e9045528ee075831710621fc4392800500f128c6012801b082210540a54a21844e46ea501c31d2405274e349930a935b03ac038806f21323bdc01d82f326c9267616191469333009400d839b038e052a4c8ce0d12f3101c0cc4965862e087c179896492eb030c00d946492cb47c404d84af0e6a25363c48278914f01bc0358317062a38e2237c0d300d6009c17582e108de36dc1768dba91271b84907919088df0bbc1798e2887531a4c380414785e2392a08bc11700d6229c0a385b91ce23a5403583a90562398a1d4c025003651dc035806f1c8e034c03080250036009c2b08e810736052c1f181a3082a072c20483a31b8e0b8402191b71cad051e453811700d6051c1d48e91098e158474043a9822e229c0a385bb0752131c035947328ea141c2378003000e1584036806b00c2009400d8df71c36074c078839b116a052c18e944d23f60e8c1eb446f912611bc45ac0d300d6009400d80270736052c2b0841508120b84727489380d61584741446f91260ac423748938a0e03cc302c39b044e0c74044806d00d6009400d814b0ac237dc0e0944d1c160e8c259446f80d6158472e43a9822e229c069806f00d60184012801b004e39147378e930ac239fc1cd814b03461054204944d03960b841d18dc51caa010c15891b71cc1051e453807100d63a1c1d48a31114e01ac0388e890b763874078811700de390c0368df901a200942b094591cfa051c2378893118e28844b281550a9626443759411232626b4706922f06da1ed43d78847242e462c9da919b14761814334850b0e0211d420c822707d11816038806b1d1a1bf43498e7914860f9c327446f8dbe1bbc43988710f62462c2b9854b116a25340aa922f12f226741edc6eb2821051e03580711d120344a2c80f100da)))) (q (q (ReplayFast.packedGroup 6 0xac4848474b822e01c4036856f1f6e04340379053025e0574a2f80d1004a4a4c18b87250f221d3c97e90810e96068c6ee8ee520264e840cc905d07ca4d8a6eec11702ba15bc03890750e96068c097945f00de414c94987250e5a1eb4393877d23aa0c5c07580390186006c05682eb06964244037807120a63774155904a9bbb1a8c175821f04aa09e42f28f228e9701c40368fb7021a04bca2f806f0e96414a6edd293062e46c22b7c56f02ba045c03880c300de01b400d85bf1bba377c0d181a51bc213346ed9013204640f405684f5060e0c3c81f90292036022c2828fa3063a22126f0c0711e3225e48204ddf82ba045c0b9856f0b7e03a401c807100da376c03c872b0eee08240e981d11f45376ea2889791bb537762b785bf02ba045c0b9812f01a2009404a81af112a10240e691931bb7163427e48138dbe204c2b94dd3839a22526e5c0d301a20fcc2214dc383a626460748f2692f3034406180250036070c4bc80ac8adf15bc0e9806d00e2075c2dc90028adf057408b817301d200e42b792630ee915be0ae811702e603a4068807100de01b40128209034606bc2b78ef720263b1c0cc83f307ee3c549748efe8adf13dc27980c30346006c05681a502e603a401c80d100e201bc0368061004a0c1c1878407033240fc80d9029207a408c7d1846d249a043446b872682bb01c4035811701a6030c735815d0ade38746e58e871322038c0778dc31cbe117c186854106cd2646035807100da37e40b689909b9701ac038806d1bf205b40788990911f06bc44748d78112089c386488f81c602622b7c06b00e216f42dd8e871d12223c2b78e5f05623a2a2b7c06b00e201b46fc81e10a1201bc7218061062e03cc72b45678e9a1d92238c0d1004a06f41f9819882bb01ac0388dcb1d0e045c0368df91cd605740aa816d02a638742dd8e890a1201bc038806b1c86034c06880c300c2009c230821b0392102420a8dc305c2021407392211ca10e9646b873082bb01ac0388dcb1d0e01b46fc8dd30b763a240f0856f0ace14244638887133201ac0388e87022e01b46fc810d00de390c7358061091a011c0ae86ef056221c472f8119062e03cc8fd91e10e1e0e94238881e9bab12349a24dd380d601c470e88c70dbe045c4cc81b1022e011c03580711b963a1c078806d1bf237460e9810d25492646035807100da37e40e9810d00de390c06980d100c2264410487750ee61d4c3b1886b25fa0e8c73c845308860f941f992971c192646038806b035e370c06880c300e201ac012801b034606944c880ac9b9f06bc95e4dcb80d601c42de8dcb1c39373601f80e326dd372e08b806b00e201b46fc816d0a5a282c2694dc7893e17ec4fec6d30ac52666377946f09a122d62a885910f9313c42b1460580e201ac2b2ce1b1c42131c70e415d80e201ac7458e83098e3a4a0a6c4c71c89051e0428061062e039423791b4822f15940ae811700e201ac3e4814713fa053470e89991bb90536035814d1bb6266470d414d80d618142de8e25029a0ac470b414d80d601b430285bd1bd615b46e78e250456144c18b82ab116a371c9d2814c8c0b131c0358605133238826e0ce0b010a0c5c072874693fb051c2b2815d00e201ac7358e691c32251e26385bd1cdd051e3e4856502ba045c038806b03ae051c6eb8e6b1cd2144c4a389fd116a36fa4fec73b00d60184012808501c6010c3a38323063a399c72680990346069c4bad3a11c11251e03580711cd601b46fa856d0a26382a0a3c7c90aca0574069807100d6018401381471cfa377474588b51b86010c1cd8a311e720ac40d18409289a397c17083a3236e394245aca3112e9182e036806b1bee131c6fe414782ba159408b81470f91181603594371bc1051e069806d00d6018401381471bee372c700839b1e720aac51881a30812072ca268ded05620b846d883a3009237cc8db8df0828f15b4069806b004e051c1cc8605055637946e48f39054628c42048e6505c2245c1778e588c0b01ac1878975055637920a3c56d0b3a07ec2df851303ae18140a382b109e6182c1cd81cb1e71182e0358dd51bbe03bc045860a8c0b01ac6f28e370c020e6c5188917128e09344fe41478c0a0ac4069806b004e37547158dbd07363ce45188409122e0b840a3460580d603bc18b8dc7029a376c6e08e2f116a0104302414d81a201ac030802508d6245c20a840708223ce40cc8dd11b5e373410f8049010a12cc0a693aa9b8f01ac237840508123ce46e882f31b5d1f262b2811700e201bc036806b004a006c7218e3d1bde374c2b68e49073628c4155814b12ea0ac4204891708de38ea2b2c07100de01b42b28dc7099a1f2485c8f611f9e433c86985bd20a605c4037807114620aac4ba82b11132426477b82f321651f266e3803d0aca045c068807100da3ca42de8f3f01d2075c7278f771fd23cac79c840508221f244ba8f27206a069c7874f39804a006c0a54f2b80da01c47f480e91e55393e074807100da009400d8e4f1f1e40141cd814b1e57068c7934e4f81d2034c068807100da3d047958e4f02e23d0c7a382b11eda216479392671efe0e8c0d18443080a3ce27a3c45f08a63db47968f7e9e7301c4061801b015a3aac0368f2b02e2393c07484171e4e499c0d38f7f07e63ce27a1c07100da3cac0b88e4f01d2034c068840d080e) (ReplayFast.packedGroup 6 0x22c035897909e6383a2fcc3a326ad12b63ba87710ea620c42568158829b01bc035814d1c8115be03582b11c4909c694987270e6600e404d82eb021a4a4c392874f25fa1c9c399803900c20094013827101320bbc0d181ab0ade0aac80b908326aa41822b7d049208e4e84805447183a6043423887530eea08240d78f1705623c2223fc0e909ee11fc238c2571bc644da232c1d301d2043494983170e4a1ca43a791d510c612c4256931a84e3021413843a58992132c01c810d00e201bc0308f2f20aa42541d28ee7010a0384155904d04e3087c138924d09524d9a1d2c3a5055641321d2c06f20aa00e4030821f09ea0ac48499069011611cc9b3929284e3087c04280e1249a1c943a791d5275e056425580b904f10576097806b288e374a0a3c117025e0574a13806b00ee01b40a38df5099616f4a104147822e04bc0ae942700ee01ac0b78271028e15b4232427180d6045c097815d284e01dc4a39438828f09c4035815d022e05bc097942700ee034406185bd1cde141c0a3821b0b7639c40f08e6d034601bc0358e3d01a6018401381c9082a10246df82e101ce02641d28e4c828f1114035815d022e05bc09794270b7a39bc23880770a0e01bc71e85bb042e39c444f81e11b7e118c20181471cb511c6035815d022e05bc2388dbf010a09c40378e3d025e509c0fd807701a2030c030850701ce15bc10d85bb034639c44dc8a0f0132078437a873110fa20c43f183170646113a2b7c15d022e05bca2085f90036009c206840b04d911c60ae8117025e4a0ca13427180d6057408b816f025e509c01f80451b7e4a0c716415d80d605740368df500ee3a34138815d00d611962dd8e7084e3057403584651cde510403b8507022e01b46fa810d01a6034406180611c32221c0e980f108e21d4c4358159095215b47388271017e1ddc10481a3034a4c047044271910e01ac0368df5021a01bc71e8061062e09c472d870f008a0a9c716447180d601b46fa81d300de38f403080250eea47ec1048323063a068c0d28e6712ea3932232c06b00da05746fa8077116215b42dc8e7082bb057407580e100ee132c264846521da439c27b8f0688cb057407480e100ee1324232847109ee3712238c5bd1dc511960ae80e901c201dc26580c300e2006c7888f51061a49ea0c0c78104a9057608b803900f21c943a780770996045c036815d03023fac08685bb04ae44720c0c5bd02bb060408b806d110e1c943a7872700ee132c01c806f00c241e47f590bd10d6074c0868159095212b40ae870c83031cac3bb811700da16e40c08fb11fda075c10481af034a3b0c4bc8f9e8303045c44387250e9e01dc086818120f6095e0f0856d02b1060608b810d0e4a1d3c393803900ee01bc030886310d6074c254856d095a1c3485f815d84e220c203bc11700da01c403b8fe902ba05bc2b780390b7a44540768f2100ee057408b806d00e23fa40b7810d0ade16f488a80ed0b76445c0f08509030210640fd80c300361d3c3b081570746095c9ca83e508e210242039035015a4dcc0d58f0e84af01c403790b900d60184013833d062e20c40448085010e43647879035056e0c149aa418180da01c47f4806f217201841e7910506460e9c44591e080ef37e408b815d0ade119401c807100da16f470582ab04ae05bc03b90011fbe3f1444a8ff311563b1c44f81810376043c7d148ab80da01c4037816f1f9e00e4030808505e6229409b85bb2746400c3bf8509274d2296179821f062e47bc26784450e6a1dfc3c493a304ee0e2c1d183e2830301b4038806f1f9e0c5c2de900100c2227c0dd81811f461d9c04381db017e141427a8ffe913f0344061801b04361034056418180da01c40378fcf062e034c0308027034606ec7d1808703b64b240c08fd707ca13d41708fff05d614148da84450e952256036807100de3f3c1558fc5043e0c5c06880c308b6229410d83a3034609dc3c38733099e1d2c76344cf85e6025a12bc15d022e15bc23280711bf216f4705803900da133c07680790e4a1d3c44a82571fbe043497e90f1114a16ec1d190fd03c2055a44ac0710b7a382c1558465007201bc0368fcf21660434036807100de3f3c076888700c201e4392874f112a431418c81df106214144d684f521992256036807100de3f3c45283a30b76055c0f090d084af03b4463888703f600e4038806d062e4a4c39287270e5a1d3c8ea877d0f5a0aac44f83a30dc21bbc43c887d108a1f8c45288ab043e09e412b8ff3021a4ebc2e6860d08964d6a12bd1d5062e087c13c888700e201b403083a71c1a18342e685c3275e095412b810f05e604d47d18ec703762252706d35b0a16108c41848ab80e201b47e290a3021a4bf2452c0d301a2030c22d84430812086a44fc07100da2294971827707be0f747e280131156227c97e938e899f045c0ae856f00e237e42de8e0b118e1234232806f219e43ec267831701d61fe443c82ab0dde42a437092e29c171194705816f110e16ec0b7807100de0184869913b21fe44f418b80ed2526078496f4e0b80e201b48024df98ade16f46f0c4610e9614026efc34508a1377689884cd227511961588ddd08ca034c06880c3004e086c204841505c20a8c038806d200a42ac8708f1b02de0bc444c4ddd88ca1d2e06880c30392086a2b7c0710ade41d43a5906500e2)) (q (ReplayFast.packedGroup 6 0x1c9403c82ab1f52087c17984cf026e094a089c4c90b7201bc036806101d205cc089814d1ff63f347fe8ec50a260ac44bc8fdd1f420c5c949808723610536036806f00c213dc2788ecf1d7a3b3476482b10a26022c6ed8ec0822705cc0748039035e3c92013c01b0b7216f4036806b023201dc08b8deb1bfe08ac0898761004e36c2089c51300da01ac27b89791bee13cc6f4846b1bf6043c0d2858509b6473c0c1402780da01ac08c801b00ee051c2de85b91bfe08ac2898deb022e00fc07181af1c0201ac036806f1bde01841588df3062e490439984cf055637b200dc06d023201ac0ae8dfd028e01dca1e8117056237cc079806f1bde0c5c28380d101860094013801b081a10542038411043606641f18deb1bd20e8c0d281d123c612c4473401b8232057403b814d00da01ac6fe8147287a045c1588df300de37bc1558ded043e009c02280f3062e141c030801b1b620bcc49788990226245a138c7350efe095200dc027018601b40358061003625e40568de909ea07240878dfb1bd611cc0e891d0804f034c036806b004e022404280871be236c46f4830707ee0b82089c317096212a436f940904f21bbc3c3887110f61c348c5871f022605e40eb857482bb01dc08c806d028e045c09780390996401c0ae8fb9282a03a408c807700da132c8038147118e09c41588fe084e3221c08c806d00ee132c0378fd1200e045c01c814700c20c5c9498725055647547e3821f25c609e437084ab0c0e1bbc384887302260444433415d80da0aac7e382b11fc203ac036806f1fa20344061846104361d2c0d188a51d950536036860b0992132c7fc411980ee01c408c814d0992132c0ae83a51e5e16ec1388f3c874b051c03b814d0992132c08c815d226a01bc864811702de0184232856a82bb16f408b814d02de221c03b84c900720464086814700de01842dc815d01d209c4865846508fe11c2138c117029a05bc746807682bb01bc030908920a2422c0f085130ada0ac451d9062829b045c03b814702320534097816d0ac615440ae8de10c09057603585bd0b72388c2b7856d1c2e27e4a288e030b0a387c27984751b6905364638887023201dc08b812f00e201bc03588b1117e15b42b885630dde1b3c36988790c7a1c74334868b11861a9c354852d098e053474084ad0b76386a08cc117091a0464138816d118e51c413880e9022e00e40ae816d118e221c246810d00ee018445888bf095215c43778873106a01e4320872511761c242e485e884e3051c0ae811700ee046425983d7091a09c450584d484e3045c03b81470232057425983d700de0e9427b82b1116216e42b6905720d63ba407582708967051c0ae811900ee045c2de82ab096605bc4438039021a01bc2dd88b1095215b486a90ad275e1c9494982b1220112ce2de8119091a01dc03584d50ff221e42dd8e910ada39fa1ebc06f00d601840b78e151c4213dc1588db51c2e00fc9d283d688eb01ac0378e1500c216e4a0d81e10a2615b46e0415d8232045c23a815d02de12ca435c59309dd12ce0358e930b7a389223ac11702da0576463811900ee01c403788b1117e15c431b86690dde21e438e94130d4e230a08cc11702ba05b444380f103a601dc265814700de01ac23781191b92392427a8e8f095a399423a8045054638da256c16d062e374a23ac07708e601ac265806f1c92045c0b681d301e2221c08681471cca0a8c71b93af0ee23712237c03f1b9d046608b815d02da051c463888701e2074c03b85070996043403088b1096212a42b885690dde21c443e87e305560464022846f08ea4ebc4dc877106461124106447580de01ac6e5446f83a605b4069806f00d6009ca2b8db9095a229c435830705c10466037806b1c4e0ac408c8e2b062e11d20aec15d00ee132c0a3811700d6222c2378dc9113e085c3a5446f8556141c06880c300de01ac158846104361d2c20a8413081206f46dc8db71b7a0f8c2378db3008a087c079831707462224259488b899601aca1d888b008a22aa445c06b099636d427a8e1f08e650ec283852d021a45ec44549ad8f0e09da445c08b00d601bc70a82b11c2e0c5c07989ad0d4614dc40482ab111526b6035806f1c2a01843238603055626b470949658f0e09e20aec52d012a057427e43d787ae22aa0aec11700ee051c073803f09960434035815d287616eca19856d1bc5057608b8077028e039c01f84cb021a0344061806f00d601840ae82ab0b76378c23082b10ada086c7318e471c6a105417983d71131057608b8077028e132c035806f1c2a039c01f80950a5a01842df82b11c2e0aac70983d702ba1634a2843d7843e0c5c90989650e6a05441eb4de381a2030c03585bb08c2086c0d181bd082602641f1873507461d4c6c3815f03c238426e5c2b11c7512b60e9810d00de01ac03084ad23c2083410483a3088a111c0d28e3f1b9638126e9c0f103a6043403084ad1b8b06c41044a0f8e361bd24dcc0f103a6141c25691e1041a0e9c22449ad843e4bca4bad1bd04f1251e2c6819a91570aac709489587e245da445c06f00d601843ff870d09ba19244458895044e0884713489580de01ac71c821f1c51222e0698027060e0b8a435c0c30036101c9f7478183a603bc3f84761810e021404480d301a201ac01280270ec236cc6dd83f705c210540cc4761810e) (q (ReplayFast.packedGroup 6 0x31cc0308c649f033e043778873106a1ec47c48b7d288a2c127c4cf83288a3e1e5d98f85927629c27c1ccbf12762b8a1ebc61b07ad3e066d28c051b5233347bfc24d17d625bc9a8476f8ede3d2e2018f4a9eef172c6d04f718bba1b627b7c0531edb03e40564f65814e3d8e25085009e97102420385410b7e3d2c06c8f628edf100c3b74f5da30e20dc1c98f5d0bdd3c8e2468562979f212c421860c8edf1dbc2a8849f0ac6101c5e74e898bae09742fe4e4987e61c0a5e7c5410b7e477428048cb8ba218fc2fd476f880e232c2a888870b260654724876f09ae2f3a3b7c8870aa2164c0ca817d09ae2e0469e8bff0a8216fc0fd8ae7043604dc08186b90cd21dbc8c88ebd19851dbe3da87b70f62211c3b787dd0ca23db40db4e4989ae31a45e7c5c51ec9232e2038e49110e2f3c45383e509ae3a2446588730de9232e2e28551106a1ec44248f6f26461934124824d04a20c844658afb05961e549eb848d091e158c387812f06e20e42744c8871e46469c7444f23910e135c43988491e46172c744d3db16f52f3e26b84071c923dc47bf85510b2605f45e785410b7e07ec55a8d23026e454c439876d0f623a240db82f107293dc62a888870b26065426b8f771ee13dfe2a884d7110e164c0ca8f778b8a15042df821b02061ae43348e0b0c993dbe2a88f6e9ee3101c72485510b26065444384d70a8216fc0fd821b07ea040c35e86b90cd21bd4439887d10921f8c326865108a2170436385cb0db2383430d82ed17f13dbe41a87b1270a3d741ca4e498aa2221c2c9819509ae3dbc7244f238c9a19a47914f6f8b8a15444438593032a135c7b2c5410b7e086c08180f70d721404334848d269139267b285410b7e21cc424821b02061ae435e86690c9a190c7244f6d85de11427b2d153189d3d8e06485191ec3086c2df4f5d891a04bc2b14f5b8aa201747acc0590ac51c6e38d86f09eaf0cf435c4f5586fe10027a8d38727ad3d361268bb29e9713bc90a80231e9303dc9f74f4786d651e27a1c0f701593d062c98f3f8d9e1c0a79cc4b11e721bca79ec82110e13ce643c88450c193cae0fd93349e530934793c5c30dba455a792c36b0dca207a791c7050dfe1b3c1f985929d131ec44248e8907213c8620c919c9e3719a472386b89e33191435e4f178dda0f5278ac24d1d233a448a74f0986c6037277bd33f26453ba61b086b89dcf15042df4ee58a821ad2767c36325013b362968ecb8cd21ae2764c24d17d70dac1c74487890e2faa763c24d07293b1629280dc891312242f14ec38ab2065c2c94ebd88723ae637587029d230dac91540d5890e04ac06a84ee9d1f48bc1c8836b18fd3a3637a88730f6248bc1c8836b1905380e70186f29d131b1c3294e87828200d2740d1a10de939fe0aa93ba9cfb13bc28c8500914b024c01a814b114923c625088f09cdb0f7c1e74e63823a052a72bc41b26f9394600d89f49367006c4d949ef803627ba727c30506020ada724c5cb18c5391e19e84509c7f48f4379483f907e216a71dc48909dd388e21c8e229c7315047044e3586a21ae2716c52d0d4d389e2e586dd28f1388e3758706847708ec9564e178a4a0cd470b4e1f8dd218f270ec23f046217f270dc6690e15385e174803309dd385636e933f2799384e0f681230335384612185fe9c1b48ac37a4e0b909621d437a4e0986b21ae2701c63b10e537fe9a984509bfb14f429286b89bf74cbc11d92269bf312c43064df78b961b8c40f4df38c8217f26f8c05d0a0137be251826b0bfd37b60f280dc9bd319142fe4941803625026f1c01b11c5378632286009bb708dc19882e89ba7031c06282e9005e06626e7c5c52652194a6e5c0ed2539372607192b89b83076c8e94db983b6488a237c0e308dd36d6076940a9b6707849864db1863e4c52505c1df25d126e607691da895714b425549798082484a46bc06711ad24be0ee93c2922f039c04c48e9865a4e7a473c0e723e92206078888090ff03bc43f48778a1a21da436c06910d908be282822e918f07c44a3411381f2044a447c03f111d230e0f38164917f048ca01485181c2214223fc1f108fd22561998894917707c48a848b18cb24602455c33122b1229e042808911ee233442788ec914b11ec2b1489f91322692259c6090965063e0c785949133021c044932e91170cd406e4889849a0be2443c18f08e1213e995824d2676213a3bfc37f07a11d8621687008e9710bc9f9470b88324fca305c0f724f5181636a86388b93174c2fe45718d5615be9bf86f48ad7471403d44cf8a4a0cd432d86a089674c4c38544ad844e23a2255c4cb1bb911fe09593f088eb087c191827688e315442c9446583e24d321ebc6d908fa0e962ee8034845f11b426d422b8c3a4fe20aec23722f905369758442828f177c274865e823308bc14841178efa1e1a089c30101a7015c056407780a20202030c6dd0b864f7437840278c124ffa00dc119028e01dc08b801b004e132401c85b90b7a034c068806f00da018405c80af022605cc0e881d503ae40247d38ff51fa60aac1f9845308863f241d192e2822702bc03680d100de00947da8fab1f7a3eec27b82b1055607740f18eb91f5e3ea47cd8fb307e606640d188a480c3132401c85b90b7a01b4037806102263ed47d58fbd1f7613dc15885131d723ebc04280e1062e490441887330efa) (ReplayFast.packedGroup 6 0x4c1e17282e1047e197a953c1e1254d4c062e98660a5eb1a1435b52f38d0a1982847c33d211d4bae075807ca5d30f7ca0652e78dbe469296fc12f26890b6e2ec82daa59f106c9524e719fda507c73852c9849a4d4295cc36b243d4a961b683eaa26b132489a529da6fe1bc2712c16f02da389294bc36d103d4a4e3d8836d1f1a207a948ce3d0c1239aa940c5071b9549ee2b68004875b0dcc20d83ac93fb27f42ff5267866a4ecca025195843e465423a4db183b636c26dac16d1b69385e32d8e1692f303944bc520f8236230a8f0c067286128760458a1c9bff01948f0442583aa10926ecc0e91bb136d60e990fa996f133401e807a800b05c46da84cb0c2e218c00a8005260d28f66ff922e9313262451e91f5196e1664597840f147a262454c85bf0b6605a48fa841320f20f8c0e593fd1bad332e2ed84bc947b2a6465685410a5a333436f8ccb081e28f2665cccd199632b48a988790e3a21cc3d88c93241e45245d99267245e101c6415267826e10545975263826e48ba92ac04d010148f6353937f22a548ce374869f0e0148ae9ed868b0f7e18fc96386b6a44719a4353520f9996305c8a4841117653d362d985be931333344c485bb0e063d3420c8c9303f6112c3ef887522a632b27a6c9890b76483c3814a3da4462cba4c6c2192401262636d86e9198a33349158ccb246632b43668989182e16ec3828ca10cd23ce49bd82671bd1262666686db2456332c92a86f310e61ec491986cd131a26247a6923d165e16ec1078a3c9e9b0e547a682431bd232fa92ac4071906104420a8c17165e0db491e91a2a45733349158c930db607ec378887310fa1ec43f18ddf176610542038411165e320c60b922f247b04dc54c5233999a48ac64986e9198a07ec20c9233234d11361a2844ca457333410b8b2f0db6488e54c84030816320c60b922186da487e09b91a2a4274bec2b149c98d1e2722907c217165e08644c68989240216c490786cf0b3232dc2718590a41f085c597842d1312263410c92010b62084437f852525ee16542cc8cb6a4070cbc9cd5201886610c406e51f58b5a16fa460c5d11181479e02b805b0399476e33088ab0c79474e046809309fd473e04780930b2d46de9a592e709f146c61e9829507b13e4e376828b1f25126e2ea849aa35b0b249564fdf894a3f7a8d0c6d50d9a0f4a8cec283048146663b18726a30318b436c517d8dda18e28bbc5510aaa464a2fec5d704be17f270ece1d05d11a36341868d05d145661c19192a2ab07a40e643c187821b628a8c689221e1ae217ac2c905e944f68508f1305e243726ebd4251c3250a46eb5139a7ce193a89bc49f0a0144ce2969140a2630bb4224512f893a154c2b1511da44e0bb495648558126215288bc2c90ca5444619482e4a21f0ca41978660a21b0ca4170510185920fa248bc043122d43f611882e690ab11ec01a47d78cfa21543eb50fb821a056287bc33305d143d61ea83d121e307cc0b250e18ada514a86ac2c905f1398673090f5099243ea0c4c1890b25434e37690c50db1434601c807aa19b0f54865c1270db10df61bd837d006943161c08383006928ee0338a3a9f2b1ec47ca50b387121b6208fc11f02421b62856c38307a136e61138db8a0f341e427e50ab9a2632240aa8ab0a147324c55c81551a4d426626481769e9b0e441ca836b1e991c563528714a127300c1268c6ea11f090c15b508b82de4b8a844c4790981421e2e2864c9e130afc9c582b888774f6c3df86431e1210ec9924f09a7b61a2c3df85b10d7610ec784508588724fca841c48d00c126162d689849bf319ac6fc5081a46e14da83dcc07049a31d283cc5232429408e2e2824d06d6408a835d1c126a141a62d88704940b281437f50658a8614ec06e506388324eea443c8870bd50e962ed83a4a0c3154c826505d8b3a1c1282bc8110ef11d7e3af85ea9e6b3cd443848dd91ba4e12829c5491e4541468a6904d8932158a825c25b04ca00d277bc4d71ded412691b8532a017402c8a150478d164f6c35b92c70d6941063f287308ebf20e43af503da07a1bd27a3c6e11e8d40fe377903da2aa4efa81ac4d7264540be1b5942ea05309341b5854b0dce4a445f55023903e20cc9df501b8b86219a80bc5c50c9d404e12682f920174efc804c7a31079401e12689a0a0070d148a490019ff611223adc7b10eb53ffe292848709dd3ff641780189f9b1b7c7e64ffb8e3a1f827fcc6e90e013fde26b91ac9feb135c24684f89fe70d143544fe784421c3c3ca82ca9fc317449ae4fdf8c8a09a43004fdd868a1c6a7ebd3830de13f4e01180a7094639f27e8c26f06d61b841d64fcf8c1250227e6c5cb0cd63ce2456c01b11593f262eb825d0bfd3f1e0a085629f8b172c335864e9f771b8436f8c0e9f670e141c380349f571bcc7d4c6e10dbe322a73ece7d09fd3e9e1a284489f470ca41714fa1891600d27cdc42d0e053e66376828b0ba2190431a4f8d8a921b247c64f9586d20e3a7c9c6390c6a3e4629484bc9f1b46642b14f8b88321c127c4c6690d513e060308c009e970d1412692aa9d873a041ca4e49a2ae21cc363944a910f1b0c46e43f580a602b20cacf4b080606521ebc1371c05065620385510b26065476188870ede024c2a085bf13de0fd410d80f70206140435e86b9091a127c25083d71d7a392436d8f8118d6))))) (q (q (q (ReplayFast.packedGroup 6 0x53b603580ff01b953ae26594bb8b723abaa55c3e503460662a37c1d5063220c2a2fc5070a0a142c7558ead1d6a49b49a5526b862e0c74751926b1d414d86240915c8feb11f49b044b7a96a3aca0b1c21f062e141c03480f3019214ac2928eb11d5a022c0b18e9b03ae20c4403946f098e01dc75441638116141c03494df096e1fd48fb91bd23f609dc0f081dd07463a5c0b18e98896f12dc759467fa9be01a475180f3007601f439291d50cfe3a7c18b821f299e09dc75a83a30a5614947588ead275207840ee94bb1d2d19fea6f8ea301e600ec03e87250fda140c33f860329823ad429585251d623ab404593130ada3a5ca2f88bf078e3a6475381db295553a61768ea08cff497c75685250cfe3ad2a73c0fd076636bca6f803b29c54a160b58e96a2bf144c9428eb0896f11cc2869313096e457c75a860905423a7a8afd4e729d23a5c0f3915ea9d315b48dfc5bb1d61457e07e8165117e05a49ef801f1d320e8c197833b066a0ce48af8ea31d4e3a8474f8eaf01e6089c8df54e781b214ac758856d1d2e0594a72c01f22cd538e076807ca9c30c6475354df8996131c6d792991d515376176834aa9b70ef4752467f899619faa6cc3b91d49535e03387472376201400b84e09443022451054d59d42534e9ab8e98a993533ca6454d1802e009aa67c0f3064a132c25952858a1a141c7568eaf01264a12a66c4f11d51532e18b91bb28ae089c74e88951d4153266d794c785523a92a62d16f1d5549b630e8eb28ffb45bc756467f8a0e1ff418d86a50a0e19fa3fec7fd100e49b2a60cea3063603cc26584b31d3e5304a61c2951d49530675184cb0a0e03cc74e803b00fa1cbc408926ca97f0a7c75254bd839e05a2a5dd3591d3152e637e8eb4a96f009c75554b5856a3a92a59c60908d6145425d53c58c364f12972c0dd13924b9428e86b8a963469c79e8fc2a43b04641604fc38b861842760c0e924393aee75d82f105da3b0275dcebb05de3f0aa57d46b1cd152b62418562a9570c6492e54a98b624b92a0bc1d90eee08229b2c68326c9005600a84b4a0b33ef4a0b9058941705bc50554a782520662a52c10124a93a0e26584c71d05528e2e2902f8dc240baa50c28b057d527e16483450fb546368a7918d228d527624f91d2a7ef090c6f948ef942a1664477527d806e49f4a0e53c7812602449fb524b85921f6a838c9010b324f1a7bad07102e23f92715c16f1ee938a63738155249536f62a58f24915314344544db79c5238ac6db82ed1b7938ae17782f11c55526e06680cb112e110a302c6d10c095266060801d0101525e049808d09f55256048808f08723d52a49c1a7041121b6376886c9c97100ca3b486d851618e436a83d08fdf21b43f7892e9c5336ec71482f31c9518ce37485d90c655246019803107111a3614583590c860aec9fe83110d7a1adc080868d00420202a47c49f13f93dc63748f70a91b1b7c7a8548b8062155c9cfc597273e1642a44c4e30b561642a43c09101264ad2a42c5d704be289aa41c263144d04d61b881350721402617d90090bdd48ee91d8850a903135c843547f81fa4e2aa3ec26f056d51ee272865ea8f345b427c5477881a225aa25c83528961b1c2f6415b821a056a114c21f04520e3aa3ac6c7071d51ce93e9312a38347042f454718e66223aa37c5070a6551a60ef90faa8cb03b465b546195120934573545f82d600bc14854598d221adaa29c6ed07b151461b6944d85920fbaa23c5d90cc151168608fef074e442a7ebc5cb0cd63f5aa20c8210f5d50fe2ec943d8d261982a1dc3cf215b42b4922500b8592402aa1cc87310e23d4440f87b1286f12347c65433891a4a4aa18c3d107aa07cc8668164a85f165c2328590a85711244bdc66912f548ae12688868c671a4c31952038c8217448d7463f8d1618fc91586b499b314ac9014bd197a234fc1648cd8a8530dbc1c8542780c603ac18a80bea3df111c18c91eea4a3494492654258a1649b2090c11d0242164aa10c54109f1507e341930aa05b0224043902c89671454259541d81c201f2a0dc1d501e21d1aa0ac6a10a561c0aa08c33505d1503628d84c28b9319142e447dba28e106c3ed540b87be0a2c15c5409a4021c0aa01c6c90aed4a7694e86aa84e30104179827112f14ffe3bb87aaa7e300bc0a54159822a05629f7c11f02954f9e9d982e0a7bb07bc1fe92f69f2f3e5c2658f8e8ef31de49e6c8110a654f0e01b8dc2a76b0bbc18a8348a7574ecc8bf5251a4a20d228e5c31923954e9e01b807aa74b1b8436f8c9887d70dcc1f553a3974248bc5e2539f83e206629cdc1f502d13b5e04480871dad1dce3b187728f270884176879291af0c7446b539582da3a929c7d207060209029c3c16902ce03149c2c01f01014e0e0088017237537ce2e88df28d03145c340537f80ca019c1d849658d4e08bc84348d791ae25929bdc31126e74ff415b536f8b5a164a724c11b02cd221e72486bf110d392672486f0a6cf03aca15807c80bb017413653658bb218d29b1c7b9244d4d761259226a6b7017442a53538b0a40829a4c609223147a60f2808f020a47a299fc46304354cee0f28198a66b06ec0f28199004a4c62936c0f324d94976031925ca653188c25f531b8072043c0d280e9262b060c8cc807aa50b040403581f725094c4e286847309694c3608781d10305) (ReplayFast.packedGroup 6 0x3a7c0338803017e00a4012856b0a06037443b8eb10f561e2c0178eaf07664a1c74d8ea3088e0d3435188531d561434756926b0c06280c750865b280949ae35091818cae3a1637b86d890ef144c75588538c4a4fe2401c025005215ac06f936b01ba147c757468182463a640ed86311d3e0d6c0128029005e15ac75a8e8501be4dac06e8eaf0a36147428c8eab1d623ab430485852302214c401868110ee499e32494051d4146069b58eaf0a3a3ac428c8ead0b0a02cc41585a49d0b3ad493381231d32021c1ad81db0c623a7c033926b0e8a20b40188e851d62460430484c11d5546061ad86810c924602742d26b00624b84755939b0c623a7c30481231d32021c1ad81db1d0949ae28a851129e5499e3749266a303048c74c81db0c623a7c1ad802f2301499e3018eb502463a640ed86311d3e049c092835b005e1b642ec9181a80a3a84510803122e3142c28a8eaf22ba3aaa318d4db078d18a631486310db10f3627083e5298d0f1e2b5816886b70c4c1e383cd1d6a00bc1ad91710d260a428b8c35b2a1a3a8c18c94d8879b54441ad43c786b60f1ca888eb4878f0d6c189810b005e460428f85290a5614947578eab1d623ab49358291074653841e38e970ada4a9c8b89312878f00bc1ad831324d60a4409383cd078e3a9c93392fca9c3132ca8e526b8d3a46061ad8313004a00a4017856b01ba46041748ea1062a3a8ca7783630d4146060148313004a15ac06e835b0062007c0178fb324d6189c14886a106c610e4a708ea28c4f189c8c0526b806200a4012801f1f660f941ad8313021600bc093855902563a5c2778e991d5a49ac301862f1d5649ec3f794f4a4f7101c0ae8400a4d70a4421c94051ea90d6e74f8323063a3a9c75083f11d3e0c5c751856b00520c4ca9194ed1b5e0c8c753802511d23a6c06e926b1d5e0c7475083251d6a02f40588031005e0ba48bf835b08860e0c37e95150d263ac409393f91d2e49ec75555239d3e0c9475a85251d5a14ac758831d1d420c8c75380bd01720c4c085802f0d320ba41f283fd1d321614497876b105e1692935c3251d6a15ac28f926aaa2b1be432c86d8aa1f1bfc366865eaa031cbc4088882a47f075c91f5417807a372a6c3c3250ada18246c353758a1614542888eaf1d563ab404988688fa33a6c0e983a301be0304751856b00e605c40848ea507723a9ca80844708521f4439482952a1d4bf618f8ea0a4a7142c19391fa87830e0c09383c0a3af1bf47534a3ba37a12b22b5d2530ad628ec75791d71d56036426695088ad728ec757856b0a0a3ab48eb94c48ad715ac929cdaf23ae3aac06c80c5097a1cf601180808ad74dd474d8a3b1d5e4daca5f8e9f0e7a021c001800d1d3207b40f78e971d4e05c42b592fc8e7b4dd474d8a3b1d5e4dac92994bf1d3e073c39e83231d4e07cc0f795231d2e3a6403f872b0352505a9baca3b1d5e4dac92994bf1d3e073c25b81e503d236bc74c8ea7010e0c8c39e536b81da5472929c60323ae3aac51d80d9098a4d2c9ba51d794763abc9b58e9703ce3a6c078850703da3a6404381cf297e3a7c03381f31d4e0c8c418880723ae494c6d751d7a97e3a7c0338a3b1d5e4dac74b81e71d3603c428381ed1d32021c0e781f31d4e0c8c8fd878923ae0e8c9c354b5898e4b0a9b5ca3b1d5e141ca5f8e9f00ce073ca5a8e9b01e254542b68eb103ee07c47538e9926d60c8c1d3808723f637fc3c481711b5e475ea5f8e9f018a4e2c8eb55199d660ad49ca551594763abca5a8e9b0a0e03c4002951ca96b28ec7578507297e3a7c25b81e503d607a46d78e991d623a9c076856d10dd28ee51d8eb2a5c7144c9718eaaa3af11d474e4a3b947652d46d74a3ba97e3a7c03381cf1d66475c75381e903de07dca918e9b1d323ac4074808714763aac9718ea505624b6c7518ea9062e00f48ec52e38a2e143c75a92e31d5928ee8eb8ea703de3a6404381e91d3603a40fb8eb103e63a5c9b595231d6652fc74f81cf0a2615b412b8a3b0c2e3a8c395924d2a594b8e240822aa3af475c74b81e71d3603a40f68e99010e07d475894bf1d3e0c8c7598067039e036475295151d56144c05f877705623a8c2239518a3af475c0b89524a3af52fc74f83a706463acca9591d71d3603a479692e32a5154b61538e9caa571d5c8de94bf1d3e0e9c75981cf28da11d407595299d3a0a9c751552781d254962de8e9aaa4707a40f98e9b02e23a5aa90d3b305d1547e075951d896e36baa8dd3171d55475e0f381e51d2e475c74c54d9a9b23a9aa8cc1a90415545e14f8e9eaa2b4c5ca5684bc8ffb145428887fd1d5512e62b684b8aa2753ec6d754bfa97e3acaa88c31b29f9543e9268e9caa1b0a64752550baa064922a84d3171d51541e076925caa0b07cc0b5550380765332a80c319064e3a8c75a81070a3e49c2a7fc50508da1372a7eceb305363a8aa7dc29d1d49508e1588ea484ff0f9c0c3401383be01941d3942323f6486c3c4801304fd508e006800f284553e635280f306260cdc1998e9f1d42532474e8a0322e653726c3c27f0eaa361aa7bc56d29eb1bf475850cb824a432aa79cead26963aaa937c17125090b2e18a82ed24a249bc16554f18ada4a12a77c61f1d6548fe284923e86971a941a552d7a5ae3a92a66cea5052a3a72a63c64905d152cea638e9ca75b4eb4a5994cd1d59)) (q (ReplayFast.packedGroup 6 0x1c25d815523b1253613f8e97297e3a7c75286231d5614540ec835b010e01943a291bd0c120a8ca008e9c925f188c755851504fe3a5c0ec835b010e52fc74f860923c521a63118eab0a2a52fc74f860904fe3a5c0ec808706b60e8c8f187ab8c463aac13f8e9702160094014856b01be4dac06e8eaf0a3a14647588db31d591ea628994f48eab188c755827f1d2e021c0ec810b06b6486c2b68eb100ca0f9c21286818b763a6a311c7550d023a7c3118eb28d0309fc74b80310d0207849588eb08d0300a413f8e970d020e9c753835b0eaa180c3d58877074615ac75287a91d4611644348eaf26d6288475093571d32021c8dd821f112a3a723d4c7a90a524afa3d4c35b2a3e1eac3aa860314423a8413f8e970d020e9c75383a3125e532c3d48087088a534a497ceb500621a948ae8eae8f53547ca65834d001e25343d44877865a0ccc7518ea12a3e2882429c3a723ad1eae018850309791e3613f8e97004a00a42b592c7020e3a9c93883a71d3d1d5601884c08d0300c426092bf0a4e3ac413f8e970a06078428d8eaf26d60d6c2908ead011601943a291bd0c063acc311827d1d3d18c69948eb2895b12b403e44b3a5d612b60038276879b1d5425643c78eca1e241138289874e09da13fc03105123ad4318887704fe0a2475a83391d3e0f3419a8ea124ea0e8c1e343cd84fe0a2475a83391d3e019c0918e9906763a9c19a8ea107ce089c1978ea32a3e0f3406d808706b6042c01887870f1248143b191fb05a2061c2868649096518c613f82891d6a0ce474f83351d42089c1978ea32a3e0cec75380db02463a64093812506b6180c3128eab1b721e3413c428984fe0a24751832906563a8474f86310f0e1a043018a028d0318c43c3827f05123a8c1958e9f06523a8411394b704fe036c01884c48c63048c74c827f05123a8c1968ea706523a841f3832b1d3e089c1e680db06b6042c01892050ec60b440c386490c9612ce2bd84ef1d590a263188eab09663a7c13f80db00620a24262463189663a7c25b8daf00c6048c74c827f066e3a9c1988ea107ce547c063810b0ad614546e081a30c621114223821b1d3518c6a8f879329991386a8f860928ae52ca259c03122e2547c1e681231d32021c1ad827f01b600c42b584bd1d5618248f183a302d10f3613f80db018e048c74c8127024a0d6c0188025005202bc0ee81db1d623a9c8b584b7066e3ad46d78e9f079a3aaca7584b2879b3acc11a84c484ff00c41e6827f097a3aaa13fc4e11d6a00a4012856b079a037406f827f1d4e18c474f81231d320d6c30485150f563a6c0e886808f57037c25b83b30f4b537c2598dae8d03021c8f183a32545138601480250ad60f3406e80df04fe3a9c3188e9f00ce048c74c8087024e04941ad810b006200bc37c86fd0db23ac40ee84df1d5a143c9d48585017e1d143a387a50ece46f4402892f07ca13841748ea1144249d430183a30d42110c3518445230a0d3475144e18c92176497e44df8cae21aa1e6c6311d3e13841e68ea10a06019c0918e99010e0d6c3408eab0a4e14842948eb11d5a3ad40ee85850c961d1c40284de8d031eac75786311d3e13841e68ea10a06019c0918e99010e0d6c3408eb50a5614947588ead03ba16148f24681844e140c0918e9906b6007c01386090f1e28843fb81dd0d023ac423985231d591eae27083cd1d42140c064827f1d4e18c474f81231d320d6c014851b244a14747558eb51d6218240ee8a2089c34dac75784b72a4e36ba1e6c27f1d4e0f3475283bb29790f3628186311d3e019c0918e99010e0d6c00f80bf0e8a47ec3a38767237a47dc40283cd1d6a138429085191d563abc30494d10d03032442b868089c3048c74c808706b6140c3188e9f00ce02fc3b38747100a0f3475a91fb23ee0324085801f005e3ab427082e907ca24bc75885270a3a3aac757860924be1a060408dae89c33ab4281808706b6019c3a388050c92137c2c28eb10a4e3aac23984dc89bf140c26f43cd8a06042c01785290a5614947558eb11d5a16144978473079909fe3188e9f00ce048c74c808706b6042c01781db0d02200c3d5876704fe140c294852b0a4a1d1c7558eb11d5a20142c2892f08e60f9c93384e084ff1eac3b386811006048c74c81db0c623a7c0438127024a0d6c017827f0c0618947558db91d42501442986490cb63ac475685130b0a535a6dcc1db06b6042c018822707ce288450181870a1a1e1c2bd8ead240a13bc32482d090a7501432c8e8484ff00a4012856b01ba1eac3b386811006048c74c81db0c623a7c0938125021600c4017885325c236e4756926b280a45b4750857b04fd36e6018868125c2200c0918e9903b618c474f8125024e00a4012856b01ba214c3d58767021600bc6dc94051d420f9c2c181869b73019c32486f70db219646dc52e18d02200c0918e99010e0d6c0ed86311d3e019c0188125024e00a4012856b01ba214c3a388050f561d9c085802f1d624b847568585125e0f9c75094050c924bf6270847310ed4b8674c886b24d7019c324865b1b7336e4750485390a63ac42898877a7f23aaa429d3f91d56141c75788530a1a3ab2429c54524d51eae340880302463a640ed86311d3e019c0438127024a0d6c05f87ab0a0e14147558ead0c4a4d2a3d5c031024a049c34081231d32076c043835b0c62) (q (ReplayFast.packedGroup 6 0x57c75a83cd1d6212dc6d7827f1d2e0d6c032802700261d5427087470e81057e00983cd1d62009400b8e9902be3a8c9468eaf0c463aac1988e9f0c121d54013827f1d2e0d6c1e381d31d3612dc3d2415f8c463aac1988e9f0c120f3475880130eaa009c13f8e9706b6009401483c703a63a6c25b930f1b5e533c7574013804e0cc474f86231d5609fc74b835b02be09f475a860900263a9c19683331d463a84a7c8a031d5e1e3c3fb93ac82bf036c01383311d3e0f3475886231d5609fc74b810b015e4daca8f8eaf1d461e34197832902be3ad475087570c1228ea13ec02706623a7c13f8e9706b6042c19d83351d4e3a840ef83a724fd009e1e68eb1004e09fc74b83cd1d621fbc1988e9f0c463aac13e8ea708520cb4199833b1d463a8475a8089044e3f3a214c68109c210a475a468184fe3a5c3408155074609f475386231d5601941ad91fb0e521eac1988e9f002e3a6413f8e9700ca0d6c0178a2123763a8410f83fd26aa4d5c74e82fd05d611148da8ea28f5712c403f951c8d0309f475383cd1d621a04a5c427d8c463aac13f8e9706623a7c032835b074e09f43408eb509c247ec39487890f5612c47598475095a1ea474e47ab86b60cc48f18e9e8f530ab46d7468186623a7c3118eab06b618248f184298c463aac1988e9f0c1219a41e68eb1002e3a64018808901160d747508ead0a461634277865d1c3d09f61988e9f079a3ac400b8e990c463aac01880db04fa02240458ea11d5a0cd42c684ef1d6a19743048e1f06b909f61988e9f04fe3a5c032835b23f61e2413e8eb5066a49d4750427d8c463aac1ad860904f90cc634083311d4202241ad832b1d46547c13f8e9700ca0cdc75381df10621dc43a287d523f61d4c08587a91d36111c21487f110c64e5414e8dae8853077c106815508511ea61e691be8e8f077c8eb4681879a3ac413f8e970e8e53ec6d781710d011d1ea8986231d5609fc74b87a9079a3ac43aa835b021600bc3d587470fdf074c34047ab8c463aac2658003256601ea3a3c0651bfe1d1c92483a30fee0024148860310ad1ea61e694bb1d611d5601280290ad6037c9b580dd0a3a3aba1e6c3cd097752fc74f43cd879a3a6c25d8ea30c463aac3d48eb50c1209fc74b835b1d4a1eac07487548f5707842b683c6879b12ec75186231d561ea475a8609079a09fc74b856b10061fbc3d583a3074e4b5c75343cd8c463aac13f8e9702160ca41968ea11d4e0e9c1e692a690071ea475a84bb1d46005c74c86231d5609fc74b810b07ca062c401832d1d4e0e9c80c9243254d200e25d8ea30206188c75587a91d6a182413f8e970ad61fbc3d583a71d4e3a9422c821a8fdf188c75587a91d6a182413f8e9703c215b41ad83c68f5312ec751827f1d2e07843118eab0ada005c74c835b021615ac197880309c2486c3d483a3074e3a6c753845d0206110c0c5821a89c3005c74c8031005e02240458ea109c23ab23d4c4bb1d460cbc401827f1d2e07843118eab0ada0d6c08587f102e24e543aac2af1b5d12ee25d951c8b53196ca0844bbaa3e09fc74b81e10c463aac2b680171d320d6c018802f078e182475a84bb0112022c7508ead066a1386292865b05d2065c27744bb84fe3a5c1ad81e11d4a188c755856d021615ac3f8921b02e20e8c1d38e9b1d4e116c1f1833b080a110a1e3d31d270612ea00bc3c7002e3ad4a5f8e9f04fe3a5c0ec80870c463aac1ad810b004a00a42b5832f1006138406e94ed0206041c6d78e9b1d5e05c428390e11bfe214c75844e1802e3ad413f8e9703b2021c3118eab00ca0d6c28185250a56147c3a38ead1d623abc3fb84e0878f005c75a827f1d2e076404386231d5601941ad8ea32a3e1d543a387f7078e1494295851f1d5a3ac475784e188e615b4a7084b4878f3a8ca8f827f1d2e07641ad808700ca1d543a3882f24824814a5f8e9f09c23a941d38ea707460f1c00b8eb50dfa3ac43d48ea1297e3a7c11386231d5609fc74b856d03b20d6c018856b0b5215ec2c28ead09de192416883e508a6110a3d4c6231d5609fc74b80171d6a3a8c27094bf1d3e0e9c75386fd1d6215b4a8f81d906b6021c03287550e8e20bc01885a90af61614756865b09dd1d5613f8e97297e3a7c27083a71d4e005c75a86230f523aaa270cea3078e52fc74f86231d5609fc74b8025005215ac2708ea70eaa140c283915f01ba0ecc6d788591d351d5675184e11d4e547c00b8eb504fe3a5c0ec80870c463aac1ad810b29ee486a270c3c72a3e52fc74f827f1d2e076404386231d5601941ad84e10e8a21bc3ea856d1d6216ec21484471d3513863118eab04fe3a5c01280290ad6140c28380dd1d5e04041d98daf1e5a3a6a1e3d51f002e3ad4a5f8e9f04fe3a5c0ec86231d560d6c085803101b60cec19a8ea71d420e9c1f383c70eaa061c286857b1d5a1a6c2774017a97e3a7c13f8e9703b2188c755835b0c12145400b84e11d46547c49783a710ee3a9a270c0170c463aaca5f8e9f04fe3a5c194832d1d423a9c11383a71b0e24bc7588027a6d652ea00bc6231d5652fc74f860904fe3a5c0858025005215ac434801701be4daca8f87ab01ba3abc75183a70a3a14647538ea51d623ab422c929f0fdd005e3118eab0a2a52fc74f860904fe3a5c0ec808700ca0d6c3a28747237a1fdc497894d1d4613840138daf002e) (ReplayFast.packedGroup 6 0x4e84109935682c70884165415f800e04ac74f81510166037c25b950b1b5d05460098089010e3a8474c8237274210549aa412b800e009c74b80b301be031c25b8daf002615ac1448e9d043e0a54392872b0f2247543bb827707463a940a8815f1d460b2c7508163088a116c74d81d31d8222140d180870255058e25b8daf0ad60a2474e821f0166037c0638007052a1c948ea8277074605443c8815f1d460b2c7508279004e3a5c0b1935723c2076474c4151804e3a5c1448e9d043e0a5439291d504ee3a9400380b301be12dc6d7806302e2054474d883108b609f214ac2891d3a12dc6d7803b004e3a5c05980df019201e40b88e9b0766188c270951b1d510a2675282ab1d6509f60448087001e3a8474c85f904ed081e05980271d2e074c74d83b303c23ac406f84b71b5e32dc03f8ea929be4be47554163804e3a5c05980df096e36bc0448087016a3a8474c85f9238d057e00380271d2e02cc06f84b71b5e040c74d81d3238e3a941d18459004a022404394d4804b009c74b80b302063a6c0e981071d5e037c06484b71b5e018c41891d90e4a00f403f8ea90996546a003c0271d2e02cc06f84b71b5e3a9c0ef80071d46040c74d8171004a53f4003c0b301be12dc6d78063004e3a5c75381df040e47ec3c4875310621dc43928007019209f4754815f1d3e0e9ca3691e30966058c301807509c212fc755415f896e36bca818007004e3a5c75381df096e36bc03180b301be081c418872504fa3aa4009856b23b249bc74d8ea5052a057c74e427d896e36bc01e827c840f001c75380271d2e02cc06180130112022c001800f1d423ab41038e9d04624d6c754827d0e4a475414494c31d3d09f605980df096e36bc009856b0c4601e41d984ac840f022c75680271d2e3a9c05982071d3652fc74f83a708ea475439294e72989081e25b8daf010e3a6400180271d2e077c05980df002615ac0b88447040e49340d1872503321f341f28426800f001c25d415f816603240af415782ae47149264163804e3a5c0ef80b301be12dc6d78063002615ac75783b3020e3a6c75191f3088e109474c94ab1d81057ea7386311d55001e0138e971d4e077c05980df096e36bca3683a3004e3a5c75381df0166037c06484b71b5e05c474d83b302063a8c0af8ea9262e3aac26580070006003c8e192ea82bf00f431184cd24ba1c9400791d504ed02ce0b18eab04fa02cc29383291d6102ce0b18eab016652fc74f827d004e3a5c0ef8ea70ad6076474c808f00e20784758916b1d6a3acc0af8eaf0d4a4db475083172a3e0f1c39687ad29ba3a941558e9c878f057c75781631d5612dc6d786232a110d6e405853284fb057c757827d02c63aac03880b3297e3a7c18b84b71b5e547c009856b0cfa3a841e38ea9007a1334311925d0e4a022c00791d51d5a09dc29083a326da0d6c75343c782c63aac23c81631d5612f413e81631d5602cca5f8e9f2a3e1484756808b0982180c1e394cb1d4d19f60af8eaf04fa058c75580b3297e3a7c18b84b71b5e547c031808914424ec48fd8603105a1ca43118ea908f24d2c9fc8ead1d6a192c352867c8c4700f426694e28a07074c74d43c784fa02cca5f8e9f062e547c009856b078e478a13ec7fd1d6a058c755926d272d05461d180130ad6054494241638a06129c05994bf1d3e0c5c25b8daf2a3e15aca6781630996141c75a827d1d42024419a80dd00da3a5c311888d000f018c41891fb24ba1d043928789000e01fc0aa82768c47077c33f8ea684fb52fc74f84b71b5e02cca678eb5094e058c3118ea7067609f433f8e9725b2023c74c81dd29e919fe0f094f484fb52fc74f82270112141c25b8daf099602cc18b951f00c6004c2b5883123f61d04392878900fe09dc0aa827c8c4752fc74f82270112141c25b8daf01660c5ca8f8063002615ac31191fb0f120f1c13b4623802615ac0ef827c8a07057c75740b381663a8a270c4cb29c512b69378e9a885345cc43f43cd863647ea1e3c3a306b70e9c94243318a0e131c94441639d563a7c1988e9d02c63ad4a67951c86630c5c034936b0a06004c2b594c91d6a14942958ead1d62022c23994e106521d1441891fb237a1c948fb8eb3096a53c41d184ad0f510ca60f080271d2d058e18b833d0a4a3ab42958eb129c2022c9b5850301b615ac0b18daf007619fc92e81d71d3509fe2e985fe84fb059474b415f9d4a3acca8b8eb301663a8c75282b5055636bc74e803b062e16f474d80130b723ac497181d7004e3a5c796888513223a9c044808703463a84095d3a11d3102f623c822a8167508c7594027802615ac0b240179d3636bc0b8801723ae02cc05d806f004b51b474f4017804a15ac00b832f250d0096009802b003a00b40498ead1d661434755861d27f5005e74d8daf1d46005c281856b01ba009474f86fd0fa23a9c2238daf02e202cc05e94c31d663a7430f9251228a53a2012cf2d23ad005e19c833b1d3e3cb475340138062188c75580171d3204a409580130a061454289850d1d6a3ac4756858d230213ba009c0171d3209fc74b835b02160094014856b079a3ac4013801302be3ad4270852b01ba09f475783b3251a040474d8ea31b5e05c43c0427d80260f34758815f1d6a13843aa80270c463aac13f8e9706b6042c13e8e9b03a600143f895191b5d09f63118eab29be)))) (q (q (ReplayFast.packedGroup 6 0x39b44ad8c71068a0eac2d68c5d18a6152c36f859d12b2257463586f11c4621e4438887d064e19c438e918b0fc645246ef941b01e220448cd85329cdb314c36f895b18e21ba438086691c474e043784c65a2de13e2623c4c71d2d30a61458e6c982f054c0a791d0875731cc1d58c52950b106440d43ab875614b42df8a850dbe07ec4ad8c71188e1bbc439887110f621f441a918b0e3e1f8c61493d5182e05540ba8179025e132c26685770a921b142b185e9093e3192614cc391bbe2e7c20a8407163630a43a0881b182e106475c43ab8756305c37586ff0cd2314c4ad923d18e10eae1d5866912b631c48a788790e3a1a9a1d5c70527b231ac8d388710f76462c5428c5308321b841d1815525460eac8c786c906e615dc6148609085a0f8c7f8495f8a3e05424adce2327b63a847118ee70a82256c4af8a851d46085410789c9140a1c1435c86eb065a3a52751cc731d422c6c7118c6b1872469c43e87e31dce07ec22584190e061bac7518c170e8230a2751cee70a82101c0ca942109fa015c7a44ea192be256c71185411dce4f9410889c908c61ae274fc339057d3a762a984ad2099388e2a08e229d3710fc9f94e2392b6257c71186b51d361af2711cc5318e6388c438918b188e16742d68c5d0a96466c3218c6a9d3716b42d989c91d3303e483c4e978b861832742c0a520f1388e8a98c529bff16cc2d891850dfa272410c84669b731b74030848d234e21cc949887092df0934a1643938bd625bc1c94db39eea399a6d7d07f1fe205c473a4d878b6e16542c881ef0d9e1c1a333c0dd0b6a1a642ca859125ee1b3c3698f9b1c461c1c9ab86669aeb1bac87a4d718bb217741744cb78622101ca08480390063aec75f475b82aa1d6a653c2df04810e4e1b6839297c7413c7e581711c792b3619b829091af089c46b4a3d8e3a3e2251dc4190e0d288620c867c94070dcc43349fb8a0e14d24fcc24d106a1ec4a3a85ea93230bc43698a38929b01940318178925f405c45c884a9153135c3e5462d839a10248bb4627a416199211cc28b0c5a189c11c8388910b05142b08fa0800b141c002487f83a6082243bc173263521be25685e3230600840a546cb8b861b8c36548698aa213aca17856290c713aca17485782064cfa14ac5d305e209fc9e9823100aa0c1414a469d8dd216c434e86fe90a71b74908456b8a4615aa417c199033e07c42c84803812a3aec7e082f31fa9121624284bc8ffb0cdc96547ef818e4b423e8c6850e951f3637487028f574a3c38147a98a1e4dda3d2c08b11511e3e1648fc48f1b193c9e083e88f0304740cd475b826e05d43ad91908ed7121426041898b5e06223b3c03305c20b9c19a81468eaf13ac96947558bc20bc223fc3fd08fd1d1e34287008e83106c100937c8e5b154c7c946db86a6516235fc68925811a0625085628cff080409b8a3c8cfb0b0c1f446318402206a259c6df096618c462686e1194e1b6c38086dd1ae61bfc2d98439051610441ee837707aa06845f18ceb02ca00bc866811b22fe17642098d7516ca0b2481381ad1ecd18c625986df0dba35cc3708ca71f3235c436d8701085e348420c8acd2456206c5f18201082a2d92314c6f502ea1c7c43d45f9a21643741f3903a8977150435e44b78c4e0f52259c4b309761a2c25b86c08adf0c442038e1709f915ae23d84ee897f0aec121875e896f1b7c6ba84b70d3a1a7c36f86e1194e27e44fd8d21085e4f542d980dd097e0864233810701f24fb2281c2c921b912fe36f86e107be329a25bc6690dbe12dc67586f510f21c743548345080e2f8a226c345089a3fec35444b78cd212dc296856f0d4d12de34e869f0cd21b7c25b85b313f227ec06e86df0d7e1bd443988490c9a193c26b82c927c62f8a25bc6db0e0616fc20c84b689771b7c36e8d72896f07ec40d44b38dbe1b743498d72895b00c4011814a88b7024c03783391d8911660498523273102ee05d8f0b1de20bb478244279fd63de40b78e6e884b0dfc8ac43cda52a0e3a1e3c66b0d4d0ece3349300865300d42f082df05e313ac33242cb84020d14833906f0c96416a14ac0ad018e03ec8bc82e28513414401a427d89f213fc11bc0fb0159084e05384a109fd081e1e788bf1ea9058e1318df282bf14240f1883082a30cec9ce412b81de0f32004c50901ce16140c1876b0ece201439b84db0012026205dc0bb21ae0bc484f40bb85e60bbc84e40b383de4552013c32f0d620d9a012c0f125b9005e02b885480271394985400789763a9400383171d460ac475940078166001c009945f0765004e00384b7004a02cc08480131d5a005ca624013804e3a5c25b85110a1e004a012c0070176009c74b80b301be031c25b8daf0ad6041c08193751d5e3a6c75a8509004a05c47588e9f0dfa51b47534025802e3aac284850b1d623ad431792b6802f009c74b80b3096e141c28a85131d5e0ecc009ceb5002e3ac2003c12b1d3e001c0138e970166031c25b8daf0ad6004c0b88ea51d360ee422d8443080a0f8a009c0271d2e057c281815f004e3a5c0f08eb1000e04ac74f8151004a004c1e181631d5602cc1d984b71b5e5304a5c41638166009c74b81e11d62076474c92b7262218a2009c0b302be081c3928791004e3a5c0ec8e99000e04ac74f8151004a3a8c06f80c7096e36bc009856b04263a840b194cc8427) (q (ReplayFast.packedGroup 6 0x423c72891e3025e006c4ed86df25ce468c4ca836b07b625ca847ce51003626cc06880c303f6086c8f289730826423c4a051e580da01bc1e7841900364d0c4ed51e380da01ac6eb88aca3c3101472b8994a11f1b8437988730f6201bc035836b071e423c71f4fb79bc616644f04deb9bd613247db51d98a5a4a728ebc17d26dd471e038806f0bb21a4c70f51c5a8b644d63698a169d271b641ff93e6895712ac749913522753de632f8665066a4f9a741c3331ef112ae2558e831d15470e1028e3f01d605ea8dfc59d0af119b6336852f0d4d43b621c87469bdb023c6f64f07a1da3c440798f06a1db039407390eca36b3c4c0d7907c9dbb02140458edca06741b478581a7206546662828533246e026a6d8d14d0ac51f3e235876380d214548fc418583b636c41f387cf0ec606128cbc6d9230315642ab8034a2e71bc443988491c460bb432747938dba19ac8d38fd71e4e388c43c87930e3a03cc3534fd78dba3f5a7dfc13711350c761df86d8859b362c2588daa844f089c18e82cc9f733aec8cc80789f5f344c68f92e7185d3c7e7dc8fbf1bd63ebc78f86a500724d9a715ce2b1ccd246e04683111235457e0439258a2ab07bc1fd94a69f134f2c3774f2b832a1f2a756cbd914d22ea45ca875b15f537763808cd90e0501e601c80e902e601e2510c089062a47ea4cec089010a3bfa480c54111fb1af427e80f910b523ee36886d50c69216e27e80d309f1208629691f48f2b0b642f0919c8b6f1bac0c1c5ad0e0502e620a8f891702104458f8407168a0db447d88ff081a2d545b782eb10420d642a086bd0d722d8c3218669170e1b8c2e184b11d2e210441a87b10f86219c1c785490a9615342a78f8d049209445bc870f091a16dc3b2879527ae4a94956818301720b32411c4eb2615208620a8b8d1f122e044118b870b86104458f899d04a2101c5a2836d11fe2dbc42d88fd22aa2d8c41984b1104123f67c4841516de140427c934b170e2d8c32393fd09623774745485b970e0db447f852d16c612c441088330f5e216c8aa922f0d4e04bc33485630b721b3c37f48218dc6208440f86110a9615342a793af0b35208e756915f106620f441c8835242e1f8c42e88230a5a1a9c33491729047103420a8b5510461f3479585be90471a742088415163e101c5a2836d11fa24045b785b30b5a2de42a588230dce2ccc51093ed014a03748bbc43f24653ab637484151f122e0447e8901080e10342e085c517161a4c9ec87010cc216cc183833320ca110c280828b1d5a18f28afc69d082a3e245c08411163e23f44808407168a2dbc8af852d0a8617a424691730cd21a7c35380dd10ba216c2d992930f9a1b9c2208b32a2e716e49ec5171890a18f28afc69d082a3e245c084110bd2123428084f9060e02a48af86d30aa2154ca1e84eea2bf1ba434e85630296047408f936f0bb238ea4cec4151f122e042088b1f080e2d141b69227285a1ed43d78b871072485c4ce85ea9f13127c2038415168a104458f8b6f02c6098c7c48b87144e523c13f8b63171a1b8c2e0812f171648bca208df89d9b1fec9eb45b7970e2e045a2841908362ccc37593f30e8e1c0c3348b8b0b6e3a5c70388410b2e20ee42494808ff712c43718833107620843fd8e971d9a45024cec411082a2c7c2038b4506da10345aa85c10b8a2e2c51086930cc2267459951598bc209028aacb87091a127ca248b808bfb0d6413186450b9217f435b51158b32317a3e0c17f0f8144362cc8c58a13b05fc1f545fd84c619147c48f190bfa4272870c1f103391f0620d87c107d5435e2288e3f0fba1b0ca0c456f8ade1ae2866c6430edd288634993f31442511a84fc0a50add427627b8cb6a0ff2ccc2cc8cbaa0df07a43d5506798221664585505b811a0c42828cadf208f166453050258b3229fa80fc0290295403e67f859916893fc620a80fd23d93fae59a859919a93f565aa85991a693ef62cc8b228d2f1a5c985481d84b2098401a434981de0d249ff820c8fbf112c3ee87df0f6221d440e4f9d8dba52c21f5c41b07d53d4e7a98e251f79381ea53918903312166812900f203e3e7442c8e069f9f07bc3d54fc38cba1b627e0c323063e42ba7d0cdd306213e6ea5293fd0a013e261318de09ef31b4436b95209eeb0494a824f678daa1b4436b93b31bb6504431a4ea783a23a9a4afc10512bd21de0e888768973144c25c4f5589ce522a7a4c0e527693cd636e8fc29e5b0224a13407f81d601fa460c64111811dbe3b787be9de31434a2a4ed78a0e52d2013c107004d3b1607093a69d8300dca0e4ebb834a4c3275ac0851dad06860f681a09d670e0c8664eb18dbe3ce23b7d413208d163e324876e81ab163c06a4eaf88f252b2756d16f25b613f2445c65f0cca14a44454eaba43a0afa754c059232d3a9e071949282b307640ac4ea5881210548864ea3823643c2750c1ef26d93a5619a865b26593a1ea2191149cdb1b3436a876a98e705140a083a498e34f6c3fe87be98d70d0433986a898bb19a47cc4c538e3a488a61cc41b12b52e7e24f849b0bf61b4c2eb856311e23a1a58dc1550c5125760be8596851b0a34120495b86e6463a1d5c3ab18e5256679a86ee87570eac2d68c5d12b62e7c4ac8c390b32103c58d495b875616b462e8599082a2c6a4accc530dbe256c63883450e36256c63883450832) (ReplayFast.packedGroup 6 0x17042f4883d10721ee443c86f519d2312c9138239849a2f82059c41301661f3438187050c8e4e5c36786eb07c6442c8919119038e3fbc9dc81691c924d6406b80d9041e158c0e684f724dd071e855856d19ba106c64c40b38166071c2df94a50ac2072c20981a3089a474c11c444d8dd645841f192a320fa3c4c8898e731fde010c6e142398166071c2df94a50aba15840e084710396050420a84130dfe0cec01382390882419211cc33b07c6113415f8239243911363238913278a524473e40b3882a106405986eb0dfe19a44db80b30dd61bfc21f8441089a4194937444d8cd2060420a84190826147c2df81fb089a11da19bc6150c8d02ce20a841908260f8c95183372936035c06c81e9016649bc9fe852d1bae2ac4564900314d126de4db89f31282245223bcd1d103635ba226c2252192334219bc3e30f56110c8b080c7066e0cb47844225903611345f0418199c2358c6b08d171586104c621836d1a921b7c4f489e522a621cc438887d23461ec48c587e3026604e49138fa50832106c64e86eb0e0616742d68d530a96219c2b98575044a11dc91887131bbe06027d2cfa5089136c61b29185139241a221dd3db0b6610ea3adc2010eb5257626b895c8037006c6d84ded803637b28cbc01b232d460600d91809d53006c7544ddd8036377240ec01b1039222e00d888a98e7006c639495f8036257a750c01b1d4137fe00d8dfe973f006c5cf4ecf80363b3a313c01b0c4d221600d888488b3006c22c526f80364c9a1d2c01b07491afe00d86bea3d7006c8f540178036005a3fac01b0fe949b600d935a82a3006c0a8428980360a22935c01b25c9434e00d90d29123006c44852678036502231fc01b0c7d480600d9200931b006c4c651e9803647a24e4c01b1391336600d8cd890ab006c42a443b803610ea1bec01b06f9419600d9064a18b006c862504b8036412a7d9c01b1f65229600d88a491d3006c474525d80364c624d3c01b134d496600d9324a4a3006c987516b803645aa926c01b258d491e00d9286a30b006c8c240dd8036037201ac01b0069453600d914ca487028c084520b90922102410c2a70d710f4e45f83d28eaf07ec41046678b5a285a276d36310790d4600d8685277a13ac3ab84ed23c2361c16a83510eba199a8f0c68509d61d5ca2d93070d9a476e1998746a38f45bc31e44ed8036036c06480d909d9281600d86eb0e06110450251358d0a16b44b989e1246a1b3c37592f326ae4dba865c52d22911ece10081370f6541ae2e186e320d51e361b985c505921e32864cbc9185e0db412689f9285a21745068d18a11b4bdc2ca50018b5a13ac4f08a170b2a0bc436793570e053fee3349086947719a451d4fb78cd252027d8c01b0dd21a74a044fa5868a10545ee4e8580364f242a085b306a21ae43428e8513913d3e36886d506f61d1c8bf92f285d30ba4a0883330e013ab600d93c90a821a1435c8ead0b6616c47674f1f8bb2476a756c6850b7e48d437f86eb26e138262a086851c11394620d92aa9c6b45bc8ed4e2da4562f6a710c0570c1537e600d94a9264a38d26f1c01b0d0a1ad497a93bd2a1e197c9638a318d9a1d1a506c01b0dd24f6434e87030cd20cec716932693eb1294506856293e3014c2b149ef8aa24c824f6c85d1fe5279e27582f127ba16524f0c5ad2269276e53d824d158526ce588824d16b50ca65e48a691d5a080457d4197803628e40cb8328870f265436c4379870e0de40a549958036482a16dc69305b525ce2d686fe89db13b433349419fe60d1480049259bbe3fec7f943b385860eca1f4c6e90f9a1bfc20c866907d21b1c32749138d264f62471c1d51c464a74193850b01e2491a0abc0eb02ad22b61fe819c911b046c0b247cfa19605922b8c4c9219112fe2e58df880d711ac249401b9ca212fc035801b115a25044ed857125d225ca2b8c6df003601ac95c840f11c512fe205806a87b7132484640d18cd63fca061c507096901c601b8dca80df022c0438fa480d73ec400d89b3115a01ac1ee897313ea01bc6f1820123c101be209806a80db1b5c2b1406b80d63ec400d89ed12820f8c036812f003627d436e86f310e221cc3d8883507b62654913836d0486523c36e801b13ce170c40f89251f1901b67d8801b00d627b41f189f50dba1bcc43987b1128248bc1ed899480d73944035801b13b501ae00d807100de01ac8a988790e3a01b431b866928261ba44f8940f0c72279c2e086a9067a12fa036c01b0c8627c44d9915310f21c7406880c300da15c43538ff30a5a244c2df8415043515c6036844f8cd24f62036c01b0c06490c4f3864313e201b42b886a50cd21674456801b111a26cc8a9887d0fc621c48c586df0c06471c37485ad13de1c044f08f510cde10642a5844f0ae608140ff87ce8ae3006c32189f11366454c43c871d1fe6244c2d684151f6d01b62dc85bb1f62006c32189f1056226cc8a988790e3a15c43539149068219a400d8913115a26cc036806b082a378c51882011e3e3d3c0b78e20a48719044f65131883644c48a351f98dba47e291ec66b075548de1218e90a4231bc443987b11ea250dc71351f98cd6388a8f9d1a323cb04bca4740af815e01ea8f1c54b0ae9423e1a282fa9f6326cc037806d00d6006c728908f23c6104c6f188ad04022f8c7d891e512e60e9c9be51e39282))) (q (ReplayFast.packedGroup 6 0x25cc43987cb158e19a441d42258402089420c87030e0216b43348d5b1ab224945ed84111f7e3102112c201103611dc3d98d5b189625cc2088669044910763758b6316c223944708a5516ae1bd436f887910e221f438e918b0fc60d1c8648419083e107438187010b3a16b43348b590d4e152c2b9850722c5432637a8871231621cc3e187b116ae1b7c40d83dd16220db4952923102fa15d45ac8e7f8aa24dba2bac54b0b0215d20c1cb3719d22a8431891250832060a4f9cce116b62b0c1ee89f3026e310a26fc69309bd0d5e1f18411014202cc8648fa506ae2d1c6688d1f1f5616644398d15109216b480087cb1a36250626b82c926450d5e1f184111f4a39fc9cd85ad0b66449489e819d06e6106c1ab866912820d143ed91930586051c3318661072e024c36985e10736479e09686810069464e3ed82c916be16646ab4e7f8b7e14b473f85510f964596278839b0ac539fe892913d06e6106c80189419ade353c73f8ac886af0d5c4a08d6ea27b2c942cc8c9aa24b2cdc2cc8cdea19333846b18d1716b62b0c3a08c9ca0670d148194fa597722f2457d8be117521d045344357a74a1bbc43c871d0cae3fcc6738ac919461d045b0434f869e0d5c06e4657968e166468a460b818e0ce404082ba89bf051c25e8632896f33a468f841b1949071e36c8fff0ab613e2059c0a11d3e16ec05984b70e061f3437591610986071a25bc7ef0b7641a474f85bd03d21be410d844324ba030427e850108f6156c25090c50db2195c26f86a125fe12da059c0a103f61fbc2dd90690166459486487030d9e1bac8b083e307320e6c34091670c160aec45580bb17922f845d48fa526f9432633481fb083207a42218477044a345c68f8bc924560f7461740b381421fbc2dd90690b7a3a7c0fd841107c61bac381841903d20ed492e885709fa140423d855b0db2195c26f952102fa0c4412190c9243202ca864cc2f1036312a30fc61f0c2a50c2834c70503d205327d2cbb91792106c5d441c7a246442c88c81c71fde3aa60f381689d3f032406c821a9c3f0db480340a1881e02826e1c42f293648026e0c6a10e0927ce6b1889b188527966748239243126de24689859f1a3d1a050c4090141250e2a88984907f0b243358fc5107e3fca48ac4eb13a523ee63c8bb91e2a307a432d3a50ddd1d8e81e83aa8e5b01847a88d64847308e4625444d8c8e0a2615e81150571060615e82b900a2045607f808081673384674903d19c9028620980a1025e113414480b30b6605040b281450302045437593f30ec61cb40639233065e0ce434d808107b20aec1b4824311f626844438d6c8e5b104c05980a1025e113414481150ec616b42d98141232605942d884150e5a0f3c8858fef115624542fc8cd08e5b16cc097844d0b6203742d686eb0282051439683b705064534432472d8b661054375814102ca05141ec86d707024f9c1368943025e0aec9fe80bb17722f843968b94928716cc097844d0b620374923856123551d8e9f985b3028205942d886470c3e48cc1e789a701ba0ac415a85b92485045620980a1025e113414480b30b5a16cc0a0919302ca05142d881a307c61d8c8858fef207601948558115122a031c9198081256e39cc88c8943224a14544db91450656437487780eb1b8126dea2290c12692327a4a1c32f1d3d24560d189a701ba41f422390ef29da03e473993c31e251d8e20980a1025e113414480b30b6616c4323916124661c0406e855d0d2616b49e2949122da4d1a226c99713ee277c9738942851302cc2d985b1051210fc06e86fd0df602840a08145089a15743b148fb98963c9c62247638b6616c421f80dd01be269c2d684150dfa1bec8c98165275640b443283c3076a23ec862907d21823fbc89292b708d2074c19293490ec64462432c6d9132a38ec9a3472da5ce2f62226c647051631cc31e916f268d0a2605986fd0df602840a285b30b62104c1f187fd0886031c19680811e1205043238c7313e60adc36c94911d5102862098181082a27941448865122a02cc20981810dd610544db80a105161134369872c889b158c22692f90c0926de9f986eb0b66031c143832f136e1b4c36b89e98f9e0f624dbc6eb0ac6113403b838100ba0aea050d3f30dd610542d985ad0b6250544d380dd136e1b4c36b85550aa618b43e780a107b20a0c01a49b78ac64f9c22686d507020e0c212866523ce2152144c865122a4fcc37580b30b6616b4323861f0c2a1f3ca2986d707020e0c21285630b7607348f3808d0511245643280b3082606040d183e3273624542dd85b920fa26dc078911e936f3df47f7910b20fa42ac0b68dd1088e2a8453d8a8f008a394248ac4150c8e458491987010c3e1a4c4f2939b0b6616c44d380dd122a18b49fe80f91bae0adc5658ac7048640f248ac5ad0ac615ac9a34865816616cc2d685b10826060437d89e91c3e10546e1841510ca00ac048801d011a2454136913c90cb10fc20a89a720fa26dc7be83a32756113486e83c3078a10948608fef207605b44324dc38c8e0a2c6e14e1f93d202cc2d985b1082606043fe8443018e0cb420a8f091b871bf437d864713e6158c22692f90daa387a4f9c6d30dae45c24f4c0b30df616cc2d8841303020f8c21f83b5082a11344db89e593ee250c9158914936f269c06e80a30c5911362b186d9091a) (q (ReplayFast.packedGroup 6 0x23ec4f5d3d50e960f7c6ff49db9772093434287d118f20dac81788530b82314c67148fb99ba2ee466f8c1f19ca31e42a5824d294520ee19b8c4319c21cb45ad8d490dbe0db490f8ac28e5b103c0594337881602ce19b80b315950cde39680a1066e101c05988af14d210144ed8f2708762b12396c0b31585195e2e18db887af16c47424337866e02cc0508ac314f60f5c534841514aa2a841b68abf0b321b7c56091350b5a2b1c9ed921115890f5e53d922b15850cde19b841101662afc36f8ac314d22a842cc883b15822b1c2d687cb05923bda19bc0b308262952059c0b30142166419b83d71ab6101420f43d781420cdc20380b30b32101420f8d5317b63104259824d07ad107e89a85ad1e550cde05985990346028419b8d631ab644d42a885ad1ada4dbc3e58ee709ae1fbc97d90690ac619a424693d0866f02cc0d180a10cae1044704841f066e334461781371f5d0cde2cc8337187e33746a387b3083616b420c8eb919310cde100854103461b7c71f833d0d721a2c19b872d0aa247d4246921326dd107e20f8ce08caf02cc2cc80a11076195c68d8d171792334468a82c90b5a4f6c3e58d1909ae373c8d34657816620ec2cc80a111f6195c6a385410aa216b48fa936f27b64bec6a590830ac5195e100859903461b7c8a98e3f10e621f419e88490fc6112c20c87bf0a821ae4334872d091a1404a1084d7210e33946ab8e570b5a195c65048fb816608042cc81a30142354c6708e570a823ab42a885ad23ea32749b793db03ca1bac703468d8d0a1ad232bc6eb0e063b9c22092a887270b2480b40b381424f24059839316c62d6c5a38b1116ae195c203843b15f63ca45ae4657a2a621c43dd88730f621b7c5888b5b01422cdc9138c39048626cc5928afb0d1a458a1c9c4090cae0e8c1c9841511f62f8462584b71aa23b241b58e2891f7195c1d18393082a453c47d887310e21f0c3dd883b10ca2f2478a8c2e90cb30e48a38bd90592353241dcead0141195e1c980a1082a102432b8ead01424f2441d43939a2e358c6218d4907260dac0aa84092776106c670483b8dd652a450285b30b5a150483c80a313923a6c06e4657981a2ea463c8657049a4f2a1c9c0a1082a27ac6b18bdd1a9232748a986eb140a15042048ead10e652a42d985ad27da33846af879d012a028c16482f713923d5a059c41316c62d1c5ab915310e621c43e188490f7602cc5928c39080a2cda059c411080a1bac57d8b5b01422cdc7568b5f0592405c991866927e625cc20c8b590b060fb2050c0a1016620ec7168d6b200216644328c4b1ab6100c2a8840d0cce33a411c8d6d1596171409b839290cb1b842cc83a31f4a154443288730f86416478a92b9081a29a282cd36f02fa100c60f840d0cce0dcc1f78b9505920eaa7d2c6e118824ae45604e2d907602cc0508fa527aa102c2d690590b32356c620840d1c594166205900196c62c44206922b15f53e962058c0d164a329420193a518f20db490f8a8e93c716b44f143a98dd20ea26b5c40b016535760be817f1cfe356a629c9d30dd238d2492d4150e0120ee05980a113d635845ad8d630b32354c2a885ad0cce1f2c9f28d5f09ae3ec470a8d5c8caf32948a98c98889f2a3c9318c0c883b16646ac43378b3231047df9124816702840598d171a3a347c37a887310922d1c2cc8d150aa216b43e58a1709ae346c70a9087089e34620c1d37909b502ce19b8183016635bc6a78ac922a60804439887d10921f8c22584190b3235642d685510cce1f2c3828fb71ad502ce19b80b30b32101c20e86f51596356c5f082010b5a154433389251ada19a433593d91ad1107643c887d0e3a1f8c20e81fb04022b0453490cb23e910760508ddf08962f6c20c85ad0aa252249b786671d7a1c0c3e687050d424d645d491610fde0ce482c43578402377a19bc0a101662d8c37a887d0fc621e438e8b6106ae239419b435786ae07ec5b18b570dbe295437a887d0fc621c48c588790e3a2c940aa840715f60d147f99149089219a429684190e0a47d42ce91e316b10d5e5b186f510fa1f8c6ef8337880e2bea0c1c0b31ac602845ad8d611a922b0c36f82011c7e0d142038bdc81670d5c0598183219108963348972830710743758183107634720c1c41d0dd6060c1128d6f15920804318907d0832191c9f9870305160cdc2d983cf8f9e0f3a112c599044a2b2c56086f523ea25cc43c852d18a51076050841d1f4a334468f8c8921563eac1b988732776212432b84190b5a400438287cb1f6e346a7d2c18323263e942cc822515962a3c53d841b113606c440d51939ade2b243a08ca29f4b02840c18599044a2a3c5608411083647d47d2852d2005089610091930449060e0508aa1030608048c9d16120f94326050841d06ae2cdc5b18b61168e29545ab91530dbe21cc43c887110fa1f0c38e87bb0fc630e459288e515f61044588836d1c1a090c864828b22c72d742e1943300c1432637589f3083250ec38149f388924ab419e82c326f523961a288e19fe6386c224441d99c2358c6b08d1716b6352456186df0402107c71f834508222f721abc3570dd60284059841d1a3a2d1c41dcd1f0dea166443c8d150e3a47d44b984778a5a488a20fcd6316b635245618c430dbe488220ec6eb014227cc0c186eb083a16641128acb15821bd42d685510cce) (ReplayFast.packedGroup 6 0x40fc9eb8243091a158c9a291d30da61b5c2a98e7d01524ff400d8285271e0ada30cc351080e04bc746816301421bd4439887910fa20d43d8871d0fc61864761889311363a3ca148b2118f6321463b8a8b12d625b412893d70cda0d1c1008631091e18a686b86290632305a30cc351080e058c2b086e91f9e186481ed10d162d18663748351080e04bc74684ad07c640f41218e7d01520c349fe814b0c32047a746ce8d0755412e54a813716553d5e8899119098e447a30cc2c10c320ada68cc3ab1126324c54c8d19165d3bde7ab8b7e90d716645a0463790d613e21f0c6d71dee4dba1a8c41111820f841a886ed0516190c345863727b5365e36b85550aa6412c1d04c718c861a2c37493db18e218da1f0c3e106a1176e88882b887c310143df864329361dba1a8cd9707c2365c1bb86ed07ba0a2c1e883d503e610641a881652862104c01481270d821bbc43988350bb634ec572863116fd432e2a791d09b2f102c1a8840521961bc443987c30dd23f3c6cb85990826458a6cbcd971a6632e467e8e9b17e9423e8e8854f0aed176e2e085db0bba17a44f58f229f7b41942df43518dd20d4434e837707ba0a2c1e88441087e10bc20c83d51aea22fc209802f0052007c018811b024e4cc49b7824309de006c246906509fa02547de86df096616645b5903d16cd3ef6377938910e623ec3ce908f1f790d46205840506a141362cc8a6a9f7b29b43188b0086fb1b5c826837c86a31ba47e78351082649347de8c8ca49b49342cc8af5164e491c8a9524d89662eb492386ee937f2cac2cc8cb286a31ba47e780a10c06104c1a886e10dde21cc4248871249a23ec2e2903f1ea24cac24889bf0b322d2459a854b140526fe3708d2119aa2acc4df83731406153c10f4fcf8aa216b49b78fcf0e050d461a88b510b3234c21a8c6e10dde21f43f188710f7621cc3e18351248e2f0a926c6e10dde21c43dd88730f86484c9238af795ee16645de524790fa1f8c43c871d068a50ac7f949b393662cf21bec37b13d61a041be5243833a479a911cc1702ed48760aa9403231d0d463709213231a106c1d68351089141be837870287c30f843768377051610bc1e852139d360fac20d8e5703522bf44ad8a4a8b9f04cc10fc7bb02aa463c1d8821f064609e43c3870d0b9e153440f521182fa481e1b9944ca4030d9c75551d78f7a152c43351c78b5a1a749ec869f24dd46b60aa8576a327166465c516396622e245838b531bce2d0a8b0c37307dd449636f86e11951432e36f86e1195d432684187b910fa1bcc855c6e10dba32f2841d22717d631fa7dcc5851f7141666768bbb1d9231ea610c3ab186230845cb8de7181d3ebe36e8fae9f8f1b4c7e3889082330d8416082bf02320ce435b4d5d84223572817c0590069400624f86009f5f1b7c3708caa9f4b150424f84bb0a02481c3004f618db60a427abccc1229e21cc3e187b10822101c6338d051d1e3cae72b81a5259d3bde2d68ef69e2b0eac78a8ba09e53224c9d183ab1e2b30ec74d8c2a9def45543814ead9d5a0f8c65b828505713ab61f193fd05813a6e164918c9d33046c9224e85a4a2119a71ac5b101b938b616083b9057538a637583d9050e2492703c43f0d224fca6ffc49f25a937462a98dcf8aaa35aa6dcd1810b2135ae134825d006935a62ea85d713d5358e36683d88a5703642958f6088c7118c2df4d5d8b5e16fa29ec5450a7a03726a9c3610d79351e37584410b661c0a671cee519c6240268cc2011c7d3396a03801a99c719a49f04ce18cd24fca668d3070cc5332e2a8942e994b453436c4c9d8d061ad2629c5510db1312e0268562988745348694bdd866635c221bc43f01b910d621a843701b92f2692686b493d705244f54bb988f23e421e9c37f0efe0f4c93d46378c6e18d42938cca96b73a6425d453f8a7e2d5e74f85be966f07dc06e4afb823a067a561d3d50a561d2a4f5c143006927962cc8d9093c716646c6435f84320f7c1af846693b70dfc21c8ebd07b216cc45f8165080200bca0249b38b3233da47dcb4d0b3234b2429ca59109b166456b483b828200d2396c1410035148608d83d486cb05b46e842f18bb20bc21a8c34510990cde34a93f50a424c2a059d1c7261502860598403014108e61b2875c81430cdc6748d6313ee02cc05089eb081a32945f083730e5a2d8c6ae840b189608e41a887bf1ad2170c2cc8d5b0aa216b47ae92350f8a51446b643519896103420c89e4866f02cc201883b0166028439688fb066e26cc1a893d513c627aa1a8c0a115862bec1b9835113b60dcc126838f10a61ebc90b8b370dd21a2c3df8973083246b46ab4b379aca3554a28855123ad276e1d589db18810d462068b5706a20dcc1268853166e35525abc6850dd2176471a941e966f15442d6936f246a05f420c921886a30d446204afba74a30341268f8895874e942068b9515f6488453449b3814202cc4d98abfa79227aa4d9c83b0e5a0cdc059840d157e2b0c59b859916222d5c4d98b5f0a96528a59bc8fb0e5a0cdc059840d157e2b0c1b9859901421a145888b571366152c81788530b82314c5ae4ac38b322c9255fc59915f5276e16485510b5a4dbc3e5817d09ae0fbc9e0932291f702cc206883b1772102c60f824d11f6337c2d693d51d2231e247dcc1f19ba265c05080b3081a20ec2bd854b13b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21e4422887310921ec441a85e71312171c9df93d7265612445c88c9518322cc46578cc7153604d425886310b9e3cd25c8cfaf0dde21cc41a93d70922212499593bf0b8e21f43f1887b0e3e21e438e88450cda251460a8a97165a3244655824904020d1c318813708a205d418c80648bcf1bbc43c884510e61ec441a8b91277e4f5c1218b9f1766179c2588f35223209bc26080230511179e2f38c549767179c6364b9f8dde21cc41a93d710f21c744228945136e2e4e58c8c3715061d042038c2697230eac4498ad30bce444c8448985096244624c2cb83026e2ba22f3ce91091a179c4c24ad396d604dc5694a3b998232f465f8223195125d64ba8d37139734ec1118d2292eb3ebc37788710f7621e442289751dee088c5708c39080e34024bacb67159e1d042038cec928b19ac62383c692374bc48e34907844a3e92456c42d1b850f5e2d683d6914f024448d425581e20952002c0e900090f8636883e0910b07bc45647a58a8214023bec0871db91d261fc8e828e270f147ba406580ca305a317c55d1109173e03391948a5f01a43d244bf8dc24ae2191c0ef28dd00960eb802480130774004425583ae082a112d49d173d088e37184be843f20d491585c527ae2eac5d2848d0dbe4a4a0bbce4902ce15542b1413f8dea21c43dd922b0c5e2f4a09cca631bce29da08bc1170c864f243b74117a40604e437a88790e3a089409f81770446045c6608c8f19521b7c20a8baf1fe60d14334871b08323fe208bc2250272028409f817704461bd443886030dc23a4420a8117138a2ad413c8d22822f180c08b824506d621f43f188710f7621e438e88730f3a087c12a827915ca1ba49234279808a1eec1b5937f0b9d095699e8a2c843f2b3c4ff8d7f0cda0d1c7f98ddf0cde07fc0b691bb0761045e5368be5008a21c43dd836b26fe21cc424813302aa087c1d8800f1032500408b825484471bd443987b1106a21c42e293d7277e48ac4db848d071a3e3440f86df082a2eaa0bbc13f0dea21f43f188730f620894449889b07221b0c0bb8cc1191e25f44bf8279175e377c1a288e30e3505de44d8893245610542048ba4827f0d4409c80a10dea08947dd81770222319c3748c35082a491c5cd4111825e21c48c58873109220d40d185c527ae4efc99585c7091a01242b18549103e088c088813f0e921c2403280690aee25120bbc3511f76028409c86f510f61c7c438918b0f7621e438e8873106a0c8c61d8c35181630c453c93d702aa05dc37484c9099a15e490e86a70b3a28ea191c0a102721bd443988350a5e0c8c9df452f86a23eec37a887123161eec43c871d044a319c4aa8c131502313c61c8155184a28344a1859d23c63162191c13906a21bd443e87e310f61c7c43c871d10e621243e18835044a4f5c99585c7009209e42048c210646306449a8b8f14ea19b47f99149048e0d1c33784cd24450c8e37a88730f623ca41918a771d36298a191c87b0e3e21c43dd88790e3a30e40aa8b9102ee0a16266914884f310541124139a40602841a883ab0dea21f43f188710f7621e438e88730f6208943018285064634e46be8a2b197e2b8c6d186df06d63a440aa83470272463c1d88421084608a413c91bb0f0e14bc3be914904a90c8e1a8822501420a141d586f510e21eec43988350c0648ac443825104920e342e38323082a18be538840917662fa461c8bc286471bd443887bb1f52428c55c8c93139a272c9dd83b102661c4c19189748b8f123c2e385e8850b10247464225a40618bc1428603044a190c5c986f510e621244538907152a32a459586df243e1b1c67148a7936e3a4444986e10dea21f43f18871114e04dc0d88ab51c8e12ea5c9c351050a18bc7dd86ef10e621241128643120e255421d8c70920f171467142258c5e0a1405083510c061bd443e87e3044a27cc3148cc1175e2a546478357165518a637a887d0fc621e438e8873109220d491593bf27ae4cac1248bb5174e299457a890717560944247866d068e18c410081370c5127ce37a887d0fc621cc3d888710dc2224c5f589b7114e04dc0d88ae5156a377c53648a7808a1eec1b5937f14b22d9c45385ce936f1bd443987b1106a17144db93d6844b1bd443e87e31f762b6c1128b9b15022c5c63383571869089637a887d0fc621cc41a93d7091a08940978563268a1b3c4f9859903622e6462f8ddf18652b6e6058c19171e29d41ab8b0a844b1bd44398835277e171437489f30b322b6c61d8b93186608948b94adb8dea2b6c5319247150d2b6e318820108322c6c38185ad189927ce579896b961e491c58e46198dea21cc3d886188c5f0d441d582850dea21cc3d892030c3318649158f8316f918667c38b04850b0bac1a883e3050a1a8c32183590d7a1adc87785bd0b72151c756830320fa448c9c58f0921ba03bc0eb8e730c5e022418a806323664462142c61906a2058c20386f510fa1f8c43887bb10e61f0c3d883e312d62b6c3748fcf050a420c12189b3137e23ec967918d07ce3f444f942858dea21cc41a93bf27ae090c246828495b70d4437a8e8d10e21eec43987c30dd226247e78c7715562ae452e8adb02fe4b3a63bc13716d62d4461c8b40850b158c8e985531cfa02a49fe830d00360a1415b496b86a2058c20386f510e620d41f183ab1f7625ac6128c1315022c5c3a08c3492d7) (ReplayFast.packedGroup 6 0x2bd45968b2b00c21504202848d1642250427c47419f5e1bbc43c871d108a21cc41a8647014228ec9eb85a50e8232444a28c948e833ebc3778879108a1c74439883527ae124424685c710924cac9df887d0fc6166439f8945195e2a6c65c84b10c621544a4493451e6a130c72485cf029e401239fcbb1152e0d5c66345a596622c9c1118b2c850b179c08b88f5050a028439f85a51f5e1bbc438918b0f761d0469b8ab51a46172c2588f3911f648743abc6690b5a3e2a3a0cfaf0dde21cc424883527ae12343a086ef10e620d49eb848d0b8a21242cc84050eae280c2a4856302921e94a1080ad09ae03e47fd875c8eaf334c66a85410f4a5084258934527fa45bc47b4741880a50845e890348e7f02847d786ef10e621c43dd887b0e3e21f43f185a50eae1f0c39f874114da379c2028aa68e83172c3a0863108321014676882513651cfe7d786ef10e621c43dd887b0e3e21f43f185a50eae21243e18835277e4f5c2e3848d0b32484c39f8405154a2a8c2a89489268a15043d284b109864ff447bc39b1d0d1cfe99585cb040218c4228894d0846108439f8419080a2eec5de88259d6216b446747578f861d5c5fc8de7080a34023abc6a310921f0c41a93bf24261d5c3c9840515511e4e100863108a22534211842106860bb49918a1d202d1d5e2028bc08b4b3ebc377887123161eec2d28b47169a2d3c5a48a530b8a23da2d2cfaf0dde21cc3ab80a10dde21cc3e185a51496379c2028a508b4b1bbc438918b0f7621cc2e587c324261e4c25881551d6248742bc85770cea108c2be85a5104a166a3c9c40516711d5e3e18b031bce101459f42859f5e1bbc43c871d108a21cc41a80a10f260a143ab89cb27ae273c4a28aba939f172c377887123161eec43c871d108a21cc4248835277e4f5c99585c7092225144e78d2917aa166425881551e72091c90e85790aee19d40f185a50a9e3ff23abc0a10c8e3ebc377887b0e3e21cc41a8ab71a6e34949eb81550b321234697855126de52249a29359098604bc84c9004850b02847d786ef10e21eec43c871d10e61f0c90982850eae29c453680d115c929c637788790e3a2114439883527ae25142028aac8eaf3ebc37788730b320284323887d0fc621ec38f88790e3a21144248835040218c4228894d084610843ab8a711b2235fc2a8936f291212c40aa935909864012538c87d0fc621e442282231bbe2f923abd3bf27ae4cac2e389450eae1cfe1a182ed2646405c288873e8eaf10145e242859f5e1bbc43887bb10e61f0c909859910fa1f8c43d871f10f21c7441a828515d629bc56c91490eae377a142c201050a2fe46ef8d9e850b4f5c2468285025e10149a28cf8850b2c6c0bd8be7050a360a3c9cfaf0dde21cc4248a7115f22d345a78b530f1e1e4a538cfaf0dde21e45388b511556297a5a8c71d108a19ac1118ff315f92aae2e586ef10e2462c3dd8b6d11ef12c40aa8eb1243a23dc2bc4a718dde21f43f18871231621e438e8b03170a2da452d8b7b22923fcc1a28155291a131c334844912eb15e420c905c91eb179c08b8faf0dde21c48c588f512ea346c6938d3f1a72428c25880610af215dc246859d0a921e9477391dd0ac525d67d786ef12ea21f43f188730f862d445748a7115c62aac7934b519f5e1bbc438918b0e82080420280a11a12340c67880610962055458d848d168315dc09785490ac526160978b1a92eb21c43dd8b5114ba2dac61c8405168123d62f381171f5e1bbc43e87e310e61f0c41a80a111ea25d44c28ae914e22b8c9a88aaba262101455549858e8208042028bc31bbe34324bac87123161eec43c88451a4e2ae469f8d39214612c42bc8e97243a23de2ce86691f1523d6377887d0fc621c48c588790e3a21cc41a8b511712297447a88f717062dac5be8b051bbe31ac1a385c31e4e12c40aa8eb10b8e091c12781ff0aee19c486545e78bce17f420885e706b2045c7d78407014226145d98be9182e25d45458a950cae2a5a4bacfaf2442487c6408c7b0d8e25d260bcc13182a303c2e2897592ea3ac25f4cb0b165a2cac32b8b2097670eac5978a992442320a4c2c5e7080e028420883e306b2045c7d786ef10e21eec4c28b931766090c81f90c9184a313c61a8c3915012ece20386ef10e61f0c5d98893097e26dc5538f2b15692ece377887306b221ec38f8879108a20d45d985cb17a609bc15b807327fa0c441618be9231a05e453b4be9986a4f5c2a091a882f3080431883a702f12f4e4ba860e976730dc5418741184d2e4e5c989b7173f29645b38b4d18722cf25c9cb13161e293461c8b0c97232c644db8b7a930b1bbc43c884510e61ec41d58b9111262b4c4c284b11d2e25d62a08eca8bcf10441f185e704c6045c7d786ef10f61c7c438918b10f221145cf89751726172c5d98ca3192a30645988caf1536263c2588f390c624884100921f026e518c33a90190cee05d48e187d51aed2e4e60a8a97165a48842038c8092eb1bbc43987b112ea2e4c1b58bd31c4e127c7c64bd395d612fc5c24b9398762c745438741080e30aa4bac2630dde21e44228bb312ea2e4a5d9c5cb1fae19ac8fc82c30c1e0cf4188826f26e52e7e1d5898912eb479444945e7822e3ebc3778879108a21cc3d880a10822179c51d897517232df4571893b0755179e08b864708220f8c0508faf0dde)) (q (ReplayFast.packedGroup 6 0x172c43987c3186218a44e5849f1a45044613c8131022e3ebc37788730f860a1422783e3022204e47ef86450812126c74486db09820a4488c82890962090c7488c2082730444227813f050a172c13c8131022e3ebc377813914a612c443c8845044621c48c589f31e2a05544a185790aee15f462f41398b963ebc377887914a61c744228c5501a214ba088c44f07c604fc14285cb04f204c40d181171f5e1bbc43e87e310e21eec43c88450ff221cc3d8873f09623ac430886750cee019c13782730222102409c8beb2322272c121848d09a201cc15b833d0892114421181731bb104e65408c39184904463778871231621cc42487c3106a10249eb932b0b8e26dc088813909222c6c0aa81ff040a423a39fc8730f861ec43148be5189e379c20490588c5310244db8c20889f104c0984285827e09e409881171f5e104c14286ef10e61ec4227862917d620948c8462990e21eec5418c390812309a227c8730f862f9c6f3840919dd0a1637788710f7621cc3e1844f050a10244db81391872309a142c35d15c223dc631413f84f204c408b8faf0dde104c1f183ab1d22224c09f8243025e18a4142873f0e8337a47ef86450bae3d84144473f90e21eec5718d7d18721024681428586d6523c43887bb10f21c745718d7d17f6191c6d181551fe60a141d84629a91e36722f3c1731f1d05e61ae8c45158a05e46a545a586ba30dc55b88f71a49163e7d786ef10e2462c3dd8ab92146349c3a08d3e889f31444db8d7a850b3fbc9a48e491d5e130213cc415026105e643987b110e22fac13c91908263045c7d786ef10f2211443987b10bce0a141f1813102f2163c2278c8918162a345d38c91191604dc9158223072a323c64a8243095f127c6f0444f822e0a142f381311f5e1bbc43c884507c605e443e87e310e61ec42578ba9151e113c1008c791bbe44f420f8ca2895f045c14285e702623ebc3778879108a0f8c0bc858f0b4a241c1f184af152a29949158a74895f3ebc377887310fa1f8c43d871f10f221143d882010c62114419e8319182e04d409b921f072a470c0bd81750d8e090c03981df056e09bc30c8611096212bc4bb921a8c332ec49158cbc8b4b045c7d786ef10f221142f3828507c604c40bc88730b1e21f43f187b110e22b6c39f85cb0b4a127c7c68867252e0da41b786191522088c54d4619893e17947d786ef10fa1f8c43d871f10f21c7443987b10eda0804318813708a210641ca817b067a09c41218073036e289c15b817d1cda49eca1a8c8522922e922d2cfaf0dde21e442286291475163e1f18faf0dde21ec38f8879108a21cc3d883ab198a2a646498cad194204dc90f820109620e5468c817b0d8e1844121833d00e651f20bccfaf15ea2c2c5938b2d165e2c942d2922b0962172c59586110c1a19149a4849b098104c62f38285022e3ebc3778879108a18640988179128230bc4838329986230dc1118c3a82f304c408b8faf0dde179c142858f0c3205e4194890710f21c744e78ac501a22b224e7c87d0fc621cc3d8893b0402377c62441798262163c2f38285022e3ebc30c89070dde21f43f18879108a05e44e785cb14a627ce543822314f9273e5418aeb14de224c3c9c1b11bbd05e6377887d0fc621c48c58879108a21cc3d8893b0402127c0bc852f1bbe3154258815516822c6a297cb9704462e820bccc6d1bbe2e72098c58f0bce0a1408b8faf0c3204c42cc852f14f230d461b8c2f02f2273a297c4bf136e2ad20bccc33083e105a098c0a10b1e179c14281171f5e1bbc43987b10c3221f43f1887b0e3e21243e188350f26172c4f98541026205e44db8f4714da2b3c2a58de715ae107c55341798f8604e420f90248263172c377887310fa1f8c43d871f10f2211442482010c6211442118421067a2f4c35c827302f20e9c33480eb00ea05d4326860d026214ba4f9c3e31f5e1bbc43e87e30c8e27cc0d881b303523df4789903b00a6398a4f9c45120fa0cf43f78e9f0b7a3aac26192991ead1e4e4f986a30f262a0c4db8ae08f2724ec5ce8c630f264efa4f9c9f3173a31b41ab8a828c330eac30c89419d22224c412c24323c9163e14285e7022e3ebc3778871104a163c5878af91d22224c1b59007048604bca478b4c8b1f163c08b8faf0dde21c414288251282172c50e8b1114a7127c4e54a1d8b1e045c7d786ef10e20a1441285e71282172c43c8b51093e272c58e89078c8a241a4e5c8730f6221c47c68f2492830d7458c8b6914b623de74882791125163e08b8faf0dde21c414288250bce1eec5c88b93014225042e586ef10e621f43f18871231621e44228b5111ee15042588eb10c2219a435c833d06c6112442d83a7237e163a4a0cb67136e2c4a47bcb7f160e27e458e4825904a2d7a142c28511eb099c467ca27293a35a4a474825a3161eec52e8b8316d605543a0c4b10af215dc90e859d0d8a10644678eb0850b179c08b8faf0dde21cc4248835050a26243a088251912323c6488c8b0b8a4f5c2588f39091a19a43d294210a82338c35c93fd22de0ac474348259f5e1bbc4c4882510fa1f8c4398849106a166447a80a10b9623dc54a8ca90a82080478d8eb091ef4f5c24688f714ca1014a108941151523de1008451067a1504a108fb70d7123d665e8cb527ae15042a8848d0a02158c8ee91f4904b3ebc37788731092) (q (ReplayFast.packedGroup 6 0x1843678f2296db106c61c8fdd16d932be65785990402395c5d64caf95ea30e457e4cad8d0a32862a0944f1dc9327e1b9841b2775279e20d8fdc8ccf16b44f0866713ce3cfa64ac5c31405324e161817d132132467cb8de48acb15941edcf2f099a0f6a645c52d0a01307e0838c1e990b29845788abd206629ca641c5b90b7a07e48324acfa69a11c2554cacf15523792640cb0918f716645fb4c778d7e0ca2623cb6709622dea607d1d3181d309e1338de90daa0e82610c6cf0ac5307e8878366982f4adca068b5709852ba69eb944915d12d1e5a38034982b4d649cd847088f711ec278856b16ae13ba036c06d0741303e6cb856297bf302c5ef8be9056e302e8ef94a50a012fa67b78367020e14025efd10f056d242e48591810b252e4e70c8b9320e52f566f58fb497a7170c306934f0bd52f462ef8b478ece2d1a5dac32f06cd04e6160813905792ece3328a710cbd208641086b49763333c0aa8d8a974f035c5c48ba58c8e3aaa5c9c4c920e92e460638290898b13149fc934b01b633425c4c0d7018a0d9a41bc8370d8e17aa5c2c5df168d2d4e0f0903896a3421c7bb864c968f13a43324b419ce641f40b88fee965f16646ca4b27971a16646cd4b259c563f92575c647130d2b9626490a895c3132c7f44adba12a132c8484acf9ea605cc0b88f3095772e042cc8d9295332aec54c84c9099a44aa55dd1291cee132c8934ab9898a12aa55bc4cd099643ca176ce371cca0bb472c4aab89f24d2c2554aa99c4a380254dc15510052a6673c84c71cf524d649a8b8a951b2a3471e4a9789560282548c9750141272e4e5916f09552a3e8b78974951b42e426590bc94e30cd41704a6f8cc2198c049899494cb08644e44a5d81c203a47714a5ba1d2439c2648e5a93fb4e5c24545718ae227f2529c621090928ee7188e33098e38ba4fec9fd1c8928769e793be93fb39042638e428ae315c426684cb218d15c62b890ce93e700e401b800693cb39742638e5e939f03a410649cb9eda13ea4dbd11f1ce6133488949759d0e25d4a338e6e931f032404049879ce6447c2659118930705546614977a5464e6c3814975a86a131c7344943812613ea49ac5991b3112962ae86d8828b12940a2934491ef527424f8fc691df3cf4378453fa84213bc8b6853e91232244a4748e38a820f5c2df4891a93a127c8978e7d00aa006ca4280ad019203ec277917a849f093c6904865887216da41dc6eb12e51f4e41a884927ae3fd4843478b8f9611c426b934d1baa4f423c4d2f111dd1cfe2cd87e509b50e969af83a521a519de2e08e108ceb090c17c462986721c0230cd2df1d85169612188868b1f06a41f5457da3462094748426ba91e127ca42826b003515e6995908726460c847f3452fa48e2c042cc8bee8a0727945bf444fa22a2c721bac59917310cae20d83eb034a4df2194cecf0d710a1606080cd06cd09e62d693d884e74134525424f8b322d2210fd3cd283508168b6819483ff523c51381cf828a05044484189a91e289c0a28141293a22420bcc6450449054ea52813f899239ca09cc32b052104c60b4939b03ce16fa08bc59914a104464358cfa80cf04c408b8faf0dde21e438e811100ce322464f8ca10142104c1f1841517520344651864508121b6c744818918f1019e0888131022e3ebc3778879108a113c1f18139027e019c0bc8c8b044612c40a98c9482f3045c7d786ef10f204c4088844f07c604e409f8067082a1c740e784b102a6044409c813f0b96045c7d786ef10f2211438e8131089e0f8c0338415039e12c43088eb10cee05e443987b1045209dc3c587d3237a19d41118bb5131e127c10f41cf97560344657864508121b6c744818918f505e66078223096230640a9c6450936130488c406787c63ebc377841502f2019c5d3922b191d019e2e58faf0dde21e442281ff0962184403387f910e61ec44388eb10cea19dc11482770f161e248de87d3040a25fc54a8baf043e1234844914109a203b48fd81cf02a605a47f4421f9d6212c43778871231621cc3d88f8d2526466c2bb8d7720320d0c38d42058812087a0ffcca924562eaa0bcc5cb10f221144398835181e24dc49a8c13171e12c475893bf0812171c123824f0c2219dc60482770f0e1c342a7837510cd04fe08889888273044422783e30262045c7d78cc5182a2a5c6488cab027204fc5d88179198e191420486db1d1232040c4c2e30a0505e64c1835d0dde21f43f18871231621e438e88730f861ec48a48ddf068a14b40fd844911c647d41b69451196a48c42ba413f930e127c13185ff13fa3f242ea8145107504e620a8618822304c40888413027230bc68d8e91112626dc121812f291e345a09cc117026209e4088841307c63ebc3778139027e172c050818902f219142048e890db6307c74882911396090c0c041798b9621e438e8a5302f1062643887bb10e61f0c74d886514d105e65ca80d1189104fe7d786ef10e61ec45ef83ab24563a448c888251abd04e60bc8d64822309e409881171f5e1bbc43881110b1e104c1f185a50b9604e42588f390cd204fc0c486450d6a503488c41898b961bbc43c884514a60ca209fc58f0b963ebc79c84b10dde0f8c438813f0b963ebc37788711e4a152c2a489b713962ad4696908902aa3fa40c48168827f19a48c587bb14f205544ba921c8273) (ReplayFast.packedGroup 6 0x1bac1bb828113ce1222140c1a90f82099c121823700da0ddc375840b16360284323876b0ff60b34140848d073e303a166cb8d1a22366c16689e0850317c441a885d107a1f8c7ea8c81050223823fdcd07170236846c98d8102fe12c482147c1835201b411b907114bd157e8ef8f6f00a60adc5c880ac80db23d411b840b00da096c323855f0f823d5433385ad0aa227ac3e594890ac613c44e591f48abf01b412d88f5046e102c323855f0f820e7c2264153a232444c0a98f56889b365c1be844c8f830304066938b2401157e062938b174d1136830816924850a061a28c8080db23d411b806d02921134323840b0ac2302c2af828102710e6625185fe846f10441cc82368f7b05cc6ef478b97d2476c5184237846e0e6c1cb88cf01420f740d4840b1942150465686690d221a3c8ad87bd0b5a30549a291f508e2123499a81e510ae2a6c3e0880313061e2c5ef47c198062fb45cf8bfe8f7b1a3c334854120c2028440a853f27da1234250855b1c4202b477383630dee1b642e08a9b0f822f7c3e985e90f7a20cc64992170b3232e43fd8d7895372b9c5768ad50ff62ba211bc40b046e199c2d685510f9652244e5916523e9272e3f786a120d108de2058c17119e191c05083dd0352205454d8b2719020d146608561029208dc1578c85139508de1a2823721fe43e4a5284c7220533067b982af192232162a185b9004e31ee97687049537102c0d483dd119e028454d88159a7a2af464b8d411a56336c69a86e50b860554258837310292a6e54d8dab1b1634445788da7199e366c2e18c390dce0dcc8eb4a9b825e191c54d82af1712215c0b48aa920a12a6e0978c170c8e028466086cf0ab625dc6578b1b198e477c28084ff190a14b42dc87030dfe106470b900318f62a6a663c64701420aec2558aa90c52150c6428cc5804202b2660c12f0d0232041a2823723be4e1c8b38f0b1fc641b4176c1d302da11ba11bc2bb228a0d1417680bb21fe132c11b910295d72bac0504cbf89622f4a518c68514621d1a65ccd0b170e365484e8cc886f7341c20d8cc28303149437f406d874201b4368837b0c52191c0c0462985222b343144caf8b7641ba64ac41b178d260e4c18d8099272ccc5b78c3916892a6e5998b0915362dba5f4d15b23721c023e0cb8104021f025efcda91b122e7e3fd94488f83364c5c08d070f82330a5a5c1e90e052d1e5578af114e62a7455e949f15dd2cc65498abc96470b848bf869b0e012c6e0ce81ef03e21c0a549caaf08362a720d4c411035128c696586fe86a339f40298237015a13e40648e3a835323d40d44289807613820d4c1a905120d44341c683278e43323ecc53d09f10a260d487d916460a24479d3c908260ddc3758d47295223cc7678283097614bc14b93308a5f05240a1852e9433351c4e448f38dd635d48c1943091571afc33046b58d720a6c35a47f5932a2d1a144c1a90fb21bac7038685277a1d1c22082890a7a2082144c28903511f66205806703521a143ec854110411f660d4840b00ce0a263428b23080a3d3c1d084130292050c53788ab05121f647b786b327d51f6635c94a5056d1d7e51892f28c7b1bac21f828707a10996275939e835306a41bb8b2304ca1bb414583510bb250c22afcc0b17d20b02297ca190bc600d436c855f23a5140e04c87d90e75099620281a90dd6104c1bb840b0c7a2a4c121825b04ca1224479914d0db217043af88fb0a0614bc37a44898aa2314c3fa8489285d1fd69788c53268a460c3fa4a9383521bac59183770c7a4cc4549802b005a178c2524a93964606a452fd33102860524375841306ee28644f582831ae9286624c848704f9279e209866693c305fc821463d8c7a279c121841313c223ce3c48f2711e6166450c49e1881606a431e89e70486099412d8b2308261bac1bb89e1229a050c36c85c10ebe23ec28186471a8e06747be903b035a1bd49238b008c7b279c13281a9082618f24f3c1a91646104c1bb93310292050c4f08091012619942e087890dea21cc41a85e9091a474a4f0c6eb132a1b64a18828322990f1e1e38ff71c291ff62e1860e8c7b18f42db8d470b5a20ec21f931f211918f637583771a8e16b441d92f113c242348cb84cf04b646720d4c4050826102c03381a9049f1ba434985d927b23fe43fe85b30c7a110c8b78333258906a620580670cce3ebc549840b16463ebc379887300ce199c4f3812f15f639241cf8b311fd6093c52f8c8d16962acc58d815503523e7a598c0670cce279c7d786f310fa1f8c43887bb17be324c64a8b9f23262cc264accaf04e5324e20d83ad089209bc19e864705712f7e3338af7173e33f45a1c59916852e7e43c871d248e3fcc36686690cc215844558bde8ffb1a4c37489130ffa1c025b6c3eb1926451a591c40b07ba019c656840508160f7403384130736199c5278faf13ce2a4e47d86f310e21eec43987c3136626fc5cf858f8b1e395a4f3c9e71f5e3fac1278fab10e6297c6978c8d0b8601848298a0294bf16642a58b4f192a2c8a527c6e90d264c2c8b78f1e93cf3ebc379887d0fc6279c57b8a4f0b3233f46ef82011549293e5a18cbf167d279e7d78b6d04e6293c2cc8add13ce2a4a527ca5f13ce293a5b6cfaf0de621f43f188710f7632bc5b685990402377c72b8cb896db21c43dd8faf16da2cc45968cbfa48e)))) (q (q (ReplayFast.packedGroup 6 0x14b407d86a70cd247146c386630b6a0e82210c2d507ae1b840c183750de221f43f188790e3a019c5878b1d11a623443338b15080e2c4c579854b1fba3fcc8a48ddf0832108421186690a1603c438291cd0b3a1f0216ac18307ae019c16a86e10de221cc3e186670b32308c2c78c3285ab0f5c37083750306019c5878b1d161a1bc420d88731fba1f0c5798b6d06520b521ebc3d72456189c336873f080e16645d6466d880e2bd2313c3d70306189c336873f0b3231f4194865719691cfe0c1866700cd19b60c18b210652195c59646278306105a1ebc18300ce199c833437586ea101c0c1806706ea238c1eb8541246a4e4c9db461f8a9649e22eec5c31d611246697865719a911769e4854109d645e427e8057014a0c3418386b91322189c0c986be86eb060c03385e50d06105c34285410d723b9414d8147277a0284260882119420d8c159835310b625d427284f5094204c42f88fb30ac2156c0f38ded0bba20521aac5e50141060e0368182846f25749914183881a100c0c183550b8a08dc370836b28721bc211bc18306aa225c915864908ba2eac2cc86df291a2eb41ba848d046d0dd62a086ef10e625dc3e9418388060d547dd86f110e6212499588790e3a179432480a11ea2123c2e291570092123444b84910c3e16641ba8237089e308c5cc8c4d129619b41648a03048e4c8c2a78182846f15442d6934526de4f947d8823686eb0dd4a108c231732135c88b461f909217145868af316260b24501854b0c9e4c8c288873e89232c2c6048b8f0b320b2460893230b5a22a222fc6690fa5117657a8e1f16410dd62a0861f12690d56206835508ba48ac33384030bca2bdc4438657149e1e142cc8bf086ab0d541d5866708be0dd4579445f88061bd4439866717a2293c7dd844f106a0b542cc8c231822252c4a78c4d18b60dcc03085c31e4e219c123854f0b86179405084c10c8e171c2588eb109224464338870f08be118422990ff212244b40ea812a85ab2c345858b1516322c4c1b982d486ab0d542018897047211764c486e10dde21cc3d889f912b10d561d58403112e08e62a08239276e084422e8db084733b9c2a08685276e3d342d8823906aa037230fc61f23e925de3348ee892b33e1458249358a8235749e482390d72216c2719184870b0e142ee48f588823b3a21bcd470dd60e5c37f93f30b6210da479c6eb0d260a2c05948e18dd643b2448c6eb1a8e1a149de88909183176486948919c0e37e437f426785b6099a31ec5c300c250dc79243cf885e1bac9ea88570e960f7c34d82870c7a0f3a42bc3df051642b4614485586c2190ca0545dd8bc2329a146c5dd0519071e62981c6902b41848f3462f828218ba2a2c54516b514ae064852a8c170cbc305480381e248fa20fc403083d1fee2b1805f19c91f060aa84888e2b0c6c38a47ab90aa36e23d1c6ff260616fa3c6c0e723311e2e1418ca68ed7152c94b41cf8da6073c2b1428d87020a3231ec3df0d9a1b54217863d124915d690381550ae91d7634293008e831234899461f842229922f8c4fd0b7e13942d980dc8bdf48ec96643498632111c1a4455fa20a44242658e668a7f4bfc91c934c8a5f4f143128a9689131b7c4ac444d889a1b6223dcb2305cd119637580d708822492226c2412299104ea43839687bb16e4832843f0e050f5692283d887a34d2c9fc86628167176405943af89ca03721d0c2dd01b90e6e11992ee872f1a6c34c80dc85d34ecc174437d886248ca1bdc6e106e60eba194c26700cd0b562a5901a859b4cdc4484237a69a119411b42cb8d0a4b4c32f86cd0f150a0686e8f7d1fde43047398a0b221508de06b80d9086637020d4c11b21e901b6202823705020ddc036828b1e2e104c97f8e7f03520a04209840b00da1bb41bb823705160f4478b81f311821044a1890f5111a1b4c2e085d917ba00a400f93310ac6090c246847b0dda0a2c1e88f1703e618f434e90cd25b2050c07c80951e86477ca50861f201e3f5416682cb0bde20f43d190d519010b2e5c08da705962ffa166cda5180a36b41a2900885970b2c5734281882601b42088a4f0dd2102c7e78c7103523f545938c81068a24d480782c90fb641fa133c693288e244c7fc82d52595096e9308c38846f104c1cb83dd00da102c638806d07ba1ba42058fcf073608dc20583dd00da1ba4657869d0822293c24288f5014206a45a3897720c213bc27f84f923be14b42dc87cd27b21064334825b17ae34f464b8cdb0f1a350a12dc25b171a2ec41008bd484b7400c640423787ba01b43748b1b0822293c4bb840b08fa158423d855b1ee2479c04680cb09fa16e43d541499cc22adc4f24143a0ca13f2036c4050826104403641318d0a4ef429e832880db052411b81310dd601b412d837702860e7c87a88cf050614ba12dc3770c7a1bac34293bd0e8e110429e86b5111a0f520a4c131046e01b461393310a8223cc3428820826301b411b854102624f2413381a9081602840a491e10b5a0f848fa84710f961fbc74f81e520d24cd497d8ded09ae3b3c22186690a020e8407e848d04862a6c592825b143a2f7a12dc37b1a790526205825b073e05242b087a5050200cc2af42818a7e1e943428f6f0eba02b212dd3c90a82102c1be8c0f0742096c410844d0d0a031423d885a84cf099c3a0406d88221f04133825b00da) (q (ReplayFast.packedGroup 6 0x39d4265911a93c3192426e49dfa90e0d7a4eec42f081a0f7c201835f005600a404980cb02ca46845d949d98c8e3df23ebc3270a2e1f5c80c441d9ade01b4624841d19ce0db44ec82431c1927666b780a100da312420e8ce706da37cc6b386dd23e5107620e840916c115f62e98a268947128c13f8fd2883b10742be46318d821bc220ec3551ac2127c20e84191ade16646ac9345025e224c2db8ca2883b0d546b081a30c62127c14a841c8c630d546b081a3059a04bc318423b847648ba318cd6f0d822b248d2863119ce100c68e46e59ba21b622bec06d1891087e5b689df043e344c2be835f193119c61ef89e08afb35445ad8d4b0dca0dac1aa857d1a91151e1649139245d087e33883551a92277c2a3821f088a019c6a84671843e35345ad8d4b1a9e19c45ec834523f23542338cb5b1a9619c43dc887d234e3542338c671080e3372338c3551a92098c17bd1e5245d087e5c88d4f16b6352c6a8821f0dba1bc443c871d1fe62e7c5ec421f86aa35245ad8d4b13ba2764334930105862e446a786730ce22e7c5ec8d51068a1b74378871b253a21cc43e879d0fc60bdc6ef80e3043d2e7e1aa8d490ba6520a5c8c3551a922e3e3228dfe971313c496a49ed93f227b25b6c06d187d2d6e5ad80a08c73121431c4b5b9306354464c806d1be648dc61f4b5388721c025a7c69d1a8e45dc06e43b5876a0f8a5a3cdbb1dfe132c78149f393e601ea31ad219155d0c5e18b8e5485fb0bf459686ed0c691d8e44387628c6b0bf459686350da62d1c8e98c730ac52d1e24682fd165a18d42e0945c8c6b190c145868b0c692cb61ba806685fb19b409c40a785fa15040538b2c85fb102411882e105fa43f434486b6965b1914593c23100da09b2591c24d1645117e2a0845f0d712c963538ff70c992c8e0368c1a964329cc1648aae961f031c0628442961b18749cb48838a0a220a4fdc4c713f50fee1fd9368802b1d3c3f6856d0a26005412b4b0b807a01eca3280e920a92c162dd933b0b252c0e34980b295ef3c3c6df84c91e192bd646884c095d33c3c6df84cb1e212ade03180691cd51486256814b218a148254dd2b7272e1bfa54bd46b02e213247f44a8f870646222edd0fd0bb52996a308a7290cf1b3c4334a5f805e007c1364a31a172144c85f4a17825a0e1a505c08100ee312a4fec6d31bde453240ec81d062127be6a391770d3a41949f480dc829331940a445478dd6351ca548e0701ba3b3c2a38f1893d74d2ca06908909f1279e1ee91f493cb1bbc43c871d078d015602a8f4293c319144e5ce0706c210bc9ea8e850d79260e32085d109363e4a4bbcbd1006a35ac251827e92bb17cc0e7495984da01747ac494b8a824fb20d4c6ed035124d63498f1e82130294084453d8a7a37f427d48d1895a3aba455c7cf230605921d7c381075d16ae2d584e32119216e06484e50a76216a119c381050608cc9d991589153093465f4897849a402a433c6d30dae50c2410c0c70cce028c27581428f2b0934904466d8dda0a2c33646bfa14a429c2658a3a88431bac21043cf8a7a03746fe885a875f09643ca42dd91561afc16e83af0cbd0d7e3a5842f1586351c1af8a19079e03723e0c42f0b6d1e5e02c826c8f17139466843d38dd610e41e947858a8e028c83c41a983523c5a3bfc5b70b5a10fc1ee926e8e7f0dfc3c5466d8c864d9226fcd711bb645f219bc33709bd0f766a386eb07b9198e220853c8c7b12640a384e913f9189e34293b70e8e1bfc0fb853c8be3473ca4480dc884310e43bf42cb8122416a09cc0fb082a04e42a0813906ea019c07d85e50595083e107821508410b2e03683e327924edc050868d06a60d8c15982ed08120b2c27284f5134e17c2262c49909d213e2210c1c909fa024c2728c76814f029c6f8413981f6105407d840906ea019c07d85e50142293c09c42ed951e13e209cc06d07c6179432381390b7a08542048f6501022f4421041398c8e01b41f1907d034610245e884c505da04e478980e3092207347be939126b20d947f744918ac2054a09ccbd100da0f8c04680a727fa13cc15e813885db1314323907d1e9a12447ab816927fa15847f78f1305da3df215ec26d04624a820c1c55113de13ac4788a39142e06344ca945b0dee3de209cc647058204e415e84911712041c2f0818324e117be73985ef1e25163e2a894888923191c210c4c5130d0fc63238aaa87af45341c34375881e03ea0c0c459030103ce0798b531f3d03ce0ec81dd1fd903ae07980eb1cdd0ca60a3866105be00d216ac2b700ee4ff427f42738cae30020c1c39728f503ee036818300ce0dd41eb82d5065203ec449922b026e101c3338272874341842a88681032d03ee1b586e10de248ac4398879106a1c742038b0701f62bfc57e854b10ce170c5818693287e0fc47fc40fb89d603ec4e9848d28922c0a194c3a105aa0f5c370818300ce1bc44498873026e1f0c333832906560eb62cc8aa4865348ac0c18599179a0ca424843a185aa060c91580670c920f5c37086f110e60e843d88871082e0ca41d6863d167d0eb637086f110e21eec43987c31126106c1d6914706f64df438d822702da03bc3cb877710fd0e860c18af9166a0ca432b8b4e85ab0f5c370818306ea1bc443e87e300ce0b542108667089e166461984071732377c1008a7e81f713ac8bc93d323a6) (ReplayFast.packedGroup 6 0x430c0af90b101fe38f4081904f00d2071c3ab90bd018a0c1425c8881101614e6394888c8973057c8588103209e03fc71e8757217a14240e380df0ce60d6c0e380c523ee1ca425c8ec50c523f2a182d04f010a1d5c85e8509038e037c144c02524e5057e04280690eae42f428481c701be0c6c352942510062024403904f0e6620c40af915f01fa078485a90211c7a3f2c01b875a80ff002c85c8069217e071c3ab90bd01f203dc858904f00fe42ec045828921860c6c3528802851303d471e8757217a42fc0e38305051242da182c509282d0a2685d808b01ee413c0eb80f9216203d471e80690eae42f40e380c9018e0a2485783151372200c30186a30d424ad4050428980ae42ec07b904f01f242c407a8e3d0eae42f429c8289060a4a6c59342899c7a0a2484b453988e6022c0348757217a14240e380df0192031406387250e5e1fb4191881124be12d485a85390c0615b435186a11f961be432c87ce80ff01fc3978811038e1d5c85e85090f1901fe07a8e3d0eae186c85e400b8eae42f485f8509001601fc85d85fd1dea03d471e895b10161ca430dc4f50c3517f685f8757217a14242fe873b1022256a2fed0bf001601fc85d8481018217f471e80ff01fa42c4827831b062a430c857865b22ea25e444790971ebe0484118902e8c6f1ca47604623834e408203fc757217a14240e380c512b6202c40487290ffe1ccc03f90b101f2040c07f8ef5209e38f444786371d8901fe3ab90bd06320c5485a90af00fe3bd44428623216d221611789170af616140d188852041188e064931680ff071c07a80f71c7a413c03f807917c63a8c7af461b8c4642da005c757217a42fc284800b1dea03d407b895b1c7a018c8278757217a14240e380df100e186c8af8be3147f22fc810495b838e1d5c85e878d81be14ca30dc0631016201c3948025000601ea005c757217a42fc28481c70016413c07e80711c79185671e85fd806e1d5c85e8509038e372a005c0850eae42f485f8509038e031c2fe87e5004a018c000800b1c7a03fc858916f21761e3426e82eb05e60bbc3249097265a42ba2fec1c70eae42f406f9272838f43040e38b0d038e032486185fd262e42da2fec757217a142c06f84cd1c7a03fc07a90b11dea1a9484084ce838f1d5c85e80df151a42e407f80f501fa01a428384c721623bd482790b7218202142678733038e430c18d85fd2481071e07f90b100d21d5c85e850701fa413c07a8ef5010a133c3988323216a256c07f90b101ea3bd43ab90bd01fa413c267873b1022141c06f81d70a6e1a8c0e344cf92f20ab484b41c78eae42f42838069147e42ec07a8ef5010a03f482780ff2162037c156909700820bcc0e387310135071e3ab80df064620c485a8315215e196c26787490c3618540e34a3f81ea3bd404280fd209e03fc8588757217a141c03480df0192031c23982ad212e01044bc82f30e6247c43f28323062a137485a90af0c921a843a4855b2789251e0d181a7204204744a3495b8dfa42fa497c6fd216922e65f181731d323d7a446cec517c618a60b986288eb7048c3ad47c587fa42ba3adc09b01320bbc0d193a1215d1d5e06280c70182419231bcbe30c5322347af45fd83a2074c2f9d0210baf22fc7e545598ac23d7a28ed04f1c7a2f8c0b991c91ebd13b6276935085ab0bd445c879e831b06342ac8a38825b3a7c3f78ded251604b20b1d07916ae4fb20a6c2632002103420394830be617542e986cd029a1bfc4b985b928f10536a4185d30be601b42ea81630bae1b3436a8263029a18a41f18fcf1cfa3ffc18680a505a9119674f85bd0b764bec31b414d84c617f4a4185d30be6058ca4791d30bae1b5423283dd111a1404714830d08ca10e421f851d029a1a84292851f09f1147616581f7087210fc87b8311014a147406e852309f1194620986a08b6f019c6a18ccd0836343a11bc651170e16dc68582371a8216646ca8d8500da21946378aed0eb63322328c5b70812342a2dbc757082a2e1c11b8d410b6e332420d806d125e31ba2dbc7c5170e16dc20c806d0ca231ba497c7b315d916de3e28b870b6e2cba3e2c4150eaf01b463782371a82300c3ab8da12126489c3da87b10e3a1f743e28dab068a39442248cc908324fcc3348ff28f8b01b463787571b42424c91387af242e300c3e2895b1b520b244978e1b2559256e3e28e070dd60f94342874719a21bfc220852302611f160368c6f0eae368484992270f5e485c3da8839180608dc6a08cc9228e379c1618da925e617042f5475787ca01b411b87571b5605e420b4757846e300c03683e5082e08dc6a08345093e01b46378a3f039e289c12192270f6a1e8438e82fb2292025464542658aa20992328c6510f5e48bc09b8aec8ca3485c952817d02fe39fc6ca4237881a1d5c6d4806d0ca236846018b61199231bc6c287c51b2a08dc2018d0a8f8b1b9c2a590228eaf103c5c38757165d19463288d95081e2db2328c6510eaf103c333465180da31bc2078b8718062d846648da90806342c1648d85059a2bb4665893b09ae1ed43d788470f7619443ab895a846f300c1648c6f06d615442e290931eba1f144258237240d2db62cc8b86925f300c1648c6f212624ba5b0ca3f06bd2d6e07491cc966f11b43d490410131147628e8b3695931b4c36a812c804300849f844cba242))) (q (ReplayFast.packedGroup 6 0xdc02083a3078a0dfc1c083770ac242dc03f809d217228c40128a3f006e42fc0eb80e9034e2cdc00b90ba804b035c3e74017a16a00dc85f8063004a025c8578fc1002d025e04282e10b520bac8618097064e47f204ec8bf2042069c59b916f217501fe2b090b7006e01cc7d684cd22de42f48ae88bf217612b481081a3166d010603981fb02e63d7c7248be2804b0c14235927d0969002e03981fb02be05cc7af8be301d2018c1178e4903da408404381f3216a035c029808d217e075c08d83a306fe0e041bb90c5029611a40d1890b0ac2002c8578fc107ce005c67585852176120485c8a311f5a1c6200bc3e7010e167c0c2400b9c9e0b82000c0c1018a002c3688129209e000477a80f51c7a00940d1801702e614747af837700a6148200bc0011dea03d471e806301f242c400b90bf0252413c0eb8757217a03fc284800b038e037c062807f215e0104175924f06921c94395872f216a1ddc40883fb041a2204810834122bd01fe03181d70a122884394924e8083000477a80f51c7a018c07c90b1002e42fc094904f03ae1d5c85e850900161b5436886d701be031c11e82e11d260fe481090b5010e111c8e540258002074c77a4001802e42fc094904f0eae42f428481c701be02142998809100e2034399877700fe095404c8001008200dc01290971c7a0a94858833f013901fe0b58f5f0252413c07f80c50346069c03f416b8eae42f400b90bf0252413c28481c701be00fc0d79049013104a606280c7019249740b540ff802e002c36b857b0b2603fc0d18757217a005c85f8509001603140949155033242d41ff837f03c642bc1448ef501ea03e407b8e3d2162413c79684470eee14744e74289801603fc0d18129018a06641ff90af0112455485a8fc1002e42fc0f182891c7a03f482781af06f23d7a144c757217a005c85f8509038e00dca83420b824a230a07fc0ff209e074c0b5cef5002e0a2485f40ff83a63bd43ab90bd002e42fc284800b038e037c06281d701fe42d40b58fcb041642dc19185a310521d4c6da85588647005c85f80c90ada4c5c85c420ba092245a07fc017217e075c3ab90bd03f6002c06f80c50416082412a8447216203fc117cbe3024a0592105c017217e1d5c85e8509038e037c3bc41d38eae42f400b90bf0a12002c06f80c501ea03e407b8e3d2162413c03181d302d642d4223831904aa1dc48af8a3e82d704941e2816a83a703dc82780f501be3f2c5f1887f0eea1ca431140178016071c3ab80df0b76413c0e98017216e082c71e86bb16161cac3bb8209002e42dc0e387570b76082c35d8e3d16161cbc408872b0eee002c82781d3217a037c1178ef501f242c4a12820d0a6a430a117c017216e071c3ab85bb04161aec71e8b0b0e4a1f941ad904f001642f406281a70646408485d8129033615ec117420b86b616ec827800b018a03d477a820b034e06bc8108f5f294e0de6026837886b7068c00b90b70eae42f41ad8e3d0d76239c0518ef486b7068c105c017216e002c2dd904f03a6071c3ab90bd01be03fc07a90b11dea245c39b873b0eee2044a1290c30dfa42d4223820a802f002c2dd904f03a6071c3ab90bd01be005c71e80ff01ea42c477a808525f242e4034850706b612742b08f5f039a00fc31480970e6214e441884b9216912762dd904f002e38f407a8ef506b603fc00581c7093a1c4c7e585fd14a91276858904f216a119c934435b835e15620e9c1d503a642d43898fca864706bc267412b90ee408200bc5bb209e12747e581d300e61aec031800b0eae42f406f92f92172141c1ad80f92162186c3948a21215e08f4095808b010e42ec8108129002d04ae03985bb209e4be485c835b01f242c4031849d1f96074c3ab90bd0a0e1aec30d8729025601cc2dd904f25f242e41ad80f921621d5c85e85070d76018c19187250c45127603986bb00c616ec827800b038e1d5c85e80df018a1c4c092816b216a0e0424e8f5f00724be403d90b90e4a141c1ad80f9002e42c485d808b0645127600580c5024a05ac0e380c100b6431424e80a08d7716ec00586d50da203143e78be28c53002c36a86d10dae031c17582ef1d2642ba311ce3d0c37071c92744b9863612e22fec61501fa17f482746159c7a05bc2ac45fd82da156229ac447125d133e4a38f5e80ff1e04810400b801601fc85c85351dea17f43ab90bd01fe42c40e3861521861a94a12841d10121aec39984ce8c2b01a43ab90bd0a0e24bc07e904f01fe42c404283230e62133c86045fd8a6a3bd403f90b91c7a1d5c85e8507038e037c9598ec086b73bd471e8757217a141c1ad45358016071c07a80f71c7a413c0af924f0eae42f403f90b90a0e071c06f87250e5e204429a800b00fe03dc82780f921621d5c85e90b90a0e01a40e386a5218624bc29cc419088e0c8c23389b4825704ac85a84b98dfa430a0afd04f117238f203fc0c90016430452992b6801742fc00590b900fe3bd40af904f051303f430a415f810a01a43ab90bd0a12071c06f828902be1d5c85e8509038e12e471e80ff21620c6418a90b5215e256c405880923ee1ffc3998539217611cc98987a909b615b4810857b1f960ff40d0453981be031c32d8979212e08c499685a905d60ff4311809c89731d5c85e850906b7071c06f835b00e607ec0e380c50a710c162b090b682bf) (q (ReplayFast.packedGroup 6 0x57c0498009000202ac20481a7062603740fb90b5064e3f04861865b22b5069e283806901e247320cfc1c30002059c2c688c721c2007c0ccc4070159059e27990bd02be42dc263850701c2413c07880371ebe002485f816703ae082429981a5101640848fb804f1dad05a627990bd02be42dc263850701c2413c07880371ebe002429184e3217e059c0eb82090a66068c0d28807204200547098fca82cf05ac3b881670012057c85b87750e52519471e91f7217e038482780371dae013c00a8025804a3f2a0b3c15f216e131c0b540e181c23bd427990bd02d600240af90b702ce38f4a32872f10221c943f6872901da018c000833103323f2c09481e702d24084043819f03ba076c85f90b5087e11620cfc50702be42dc049800123f60c4c06e8525218619cc4fd419980fa00240af90b702ce38f4a3287250e9e095c095407d806e3d7c085810d00f9059e070804b9dea0004025808081c300dc7af80e1204206ac2de80c481c3021401b8f5f001204a47e5810d0b7642fc0f0816723d20c4c8b790b9146215b43f880e101ca38f40c2d0b1056643020b3c1291f9616ec85f80371ebe04340af90b7001242f40b3816ba2de42e20b3c4c70a0e095c2b687590fee4b0a0afc0371ebe002427a8ef522de42e427890bd018a039c0d781ab209e408494c8e3d151a27cc39281291f960054095c5bb217d04a609188c281ff00dc7af81e703da04ac82740e3a8e601ea062c0ff018a038a07fce3d006e3d7c85e80e7007e002495740e3a17a00dc7af803f001242dc48b87350e9a04f401b8f5f021a043c2f940c5800201da04ec0371ebe06bc01f80091f96043492d80371ebe1cd44474097806e3d7c6da94710ea101c627980711dea1cd439b8733010a038c3a98777013a40849b08096813b002475340978b7242e403480371ebe002400090bf1462075c027924121f60c4c7e581ed23d501fe01b80791ebd01c601b8f5f09e6223c77a404f8ada175a021c001012245ac85f80371ebe00244af851f209e3a8407781d7204206942c282090ee63aea020d46524ae220a01dc04d00da052a01bc30500e2000492a8e3d00763bd401b80e10012010485e85bd0b72413c85f81d7009e42ec287846d00fe408404e89cf0086025c4004043888a047485d804309b613742bd819f0f0207bc85a84472162009c1fb8f44813b00243ba80978e524b3203fc1a7166d01c603890bb009f45bc027407180fe42f400092551c7a1414038407f85d6000402192551c7a00ec77a8037009e00242de85b9209e42fc0eb8dc9080e069c810916f22ba0474241882e8077000402192551c7a00241fa807f212e00ec04b90bd0b7a16e4279904f217e42ec186830701d2075c287808b216242bc18a9248812f013c296856118c901fe0008043061e0fd2038c0710609013e00092551c7a42e403f90bd151a141c0768533009e202a03fc3050b7a413c2dc90bf0002495471e80e921720024264803d00f61c9400a8fcb023639246a3816480e30024a8094648087010c0e58ef48087010c182406ba1860c6c8584043808603840718e3d241a413a021c00100e23f2c92a80430346002471e88e7217a16f403540718086068c00480010236491485f92551c7a239c85e85bd209e075c95e406ba09e4aec43f404f9c7a002493240418082002400092551c7a00f4a3287270fce0d5424b40418002133492a8e3c80170d7c0b44009801242f400580178b7a413a004c0010082002c8278009009e086a004c00927fa005c85c800b209e079c7e581eb217e15b42968a8d043d013e02080090016413c0008211009e38f403591dd1e863d7c00f816f02ca3f2a035c0010016413c020821123d9013e8f691de80830024005904f038a3d7c0208e3d0072005c2968a8d250242e2020d3fd0011005e00493fd0a5a38f4632800b209e15847af816f1f96079c105816910ce422411a90c08013010485b80091f961854020806b216d002602090b7009e01ac71e80090a5a2a34005904f002e3bd2035c00b2532413a00bc1e702ca00a400b80708013002c827920f1ebe3bd445f90210356079c0b2810b008242dc97c916f217e002485d404f808242dc005904f2532010485b82bf1c7a01ac77a800b209e15847af816f1f96013c85c850700e1013e23c820b0ab6013a035c52d0016413c0008f0900ee38f454684790ab615847af816f1f96082c02740419dea039c0008041098e133485c8e3d21820ab404082b3212e008c85882f312f208ac39c90c30f5a0c6c1a540419dea1234296804100d6250c71e80430016413c00b8dca80d7010471e90b11dea18dc39a8801101621444bc942505d60bbc84b90c3215e08c474a833505c642ec32494fe809f08d426040419dea0104011804f212e01ac860407d91863f2a035c043056642c44bc87350e761fa44089425218608ac03590b8802f142c28490c319b242fa005c00b1f9605b400b8f5e80830004040400b917e002c71e8017004b0094093800100ee158a012cf5f000240840d2938b27fa425c77a90c1056642c48f790f12169005e0058e3d00024952005c1fb00e605cc5f18f5f0236002c00b816702ca06a406c84c2802f05cc7af80730ac242dc7d690b9007a03a400b872700f9005e3f3806a801701cc0fd815f217e05cc7af8be301d21b4436a800b1dea) (ReplayFast.packedGroup 6 0x105453c86f110f21c744398849075617147a880670dd6298c027866900ae194c1648b5314ed015e53c83ab00ce3d443788873109221e438e887d0fc6298c02786690f3a1234450889d1146135c288864b00ae2a1c7ee93391bbe452433780e703aa06cc8e640579c0e4fcc22087d8809f12342e28ff30c9a2a1c26b942080972dbc2588b62808b1b4c2fb856280831b74477860e80734a4473a403786da25ba012cc390e42379a00bc9a7002b16b44b9833b0e05002606581f1159200d2000c001001212f42418017006e158a004c017216e005471e800100e242ec004851b008242f200bc00108f212f47c890890002149c9ec4015802e0054827807125324ff427d4017802a005a000c039002a413c01281e7006e00044618029024e0494005812c80730054827802500e242ec01b8f5f0012068c0228e3d007201f409490210b7616f485f90bd151a07742c280ed2629011600a904f004a079c000938502c9009685c8015209e3f2c012856d0255009601280371ebe3f2c0868071217642e4239850d00d20054827808b008a1d443ff87331de213742bd8649009642fc2c29021009e068c0dd8ef5007e0264072809f0e1a42c4175821d058e3e8c857404f802a413c0f294e50335011603890bb21723f2c239850d004a00dc7af810d00d20054827808b0012056c12b815928d20e8c85f9021216a43041569097008a013c26e88010e1e0884857845726ad013e000808f22d601c43248f4508fe0ff437d82e8804b3f2c85c8071217600dc7af80091c7a00e40278057004a4c4a02bc015209e16f4546404f9f9642e42b690bf009700542dd904e804b1fcc3fb86170e5e02bc87d4015802a031477a802500c6013a012c04b002a42f407880712176143c0eb808b006e3d7c004802503624732012c015018a3bd403590b7009642f407880712176143c0eb800900f23f2c02b80251772430c18d8321216242bc04b81130d46068c29b90570411009600a80c51dea42e401293fd1519009603890bb08e61ca48fb8015217a03c401b8f5f0012030c01290d11c79015e00a80c51dea01ac85b8057011a012c85e80f103ae167403890bb006e3d7c00480010eea202c104820d22d2068c0d28341015a408485883010616048c70987ab280e164203cc015009642f407881d7006e3d7c0048079216201fc3518097218601ec3a987751b8901ee01b8f5f021a01ac85b804b001201ea04bc313002a031477a8001064e0c8485a90af060211541b3407f806e3d7c086806b216e00540628ef5009642f407880712176143c0eb80090a6e202c407880d0ea620b43bb8257041242e40d193172112044c294860321863d1433c4079806e3d7c086806b216e012c00a90bd01e201c485d850f03ae022c0048715218601e429b880b0ea601ee12b8bb9217101e601b8f5f021a01ac85b804b002a42f407881d700120d04860820d017a1dd485c875304ad01ae00a80c51dea42f403890bb00120104027d3fd1c79005601b8f5f00f242dc023804b00e242ec00480152042043c0d285850087010c09e40158096075c01b8f5f001211bc77a801501d203bc71e90b1061a013a00ac009006e3d7c02581d708de3bd40358fcb27fa005401b8f5f00f242dc02380712176012c28781d70b3a022c0048e3d00c62d6c8fd81a30e52384c03d85911f5a155c8ae406b802a00dc7af8079216e011c03890bb0096143c0eb808b0012000408683651b9a1fc40d18ef50ada42e48ae80310046120c0cc882e809f070c8ef40438ace3aea00ac0151c7a010c000802521721cf48ae4025809600dc027856d00490056039807900e200547d690c10a36130c30e862121864c2c2428327064242d43a490ae802b01e401b90b70096005485c906122b9005600480371ebe011c058807b0e4a0c4c03890bb0a1e000498480150c063f2c03f90b1012e01ac28f86b10ca20282035d0c30ce64304035841c812f01c485d81ed26a603fa021c0b1006e3d7c03c90b7008e01c485d800900863f2c04b8e3d013a42e47d680e2813b0c4c000851b22ba130c01692d9218242d430e83272185025e0218fcb030a01fe0008319062a0c6c85a90af218602449124043816e0c4c03890bb00f242dc23680371ebe011c025850f03ae022c004810d1b6a1c443a887ff00fe38f404b8ef5013a010c858409d843a01c485d82a5212e0884857830113c20b8a021c07121760c6418a831b216a42bc02190c280ff185c395807e80d71acc356806a80f3027403890bb0096143c0eb808b006e3d7c00487431c7a00e407480e1204207b403c857b0342492404780010626037428f90c3064e0c843e290b480f34b6c85c87431c7a00dc7af8071217601e439287e51de1038671e80371ebe01c485d8fb9009742fc070815f02ce03140258a8c82cf16e485f415fa17e057c24f80a0818b00dc7af81af0189027627b809d1de9057e85b80712176038485c850d006e3d7c00485b9217a03c402085331c7a2024399888f0095038629384bd090600dc97c856280e3057c77a80e1209e00dc7af81af00e203120afc16b01c2413c27990bd006e3d7c004819f2042021c0e881a5034e057c0b381690126000418980dd03ee42d41938fc10632430c858865b06023314171415f806e3d7c070904f033e40840d281d1010e059c0b484f3217a))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc31a40b78dea206c43988350bd2335c55a8c351f7e2d32026c01501da005402685d10dd20f84629404d8b5a0484036801504f2158407783e1029601342a880b70a5d03be00a80ed9236154405bc01504f21a7c2d687cd25e202dc9b740e78206041c8fa4017976e32545eb4015802e47d400a85ad116900ee602866b180d005601d86670076005c8fa85ad1dce14ec00a86cf26de039c38281ef07e64d32073c01723ea16b4773853b002a1b3c2c884f100da4bc41ee803b294a025c98280ff06720f8c02b82b6802b00543508972807700ec36781c126dd00ee00b91f5002a16b438192f1007602de0f790648077005c00a85ad0b2a00ec27587a2807716b47734017a5e216b405b803b042a06e49b785950d9e00540c08016807716b405b8121012e039c01d906f0d9e2c1201dc5ad01da1b3c2c8934b0d9a02dc073806d024200ec04b85bd07c6158420f8057144e2baa076c0b700da025c00a89731d3e158420f80710d41039e2d680b71a8e3af456740b7a5e216b405b86eb1d7a039c00b83e10aa2314c5828667059a460a073c0b701ce20ea05bc09701de44d42d6806d016e07a407689730d9e16449b78195161e0492076c0b701de07a403680970676107c22140b780da025c077913500ce4cdc97885ad0e061c1407686cf0cd21a3c348859126de37b48f489a709ae06549a5817d01fa03dc6e983e3082e0c4405c80a10486290c05b8a1d18d204dc57340efa66e03bc08285ad012e1c1438186cf26de0794978839700ce164422d935909ae19a403680a10c8e04a41f19444825308dc4c48ccf1962088c9058b50820b03bc2d687030d9e16449a5806d266e025c08280fd07c62baa077d33701de04a406380fd012e01b41f18ba4825307a404b92f10b5a04a40a8833b0a4a110c0c7821a825307a404b89730d9e4dbc092c1bd043503be04b85ad020603bc0768407272503b608185ad0e061c14367832f0b22149407640ef976a31ea076d2f10b5a37b40a88f40812f4bc42d6840327aa03b407782170422263404b8219182a423406e87030e0a116c348869b066a1b3c9b792fb2676007c10b9167059a191c230828081df03b420685ad024a03bc38241258b5a4f9420791f501da16b420192f124ce1b3c2c8936f024a035c9a687c8824b16b407692f11f62103c07fc5ad0cce3b9c35040efa7ca22b2076c0ed0a7647d2076c0d90806085c2d540e78b6a14943e540e3a47a31d2070cc6116f224ec65d409981322eda062d237144d030e04e820480d701b4031ca89009f018c0278a81080629dc2068a63093e103c52686f510e61f0c2cc8a7f0aa221a43e0936f0756484453a404f809e2a22031ca89009e2a0490180631512013c54080c31d3a127c53d86f510f21c7453c8a83236e0f1c1d5827f25aa031415382ad0556296a02bc5510b264d147ad8e62809f04e4451804f00ae29fc6a38821086d013e0358a830dda013c030c42f10ae4f5202bc8a30dd610dc06485430b32015c5268415098a018425e89351505018609c88a300c212340388a7f0b32293403ec07b086d01c69e98551268a01c451c404f951201ac541804f0d162a1c334807d0dbe29f203ec3ab0b8a01f4378848d10e621e4424871d164901ae1d580630cd601aa062c34504c6298a061c6f510f21c7420a88a32406127c112895d15060f1c2ff8fc9075609a400d814112ee35ac1948477098902f66b684b11b1102de03383ab0b6e486468740b1a36a3df2057c5b31c0e496204fc5150c1219ea04ec405083d02665918cc2812f0864108837d0d3a037203fc36108ce1af435b843306761be4080926a80fb3d441d5407993ba0eaa024c96300fa319c03c8049082a102409c8bd10306317c21b8c5511e6150c8d5854b00fd012603e8c67165a01e44b1804918be163c3bf404980fa319c59686eb075601e420a8ba1081230ac4b1840f012e19a4380843f0882106437f859d1876258436085b11892315481f8f51150e03742478a0f0a96204c024824701be0cfc244851500c9025e1c9884b10ea18c203fcc49091a1b043778871231621e43fc8873106a31541d18c6718da130432385c30962450475885ed1f3a15dc4cc852d064a1584076908b1f2d01f624f807900f61b0437788710f762a1c4b181cf144e46bc20a8ba118aa103c2048c3b185630e46248c190dd62d3c21b8c6d13d60eac25882ab05922fa486c407b8a8646aa03cc44f00f230ec03d8c670f8203ea03dc079187610345d0849f08060a549a28c2b19960eac37a82c909ae21cc3e188490b5a194c1f485cb18d901e658e80790402018a03cc079089e16b4542870280f3315436786eb183204e4633849f0ac62614543407180a604740df814a80d701c40358a4d0c92228c54485991d3a29fc03c8551080e103453e948d091a158c23289e680f301c4324806b149a166453f807910ca105a038c64900e101e63e08071965a2a22035c40f082a102453c8a6314ee0e4c424885d1fe6018e543806b0dd6228c0318e070c4e0eac03c868b1506172c334807080f3381c35c866327e501c65448a7d1d6229ea035c063151204e454086450975018e031806b151204e43228a8080d7018c1b08a890272019c540868d1712378a031c6eb1146351ca548ece80af16642048a4c809f019c375897314fe29f42cc86df149a) (ReplayFast.packedGroup 6 0x2244036893d034603ac07d806712e203144e241b38b3227020d4c59d146d067e4a7859911a5046646d8599133d03ae00a80eb035223fa075c0eb0f36485c0cf8409135d03ae20a893101d627540428089267229244838a33111204620d5d10720ee111c87541a78c123b6a07ac08301ba0e8c04380891d6a409c92e80f501f20eec1dc8858834b01b449e40eb881a24c40d28a45034e28cc043808b010a0224205840312ce26bca2887c70f42211c07582f90cee194a0d4c5991445069e0d28a45034e103449841a7834204620d2c119081a24c40428089080626bc44c87c70f42222451980eb0cea09fa0d0c0850112213a0cfc899023301b44b340eb810a0224444849f1465034e1268dfa80ff00544e0407780da30c2010c155193d002e2018361001615049db400b957e103c03f8645014251dc03b81190042190c1b084450d460864108800b033e16f42dd80eb081a109c7bd850915ea25d40698ae9010a0684189834d0f5a35dc5708df483430d841e7419f9ed63f6c0b78e5a8043067c321864506c2103420780210f2e0adc14883392451067e207835f0303007480f411980ee01fc321864506c21034233840f023200844378797056e2b341e483c3094904666eb81f325460f2c455407780ee4ff408c8743002a4fb208cd3fd0f4901de9fe949906c2036c06480d900ee14f203fc40d00fe04640cf818100560074a3b826d10a9067e0ac874311950606866807e823301fc1b094a128ee433203fc07f023210341b0842f0302272a03fd499033e51fc03f419fa7fa10340cf8361088a43bc78990dd1e921e9c39989792141067e0ae85da8333018c917811680b7016c0cb8862832b1afc51d84cd15c9063e15d83b7058106060468091011e17e479b890e81ef10bc1ef886c81bf018c11d8116817f01b4628404d881a10542088e9f009a026e46884bc809b058c704814d02c601344e9840d082a1fbc74f82eb0c8e16f427e830724ba02fc0b5404d829a066407b809b081a058c20a87ef1d3e0bac050804d0dd602fc8a2814506060bfc15c404d82c6105420687ef080e060402640bf8c921b3437586611d52051437c86f72232442c86e91231fde01a418f80890a26078c2b685a7104e20ac90280bf059e037c6f685f8809b10542088e9d081a005404981630fde3a7c2038b1b032a063c00f819f03d23fc48328443009a261c1c185610776285a0cfc5bb0e0506660498163082a10343f78e9f080e1b3c2a985550302063c0cac8e91bb9063e049881d24ba13cc0b541818cb616ec83440f7813618cc0b1409b881a058c07b865b013606040c7828b04cd063e71c8646830310340b1865b060e060417f82b7028a02cc0c2cca10c8d02ce37680b2830303f450582a100ee1b3c05987a50c8d03de04d80f727fa0acc18840f78b7a026c049840d082a1fbc0c0831101ee13d422c8185053e2a420c2c40d03020c4420a87ef1d3e49740f482b71d7205120c0c40d02c6105474f88e906b20ea4323409b82c60bac9418309060651fc15585bd1e0e0284324897515d21584521803f01361cd439887290f220a5c000822721b2393427090da82c7103420a81030b7a4a0c00a81628207105420687ef1d3e101c08181810b7611c20c1c4ab056225d20c0c5bd030210542068162830303dc20a840d0fde3a7c92e81eb030607a4186808d080e10440a68e9d097a4ff427782c1030a123427b81810ac2019c05080b91486063c32182370abe2cc42db813718d23b3462b418f85821f3432341858b7a13e20c1c415081a086c6a38144830310542038e9f0fde040c2088e9d0b7a16ec238816309de0294054830724ba13e494590c503d215842ad88150506358c12041039bda4cd40818fa082fb3a741a8416b8b662d2c7a6416993920374380832d0d71059e9df83aa82cb0c3c0e583f4828b01b41f14117955e01b40318aa30dbe05145538907155a045c37586f102ca294420a840f14ce491c54f4165802a0eb208bc015154a045c545840f00ce03162e980c4828b2abc0368015154a018c9158a67082a045a092c145083a04945638b8f0141051603580a1024a2b1c2e9814502bf090c513414595963a045658125158e489c1c78aa10d86100c2038ab101de29a2092c06b02be049420e817901410496050815f0c922b2c4578125081e10542048ab100ce27bc5348aa1107e2b12092c14511ee127c0928a2682bf29542cc80151581056e2f0873e82b319146a94151a93a09aa09ec04918e9004e34a801282571bac4ed41298a3e14aa092c2430c3104868a68395025e4cca083d227252e090c2e08a26820b12c484840ff8e8e3c8431340ef8de221cc43c879d0e3a03b68a183b31fe5029e053875c81cf277c1d540e58aa24d149e98869037e28e205bc0b7049a0d1417d80e5036a0e52072c7b10fba06cc6ef40b7849a1e7c3d091870fc21e4c1ca4047849a17141b682c9244e37ec46e87b50f5e011c3d08847242e222417a864f0ca64ab407281ab064e14440ed91fe812f0e4c4bd9100809b3a7c2de8ab8802b16b49788097002a1ba413c869d0f9a244c34f8669083201b402680ef07c2154423887cb268a314c99b93c50c4a3dc4050817d03de135c24684f109ea170406e91f507e6105c07381fb01fa32dc1218c9100da105c05b80b901da0eac9e88c6881db)) (q (ReplayFast.packedGroup 6 0x51c27485df0932122c1eb862b13d5001604187b100f2035420387c31132205c3ce8835018a1924043808b010a022400286c70d920dac02082df229a0034a47801b091a065c0378007071a17b47778ed31242284c32d83fd2672162477987d71dd901be04180c500820b7c00d808701160fdc27a8f3b071a4072006c083018a035402082df006a0dac00680b5010e022c0978141023a046c1ca80ad23ba477c7b780c7202a01bc707903102e2055a063c0c50cba289c08f86eb01f902b604180c505be00d408e8079088a021c042877d1db2196c32e81451dbe310c08f835d077e4d2c0d38ed480830dac36380c50106039c06380ad1d6a04744ca8035144e010407e40c7818a020c043808b011240ac332811d132902b6062808309ca13d413f80fd008200d40a0811d015a218420080c701e903f608980ea81cf0dac36380eb0106523c07380fd09ea006c0208113827225fa07ec08b0112426c1c68f6881cf02140448eeb071a001a020c0eb018a020c01783850bc20a34194826f06ba19a40204005880e1ec43ce80c501060e44097948f000a1b4c8a682df02b6031403c80eb010a022409c892126724bcc51640058f6201e41c8812f291e020c06a8407018a1114043808b0ac6001416f803501ce13d407e83f7102a051446083c1208a19640c240fd80f2021c045903719e60ff40c581130355039e043808501ce0fdc76c40e78106031416f80350f6201e41c8812f01aa111407388150efa19741e0814481cf020c06282df006a1ec406a808b010a0ff409180e70dd61b641ec865d053e3c72073c079088a0512002c7b1072204bc2b1840710e2039c20480c5010a022c0448f0109ca1ec403c8391025e158c04180d5262e065c2788eb51df600144ca8035033609040f781e505323bf477084471df1001604480851d6a384c75f899d1e0601e43d88391088a06440028ee1043603f45a38dbb02de0492002c089010a3bec3d88817010e022c91880050ada28dc45b4005810a02240028dbb056a3c12073c0c501d6020c043808b011213d427b902b0cca438c67985c10bb2265482f835d07a2062c09186dd21be477c7ec881f1ca615a400240d58dae0da41c8812f20c21a047d940d380da0562062c0c501d6034c705932a81a703ac03c844500ce021c045806d002a06cc50d88730f86205c0d28a0903523af2062c0c506ba06cc43988490f8601b4045808901a603540d240d381a603141ae81b310e621243ce80eb00f2021404480e726723f5c203892881cf241c0458089148203562e5865281a703141ae81b310e621243e1806d01d601e422280670116022451581590b9610e46708654818b06cc4398849102e1f0c0758079088a019c375806d010e022c04480d5145605641bf8439103219a432980d30e0e1b140628a1281ab03ac03c844500ce039c06a837f1fc206f40df81a106fe1bac93d940507b200bc92287cc837f03ac03c844500ce0dfc7f081a10a92020c31f88170f3a021c0458085011206fc2ce858b0b12287c99c891d05ae27f20dfc0eb00f2111475c806683430dfc204840111761f3206ac0eb00f21114033808b011206847f08f991be61904134825d2822439406a902c837b174437580db0d3e0a3c8b841a1834219047b341a181d601e422280670706020c045808903420edc6f986411ad6181424090e4834302240d040e781d601e422280670dd601b40448439087e039c7f09521076a068632090dc81cf17440418dd1144d034e0d98873109203ac03c844500ce1bac04580890aa2314c7f085c10ca628aa062c59d0b1101fe8a989fe80f303ac37a807f10e60314073806d0f86103406988490f861e74075808501120dd499581a1111201e20acc89f12a5039e201887301ce05644d580830ce106e6486879d010a022433a415980da21cc3e18899120e04f2073c7c30f62021c044806d01ce22648b0893681cf01b40458089135624e44b68beb048619146f081590db6172470e84f121c9031603f80e7081a03120afc15f17d50316075837510e621243e18087011203147e2881906ba19a40dc897f1242481c3748761134906e642480891f8a0d7420593f70f621e740dd81b9121106ee042808905f10316075837510e61ec43ce8085011203144c58a2b125201b41d59191104a0be2062c0eb06ea031449089090ba6289c43987b10486102c0dccbeb12050316062806d03710316075837510e61f0c3ce80850112226417c82430afa03120dcc0eb06ea21cc3ce80850112254c33a857c81cf03ac439884900fe039c99581b9245601b403c41b980fe21cc3e1840d034106961d5889913510686201890d1132102c48140e780da21cc0d081a501ce21cc0d087c31132100c4ef89a8834b212407580891fae206462e835c83431f0c03680d392a62264062c403134901fe0d280c513a201fc48880eb010a022491589c501a621cc3ce82f9048637cc1ae8fd70afa273203fc41511be166403f40d381d61bc436f89ba818b03ac48389c502720314036893d120e2714043808911c222444c980d312210316036893d120e271406288df139a068420a891083671bd407540c5811201b449e8087018a37ec4c9809d03650316075806d127a241c4e2824d12220d6425d864306ba1b7406289cd08be255a062c06d127a241c4e2824d1222) (q (ReplayFast.packedGroup 6 0x40045138ad112ba0d7c5b483571a4903160ea850b01e2029e21587d5014d00c612180c50f3e0bac06382c305f2025411886eb0ba6521c13480311ad6431436c847b024e10e48d840318dd600c4243847d09fd00c6018948706fe25da063d2b505d61bac2e9948704ba09a406385fb05560a5c2108eb312ed031e9368383194903168c3938c813f02b44d640038006027a032c00300c902de0019252816b000c2e7401980060062056c0030e1902ae0018708814f000c3a2408b80061c3a044d113027e4462043cee722d648a2042c6e3115101fe1268eb717d5011e023807e8107241c050407f8142241c20e405998be2fd49158d90808f011c0a680a0808f011c6ad4053879a450a023c05300b2011c5ed407980061b841a2922b14220f94748871b11261bc4711929d048a0c9c211887310fa142c3ce87e31bbe03c43a2879905a24ce40d7840916e1011e68a83450142011c037866900f21bc438d887d08321f8c9f98ddf1936224c0d8840916b101e637086dd19363e646aa406f868a12cc7114059808e356c0508bdb1a2a337c1a2805904860b546ab806b896603ba02cc04701420d140208b590cfe0492029c04700da356c050840319be103c0298243144e127ca478e9d0ba60d42029c36d071e1ee443e84b30de1011e0368c408083128c47b8a2680230b040c7831c801f004455e840f001d00f61b59006802f00543758ebd1c0e351c1e9812b2952037414f8544802301040088af1002e241c5734017802a2b7c029800314e601b4031803d15de171446281171642011c06f85470cd2005a008c03d15de01b4031801115ce01045398a65068a02dc16a8a6100af102408b4041802a2b7c2cc80b88023005456f8011082a411a008c03d15de01b40318a73068a004408b804105a9014e2cc840914c1010601e8aef048637cc11b812501a2217c421822315a900f600a8adf208e1054008803d0082106408b806d00c60db4539805315ce25bc1d4823680a700f400880411526232424f807c80832bc408b806d00c61054539834508921f743d88199244e04bc121948f14c900f65c78011022e01b403188c915ce1a1401e841514ca489c3da90cd10724d4411b403d802e01b4031811706da005456f8a6102fe48a419e922c802f10649f98a9280231024007c01520a100361ce8263095a0aac24f91af25aa001e00a8350800b16e4007814d001a0a9c14b9203093e3f2402c949d0b7a150c0b28007081e10240a081c1006a1fd43b3801107ba000c23480010a76130ca528ab7093e16e42de85e51c92019c0798237000a00e4a578e711b5e297401e8517064a12543f39240802314ec26185bd294a150435083dd000a0cec72480671b66005c25b8a5b17262bdc54b82ef1c99001e24f8165029a00342fa8059293a3a749f78057029639f408e811b000e198444a8704801f0e7c467400d893e18042fd92d5044a126c02b8350800b00340028145293a0f72006c1250a8214ec32384c3001a0514248400d8ac2474c1ee4005a93a16f41ee8005001a01b40318015025e08dc56f8a9d15ce46442e187af1b7a2b52006c06d00c604bc2a0852d15e22af454e91910f6a1c748a4814d14e500160368063024a04bc2a0853b001a16cc44d8117087a1c0c2618e490d9e1b3400281f90ac206440a9814b13ea191a006c1450272529409785412392003432390ab16821bc454a88730f624644035400d80ce521c83285430ba6104c33083330b721c12002c6cd081e1bac03384150a82307c2a1840917a2051437486cf03823924a5285b911e215840a091d3006a0014003c3970df207e2002c0670cc21c141998231144e2e92001c00310e606ca001c06d000a101c00187c301d61bc436f89491132266a002c06d001a0014001879d01d6001c00786f10dbe2462007c079010a022499c8961049a28b2003c79d000d00363ce80c50ba6289c121806d000f06ec00187b101d6452c4814005800601b400280eb00f21114483841700fe031407588e101f5001600280030f86001c20480d2800f03ac8d382fd06b9001606285d3014e289a001c06d000e000c002879d00f20214044890326722584204809d033d001e203800380da001c00287c3018a01e40418087011224e41f583ef126e0da4375800301a6174c5138def0db2097c8a64003810e02243e1807907da0fac1f786c30d8e001449b80eb018a455c41a85e912920bac43c88450022003c00188f304a60d743bd878323aa1fac23a86110962124a003c0050f861e740628079010e0214044806d120624e499c83eb07da258449b84190dd61d1a002c7c30f3a03140428089071622640028007121a22240ac85d30372289a003c00507161f0c0628007048600342be8158801b001406280eb106a020c09c83af001a12342508499229a2304a24835c801b03ac09c80c50f86226404180e502320f7405540078f8603ac1c587b1072a0e3c09786c70d8605448ab8158800b101c1c580c5010a022400280070942127c15e8b2709ea3c141558efa800f1ec40028243072a04bc8308083080e158c9a28555081235ac0034005818a101c00284a104fe00342758409000f1e740428089000d0036250879d010a022410984ff00a64d14003c007111224742cc88cc800f284c2cc88ec800b020c3d880d5018a001401980310aa6) (ReplayFast.packedGroup 6 0xe8c25884b30de621e442288730f6201b458a80a116e217747ce8325045209dc38b87868143020c0368b15120e2ddc1118b750ba6289c131803115fd020e0368b150106027603c800301f632ca03cc00b00f228941af4079801601e46c98cbb00da31842068bf706d63dfc7649007046e1ebc6cc86e9242e1a4c3808419085a33fc33e943e80f301e4005840d00da003c07087b5108e480c74e8237093e2fdc65d8047236e100c67f878f1af205dc6cc815509624b5413f82ab1fd1020e4a08b2880f3020c03c8d9b01f6364203cc079013a020c07d8cb316e2224c09b8ad6813b020c03c8d93081a2fdc1268cbb06d635e40078cbb00da03843da87af10721eec9a8918f1e6608da041c00b120e366a03cc06d18be318407d890718b1005e03c88e1292a005a03cc00300ce101c07d809d19661a144c090cd195232f402284b10a96204c2ce885b0a8248a438288e90b7d000e0368003074603ec5a68c35097e2ad2001c6e1074603ec03386f110fa1f8c03680790d0a000c58b9229067a1144100806280070e8c0338079277a1a14449812f0006378c063868d09e23082001c3a300ce020c301807913d6011437086f110e21eec1b5937f10fa1f8c2a093bd0d0a1a8c0368649276e1ad419e82b305620d4c1ac8363000211242288039099603fc20b82750832108c1d380e900061b3416e870503ea3fa203cc0830c06191c1d1808300da01e407d8c4f0c0601144f580a080f31b841d180fb00ce1bc443987c30c92224c09780d51afe2d9c500832b19da101c1d08be50b3201e206ac3a30106224c09790610c06011426080a18962051488c4083874603ec03386e10de221cc3e18083112604bc0508a2916f60cac68083a113c502861d180671d22090c449812f0dc203ec37888730f861ec4a1f89150586451c4d9943f0dd240442ec80d505be1b648a6855b13a61ba4022916f066e037c150829f00be13cc4ba40838dc20e8c378806d01f6318c374895500ce099c127843b1736491c02440458142020c07e8907023e048c03086eb1a8e005437a8041043e260c43982430dbe3e2476187b1071e04bc1b4912f008a1f3c7148439132e044a091c08301fa241c20e8061002a1bd4023898310f2127c2cc8b5d0e3a0f1c5af411f80da047c5888599002a310208fc00b00da10545ca83ab120e10740338c2f068a47e44c18c4481fb03f4050405b8aa20e8474e805b00e1046614586ed0bb218e2083d16f1116176473640fd810601b407e8119020e2e3c20e41078dea21e438e88730f3a047c2be824301da041a08fc5d30062289a08cc0fd0ba6521c08c80830dea21cc3d886eb144e090c1c783690dc9046603685d329062e52083c9df185d03f65c7806d0ba6020c20e80fd020e1b8408c8a27048603ba08cc0830ba6289c121806d01fa041c1318e911729041e20e85d3181a00545138c9b043e4e94121854b01de1bc45d4887310e2101c3d8810718f103f6041806d0ba603f408c88730f62002c0af8c2e8233020c8a780fd80163222041c0fd16c6020c2048ce88107028490180fd16c6028420a83e513ee08dc0418d6d17a2174c089ca27093e09a412e872d1ad5020e07e8b63082a2f840898d1f010620fc20e4113881e2d8c07ec599002a356a07bc2690731024e04880930cc903d634c878a81e7002c00a84b30de248ac9238d2c81e3381c6a3801502621e12075c6850a8248a40b5836302d1039e34e91771a8e00545a79065014a48540a140e5a3161eec1b58dbd02aa0ec4303857680c3002c033405582de15da016cd07049a30b200ec02b003a09b2005c00b029a0184005840f002a00b407285d500aa17dc1a882cc80ab01b4069402d80c200b4005842f120e260c02a892481cb002c2018061081e00b40368a27059a097408f855d2165034e513948f093e05f2030c00b13be100c00585d3144e002c12e8bd10016521c6e7800b0ba600b403686d90712047c9994055819a0d7a016c00b0d9a103c016849f0bfe01542de8500805b1bac0058e4b0d9a018401685fb0bfe0aac0694061886210cc37d8fbc805b127c005c40f081a00540058375005a42ac37889bf10e2462c439806d0142018452c8b7116ce311c2a591ac80c31ec481e859912762b5a005c42f0dd600b4005835f0126033448089dd124900b6072835f01ca1a74005802d097a03da005c00b0dd2018400580e586ea01b400a86f510e621c420187b123161034527903d1d1e039c3e1912501ca2cac5808a5916e22df42ba8b6681cb04dc426400b8c8e0054036800b07be0dd485586ef10e61f0c0728c1318b22c5c201840d08a630945cd837302fe0fbc90382c30ebe0eaa072c37521561bbc43987b101ca100c073caa718fe24ec59e40e590921f0c3d88375215600541f2836d245e51dc206845301ca04dc5958b0116f62dc411c8b7d0592481c2e58a030b0e194a072ca9514b22b5c536817f240e0fbc57182c30ebd002e036864706c2005400580e5158610bc9ea874b0fa2381c23381eb0d5a49749f640e5802a0dd442940df8dd22c0a069c2a708cd031e35b870117921bfa05fc0151ae602fc2cc841516d102fe05f8d7b17ce08dc036922b18a102fe5f38237017e031c4a08caa818f1bd443987b1120e360c0639227072a33bc097948f0062102416640c78dea21f43f18a070486)))) (q (q (ReplayFast.packedGroup 6 0x30ca021c03f002600c4036804318222544023cd47140a02bc2d880f10dd605a2021c04100ea1b74378887d0fc600fc0098031082a05e4915891f175a011c70386eb01fd0106009803100ea1054036804105fa2fc49158c5a808300fc009803100ea10540bc806d015631646968cb317de363437a87bf10e621f420c84390f621f0c3f18449223a33da01fc075074604e4009803100ea02ac20486e1082a05e403681a318b234b45f78cf706da3a4420d837b2346092c391934102da0434021403181aa00c402c806b007e0104023cbf300ea1bd4439883517de4f5c24685c50f6221c40098f8d08122ef42599296808301d405586f510fa1f8c43c871d245634b46c78fa701a201bc20c80631b1900fe0358059006201d405586f510e61ec4009809d008e010401f826901b20d144e180a081b3004c0208269123e028201fc01300ea02ac03386f510e61ec491380d910f21c740d186ab23f214c401f898317e100fe3d8879d05f60e5401f850281b3004c2048cfa813b0274009406b80b201d405580310dea21f43f188790e3a01b461983ab17323e9c0688ff30832316c031c6691ff1016602c806d18bd016603a838b00b2004c04e80750dea21cc3d88013244e102467e403180ea01b4018806301aa0162031c06300ea01b4055806b186603545cc84b30de2491c375813881ab1054009406b80ea018c9158013082a102403a8bbd0cae01ac5f840a791e6093a035c8f30271018e03a803100da02ac0098d2d18b2018c67b841517de0d140358cb30dc2106c38d406b8dd603ca018c06d015601d4009841500d630cc5e680df048600c47488c8c80d7004c020807500d61bd443987b100da317c2e980f7290e029a035c0d500ea174c07b94870026105406c80df048609748a6806b175a1bd437588731f2a1b62035c06b00e9037e020801281b3004c20a806d17321bd443988790f3a1c7404e80ec81ab01d4009841500da1b84020824301aa03bc7488b9881ab004c03a804104863a4462f40ab801601d2053c24301430974090409d84860102041cbd1022501d60318cff00da31845128013082a2fdc00780831b36027424f840f039e17fc03d8d35048601d41a28cbb05aa10dc6cc409d99fe004c036841517ee31841b68d9312de401c11b8a4f1b31020e0368013082a2fdc6bc8c61144a241c6c9840f049a34d491387b50f5e20e43dd9351187208dc65d869d27b603c45a74079907e08da03ac3450836492c3ed8f4b089236641618d930fc228f498040638812004e009800f00ea03ec37a88730966004c03189f900f2221c121808314d6027408b865715b20a2c06f80e6813b004c03a86f510e6018c4fc840714d5020e48f82cb067a476493b407980ea03ec37a887300c627e40098add14d6238c448816280c701b4009806280eb01b400980630026295c03a814d00da01e420b8907096601e400983e515ba2acc4598a6b068a1bc44a0929d1c461c6c43e850b064e1f8c228820303fa029a03acad70027011c04e80791af202840418d35040201b406a8d9b0026366406c809b00ea08dc32380e9096219ac89f87ef0d4101d60098079013a02ac0418d35144a01d40708cff0f66106c0738cba81c3101c05540d9813a028406a806d1d3a01e46bc80831a6a080474f869d098203a2009c09d0142035403c8d79010634d41008a2501c2032406c8e9f0026041c074c2370c8e0412070c09d0142035403c80ab010634d4512807500da026c2038cff0f66038420d8543086e32ea070c201026e48bc3d987b708321c7c1d4804d02f6191c56d40d58156031e02688e2815702740508d93010601e469a820100ea04dc0368bf7049a0e543da87b110721f749a88ddf046e366c74e86430a823b944808c9d025213ba050c08300f2027469a820100ea04dc4838d9b0142090c1ca87b10fba377c1318bf6814301b474e849f291e289c13f814d06a102760418075026e12cc04e80a10402380c3ef8e3f0de612fc910921f063221cc43d836f06e21db438f817504e2077c0db8769030d028625980791a5a241c6998e03048637cc513849f1a5e174c4f28d30813b12cc0418075026e01e437a91a510e621ec41a876d0f6227e431d871f026a50a4128809d040233542038bcc813b25340bd8175013a171c045409d8e6a1d9442881b703b2061a03ac06d18c2020c03c8c33040212cc379887d0fc602840368c61010601e4619820100ea04bc0638c59013a12cc71f833d0de621f43f18c4d036a02ac0d6844b083225446a393f3033a19a402685dd1da2316c0528b4e815701e403680ab082d031e259807900da30cc379887d0fc6241c62f8ddf02a22e6203ac06d18c212cc03c8c330de621f43f18083040201d40508c22815701e40368c33080e2e646ef8c5f097648a432186690bba316a050c07900da30cc2038b991bbe317c483801680eb01b474e808300f230cc1008c6109661bcc43d871f02f601d40ba887d0fc6112c20c8873109220d41f2841b1822351c9f98eb9189a06743348f91029e02ac62c85c70bba028462d83e711ae0a2c2dd900c8157127c2dc85bb07b502860368c4d0bba405c62d83a90755020e0508b79096601b43798873106a23ac58a808313062dc44fc8aff110e171c12482510156101c59d40aba34a166c09980aa81432d945bc8b730106) (q (ReplayFast.packedGroup 6 0x4c022803f0dea21e43fc8873106a026c246805127ae512c05184d1007e094402780450272005c000841510d50006141838104861bd443987c30f6221c420a922f000209042e080af15a5000614184a707460b0c169932f255a043c0bf8b6b096212a45c180b509be0ad400040a3808a1bd443c87f920c200d426a852d24ed026e9fe804f20c239f2049d1d30035023e121808e809f00fc2d28017080e013a03bc035132a45341d2863c809f002c01f838b009e01dc2f2809b0182032c06680cf2022024ca4c818104364f7c32386d30daa2aa40518116813700fc1c5804f1d3a002c09c8077008a1bd443c871d10e620d41d185e50136007c08585551182191c0558117016e004c5a188870b8e1664128824916722cd446c8b3f18d612c404f8f9c816f01c427587cb0b2e15842dc85bb25fe13f49fe8aa8815704e404d85550706028e09c86f510e61ec401f922f025e158c24688350bd2170437586d8813700fc1c5804f1d3a04e400b83af006a02a47b1809b027101de09c801706b20b2c03b40a186b20b2c20a84070cda0ebc022854108ba38e42b783070d0e1a249cb80a9014a4ff45c280dd12ea00d4862856102c2155440a812d21c23b9a047c887007d010e16c8754807f1bd4439883500da00fc1d593d7091a474c09c803f002a1bd4439883500da059c12183ab002e4f5c24684150bca1bac0738d471156040c74e88e31cfa191c186804327fa38b4714403f8272005c448803e80ef381c3758626807f013c0368077011e024446a8991007d01de036804f0272005c1d786f510e620d403280a1003e028c2759181285e1bac03b40a3803e1bd40328e9d10e2462c2f280130b32155458980451182152c58c864713d6466c25886eb0b022c6c82140a19d3a00d40548f630137150c21b4031803e13ac8c08031028602942f84065880e005a027c415002f002c0368017009e019409c86f5245621e443e80490e3a1f8c4724017814204e437a8873109220d4032804f0136005c0368049127e307405185e9091a01f405383ab0f1e30da051c5c50b860eac4798c36814348ac027c139009e01b4032876304861bd443c871d108a21cc41a8871002a004c04d8017008a028c05b80a7014202fc05586dd0cae251402440bf8dea21c46008b9d017e171405740b780da0194142892b120a171445380af8dbe1daa053c69d22ee351c00a8b4f20ca4fa2051c045002a243c5e28bbb1786088c5e08a0d169e1a742dc93e8809f019404d85e5002e029c4f580450c8e013c051890f178a045c5dd80af1781013e00b85e500ca01b40538647008a026c4f589050092013c5cb8b9d015f10dc03c85dd0962150c352913a81471bd443987b110e2351c3758015002648bc32b812f017e249c36f854b086e4a5c10a80a30b82073431684250db101de2a892f1268a4184340848d218a01dc2f4406580da01949e48047027102ae13983aa81434f5c7c0409da792011a04dc06d00cb105c00bc4090bca03ec37a806d002a005c375843900263af4380859d0cd2166404d80651495026e036887313f225aa032c6f50026166443e87e310e2462c43c871d15fa2be45838af30dbe152c24483470d4e1aa444385730682094412480450a0e12a4032408b8a02477c4ba4083802e105a012c08b004a10246834025834602e45ff83e5001e020c69e8a351b02026c6d38345004a029c11b807993d6011432384b121fe446415781451d1610dc10a807b212215842f340258136369c6c08bff002a003c0418d3d146a36940128cc313de01e204dcd8117fe003c0418d3d146a026c6d28025008e330a04dc3e50d0a1504914820f06a63d3407a81308117005455d408380c6103c5c040778b82314a03ac2b3030501ae9eb8bfd17f2088c5f240679a56019c0358d2280cf1bd443987b100ce26f40368c3103fe090c1ca849f025e073c037d12f022501ae03b8d2b00ce48ac20a8bca80cf2d24031c59900c3005400940438dae27c4862402180420eac41f813c80430db4010896f1b4900861b6883f200e369a001c0430042000c9fe938b020244da02cc4ad225d015e02289b70112146c04d404380860084036800300c23a7424f949d008a4b54155826904ba480c00d91b7000a25d2021c00300c2527424f81cf082a010620480828043000c2be8060800704e40058003191e01b461a836b00ce00540098d23156a05540108d3720c60ea2010c54b0dc203948cf4003801601b40228003182632a48a988730f62008420a840720963a3a010cca9224a008454a8409175e304c8a98871231621e442287f910e61ec400a80130a9625f40338c7f21063a3c1b6929726ba091409980a7197a12c48cd85cd0aee168404580ad246205bc3c393411c7e134c23a8343016e184a010c015137d000e0368003189e013c01080411849000e370800b0006019c20a86f310e21eec00a801306d6010c5368be50a96463c072841907522fe2021c00b0006019c74886e10de621f43f188730f8621c400a80132262015c0208ced014e152c0728d008083002c2048002807f166400940318b5e064c485401380ea00fc018801302f2010c65986f510fa1f8c43988490f861bac70380ab1a5a10545f78a1500da3164020840901fe33dc6c782c90b964ab470d864e808701d4009841500da02ac0218bcd2456) (ReplayFast.packedGroup 6 0x3b942a088fd082e0d8c15182931d2a149421a8206800b001404540018002127c004801700da004413f801501a5004600080030dd6004421c849f1f9252741bf8009002e01b413491b1012609f48a6811b1149000600080028023005c005800900da105a000c6f510fa1f8c43c871d0012005c0058001002a004c47d8599160223945bf400980060024130806d002e3a740089277218a09648a6801f04c60a8c154804d02121bac21b8b4f0735007e00b80030012098c13082eb00da007c01185bd0a861504187907d01020c2402b85ef1ce652842b0817313b1008e00f800904c6005c0228001004627ac7ab9119130e1584623947f27fa02c2011c0030012098403680171d3a49dc12c914d0051007e00f800904c6031c323401f80060024130806d002e3a740089277052e219c01440118012000c131803f07b900260a680030dea21e43fc80450002007c0088023001100468e98a0124ee1d045144009802e000c0368e9d0022009c024802b022a0bfc18687fb002a013c27e804d0b7e148c2b5834f075e19840fa8008809f0f74001402b829a007c01586470022000c03680171d3a431415d808127fa03242a18501062213f42ad801527da1bac7e14049829a007c0158647000601b400b8e9d218a002c30581290d420ebc03b80311a8e10dc1ee834f213d00ae013800300da005c74e90c506b238e402780490055013e0018e390a8213f40528a188093150427a80150add00ae001801b0ac64d14a1083af0d9e3ffa013c0110006007c4f5814d074601142b080270c8e1a8c1ac85410f4a02949fe804d010e15c40a481950aca2a642148316804f15847cd85610006007c02780448023000c03680171d3a007c4f5814d008a0a0c143914d006a009c01584bb0022158408d811d02a60a741dc8c8307e100ae001814d0016191c14f80a10dd62a3a008c0030506024c246801f029a1bd443c87f9002e0114000801100e6459c9fe829d09a241f47898f7d035e311a008c02700da005c74e8003050600d48a68287218a007c203814d00220b0436685e3077a00c458d8a16804f005c00f89eb029a01140008359022a0a6c14c89872232022418685bd188e15848da89d8803f0534001801700da00fc00f80271d3a4312013c003029a00fc011c4a101520f74280401f80060534203803f05161bb4036802b003e008c25080a921ea13fc2808519004e02cc08c80711c2e0ac440e4027894214042dc85430046000c14586ed002e009c73e805f0aa214fc2c9403f8002005c3c4402b800601b400b8e9d005600d41d780e68057000c03680171d3a1554014c8c101cd009e92a9061268a014200bc4150052009c03284990942000c00b83e50056431401f82e702ba0b948dc823f01ae27a201fc0150006004c04e80290006019425084990056431400b83e50ab61b642e0804900ba005c0138065091a00fc00186f510f2211443987b1106a0114036800117f62e6c9138243051a01aa02ec02b0052009c0328499094200fc001914d006a029c547402b802e0194250803f0dea21f43f188730f62002c03680010056024404680c1019a271c4aa8923279201741b38081245e22f451787bd1b6d005e204803f0006002c0008bbf19ae268c00b809d1a0900a63758002804f000c37580270ab60192013c415000608cc0328499094200fc37a887100da000402e8027013643140c686d900261704014840900922e6c5df80af17c9012601f800b00021bd4438806d0092028c61a8cd7015e019a024c03f0dea21c40368001009234140578d7e8147000c37a887d0fc621e438e88e48053000c03284a1093201b401f823300ba009c86286d90052150496993b70e8e139447a402991623a949144027807e1bd443c871d001600040488029011a271c491927714de14b4013914901761ab4517409b84660e1c1bf87f480cb1054001804500ca026c2a087a5284201ec7b293fd039607248b7801b0306158c0438ee7005e0a0c1c086cf07a9026e032803f0002000c37a887110e601b404d80490d8201f42048da3014e341494985cb1b3d026e01f800101362f9401f800100ca000c37a8879108a011403e80a717f6088c5fc409b807e002c000806500061bd402286eb00fa029c9238d3700ce3f3469c408f8aa2004a032c03f0dea21e438e800b0002525c4e38923279214b48a48a2e809f0f74555403f831209a412e849f0126089415682ab008a0014176401787461bd443c887d0e3a1f8c7f991491bbe3e9c19380c48003019400a803f02721bd44398001002e1054009804f106a21c42cc808f015e17a424691d3027200fc00b8415009e195c0738b68811f004c2cc80170b8a170c47c80e7170500060008013008a00fc09c86f510e2462c43988490f6220d41d1801705d61054047812f15f618ec128824901364f5c2e3848d0b320e447c688d916720dc42bc80ad0afe160c3c3919b28c609ec59f84c90516381204dc017009e1054088408f802e1bd4439804f082a004c41a80a320c2023c00b8139009e158c8e98e7d0d9e1b4c36b8555015200d414183070899000600b8415009e1bd443987b1007e0004097922f00260e2c41a809b014712349eb886a81373a74028d3fd1cf90006000801f005e01cc02780450dea21e43fc8093091a135429693fd003e263c9f6400180e6))) (q (ReplayFast.packedGroup 6 0x1ebc3d08845108e1c743dd8015001e001c040400f80020d1407682f50005001e002800f0f7600040c4824306da00e42a58c39002e008c00380ed0005005e000849f000a01eca4e8b4f00fa02446fb8002802b0004a4e849f0072007403d800f1872009c5a7807d0122000c2e586e3009600ec3064001801a000400a80910b8600e403680130016002400b804b0dc60064035803f008e00b41a2807f25922f4c015883d0cd21f8c38584488033002c0048039002a02440368001003202342764019801600241b680150122000401c80170dc6012c2e18037010e50b412482510036000c01d92790c1a152c2a7854d1082210c00c88351092217c40289652891006e00080390026002c00a80910012005c3718037000a01241b6804b0b86191c4f5911900c2152c0a291c1091a01f200bc077006e007200ac00b007201b40008013002a019c039807701020034527801d112e000a00ac005082a00040058a4f0006171400480050dd201842a5800f00aa029c01e900700260134023809b004d002601c806d00a201b400480150001001e01382c92286090c175878f000e0262004c03900da0022005c409000900262f2813d002e0f9404480090006004c02b8345107e024400280a72496013a004c01700e604f40448bd1001612f400780090122004c02b8417068a01e200ac01707ca0224039801517a2174c0898013082d005609e800324060244371804b01261e3c2e58bce8027103c002401189ce004a005c0db01e900263748934800f37cc0484005800a00040058063003e001c001806d00220db4803808b00b9001e036800b0012001c009801b0029001e74e901100e20994275882305e212840178697000e29c200ac0092406000400a806d0016166402f80110042103452740218b320024010802504ce017200dc8f30011002e036800b08060024808801b2406000402d80130b32017c0088021004a0b6c02e4025849a27b433494470586450c02988370f3d006e00580158d060022005c06d00c6000c0048011000a00042e28015080e004c0129177051604aa004c00d0122002403680150026166402e801f00160044371854b06da00143ca8000801300140008045001a024403680150026166402e800b0022152c126808520d619a41b590850011003600a80130b32022a003c043006200d2002c49f240627ac0368059001a0014a47814d04fe001c2ff4005893e3f24022949d04d20aac131800500350036022849f0c02371c006815280ab01b40018001009200a4044824d244e1ed43d78847242e0db404b403d86da0dac0154039a792433400a806d0142150401c803d0f4a13f44a590790932030c06d868f1dce118c834403d808a00e44f580c70a824f249fe80f906a6060c7108ee71e9a38d201cc06d007202740394039818e00f400e85412792241c00080a10006171401c8ee50ede19a404887d30dc621040344039802a004c063803d003a152c05085412792000c4838001013a1abc0228075091a0acc9eb8833231615840078ca1219a0a6c04889eb00721b8c2588055148501d6022854101420054a10917500e9027605089070002000c2e2845f24522104334868b01221b8c034c60d009712c4022403d920e000405080030096387c01e404b849a3b1c3da8839277d00f602580a10006241c000800f026e00f401584090011012e4838001049a4f2400a80a10006171400983a30dd6381c6a3809d295203744a5809501f2117c91488410cd21a2c2f589a1143a404c048883d0d8608b41b884d9058a2f4c3dc87fd00d2012c1ca813b013d0286342854101421b3432f915109ca04c42d98f4d03d21c12050d3bd295203aa04dc6e704b50096005800920520172000c001004900b6000802c8077000401d400f8002003a04cc0010131024e00080e2809700040254091800208da046c00120f5022e00080b8811300044b44087800224b2041c00113ad02060008d8a80ef000467a40738002315a035c00119b501960008d4480bf00045c6405d80022c2202bc001187901460008c2c809f000460d404d80022f5a024c0011265011e0008bc6807f0004688402b8002321a014c0011361009e0008bb680470004667402180022d5200fc001168900760008bec802f00045d1401180022c7a005c00116dd00260008b328007000400180631715000e000800b0002000c4838dad082a301403683ab0812343c2228345001233342db8e510892090c3ee87b105ed000e0008415180a1024687806d0756009412692270f5e1ee43dd80110006085400b40038002000c00884091a1e01b41d58415180a009412692270f5e1eec3dc80151dce1e1400bc00f00020054009806d0756343c1b68a471b12152c61c86cb199a2d3c11b40118002002a001c00100da0eac20a8c05004a09346d680030017103c6a14003800201b41d584091a1e0d14728800319990026204800380021bac5238003082a241c6028dad068a029c24f8225046e2a6c0e785ff017a0a9c15590e880070004687806d148e10540538047180a008411b40018002000c257801700160004004806d0105000e000800900da241c52f8003003a00441558297003e0e046ba401f803a0044155800300da000414b89070012219c4ac401d8002241c004806d00390046001806d0012000400b800b0976) (q (ReplayFast.packedGroup 2 0x187c004400b8026001c0418001093e00140e78040800f001c03040098002527424f81cf011e4ccc0198011240627ac31740078016000400280070052011c0288039093e062401f81cf048600243da8395025e01ba004c34500021e8438e82fb229202542969136800f001400080390012062412192270f6a) (ReplayFast.packedGroup 1 0x1a01b40008013000e020c0338057093e00e403280050812073c035836d0016000c901809102261b8c025866b0b96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39339 : (runProg 6 (evenMask 217) (s39339,get4 s39339 0) p39339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h76 h84 h102 h106 h108 h112 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u94 := (R (R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s39339 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,Z7273,(R u1 Z3 1)⟩,⟨Z770,(R Z4600 u107 107),Z770,Z770⟩,⟨(R Z1499 u125 125),Z5303,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z6762 u52 52),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3868,Z7454,(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z944 84),(R Z4793 u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1698 65),Z5426,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2851 u63 63),Z6860,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4116 u124 124),Z7724,(R u71 Z367 71)⟩,⟨Z1105,Z4931,Z1105,Z1105⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z5572,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6976,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z620,Z4348,Z620,Z620⟩,⟨(R u121 Z1276 121),(R Z5045 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2299 46),(R (R Z5805 u107 107) u124 124),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3495,Z7140,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3743,(R Z7322 u28 28),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R Z4642 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1558,(R Z5331 u107 107),Z1558,Z1558⟩,⟨Z2647,Z6788,Z2647,Z2647⟩⟩,⟨⟨Z284,(R Z3987 u76 76),(R (R Z7529 u28 28) u52 52),Z284⟩,⟨(R u84 Z1006 84),(R (R Z4814 u76 76) u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5450 u100 100),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2874,Z6889,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z422 65),Z4231,(R Z7762 u28 28),(R u65 Z422 65)⟩,⟨(R u7 Z1145 7),Z4952,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),(R Z5617 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3339,Z7039,Z3339,Z3339⟩⟩,⟨⟨Z651,Z4392,Z651,Z651⟩,⟨(R Z1338 u122 122),Z5205,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2414,(R Z5855 u124 124),Z2414,Z2414⟩,⟨Z3531,Z7180,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3786,Z7378,(R u1 Z41 1)⟩,⟨Z859,Z4711,Z859,Z859⟩,⟨(R u127 Z1598 127),(R Z5355 u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u84 Z2696 84),Z6810,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4036 u76 76),(R (R Z7595 u28 28) u52 52),(R u71 Z318 71)⟩,⟨(R u84 Z1022 84),(R (R Z4841 u76 76) u100 100),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5496,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z2940 57),Z6906,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4266 u100 100),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1191,Z4975,Z1191,Z1191⟩,⟨(R u112 (R u102 Z2070 102) 112),(R Z5645 u124 124),(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,⟨Z3385,Z7068,Z3385,Z3385⟩⟩,⟨⟨(R u94 Z684 94),Z4439,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1377,Z5230,Z1377,Z1377⟩,⟨Z2507,Z6723,Z2507,Z2507⟩,⟨Z3589,Z7203,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R Z7432 u52 52),Z88⟩,⟨(R u84 Z902 84),(R (R Z4749 u76 76) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u94 Z1644 94),(R Z5395 u124 124),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6834,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4073 u100 100),(R Z7671 u52 52),(R u7 Z335 7)⟩,⟨Z1070,(R Z4889 u76 76),Z1070,Z1070⟩,⟨Z1897,(R Z5526 u100 100),Z1897,Z1897⟩,⟨(R u57 Z3022 57),Z6934,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z531,Z4303,Z531,Z531⟩,⟨(R u84 Z1226 84),(R Z4999 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5695 u100 100),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3441,Z7100,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),(R Z4482 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1431 84),(R (R Z5256 u100 100) u124 124),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2551 121),Z6743,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3617,Z7243,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R Z7290 u52 52),(R u1 Z7 1)⟩,⟨(R Z780 u48 48),(R Z4607 u107 107),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5313,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2632,(R Z6769 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3907,Z7465,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z950 84),(R (R Z4797 u76 76) u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1704 65),(R Z5431 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2855,Z6866,Z2855,Z2855⟩⟩,⟨⟨Z386,Z4195,(R Z7736 u28 28),Z386⟩,⟨(R u94 Z1113 94),(R Z4935 u124 124),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1986 7),Z5577,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3317,Z6984,Z3317,Z3317⟩⟩,⟨⟨Z629,Z4354,Z629,Z629⟩,⟨Z1282,Z5051,Z1282,Z1282⟩,⟨(R Z2321 u61 61),(R (R Z5812 u107 107) u124 124),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3501,Z7152,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3753,Z7336,(R u65 Z28 65)⟩,⟨(R u1 Z825 1),Z4676,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1578 u63 63),Z5336,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2655,Z6794,Z2655,Z2655⟩⟩,⟨⟨(R u102 Z292 102),(R Z3996 u76 76),Z7547,(R u102 Z292 102)⟩,⟨(R u84 Z1010 84),(R Z4821 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1767,(R Z5475 u107 107),Z1767,Z1767⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6893,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4239,Z7771,(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),Z4958,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),(R Z5622 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3353,Z7045,Z3353,Z3353⟩⟩,⟨⟨(R u46 Z656 46),Z4407,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1361,(R Z5210 u100 100),Z1361,Z1361⟩,⟨(R Z2427 u63 63),(R Z5864 u124 124),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3547,Z7188,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3803,Z7402,(R u1 Z45 1)⟩,⟨Z873,(R Z4723 u124 124),Z873,Z873⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5360 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2719,(R Z6816 u52 52),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4044 u76 76) u124 124),Z7607,(R u71 Z322 71)⟩,⟨Z1032,(R (R Z4846 u76 76) u100 100),Z1032,Z1032⟩,⟨Z1822,(R Z5501 u124 124),Z1822,Z1822⟩,⟨(R u57 Z2947 57),Z6911,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u106 Z486 106),(R Z4279 u107 107),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1203 u20 20),(R Z4982 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2083,(R (R Z5674 u100 100) u107 107),Z2083,Z2083⟩,⟨Z3412,(R Z7072 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u94 Z692 94),Z4451,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1385,(R Z5235 u100 100),Z1385,Z1385⟩,⟨(R u57 Z2516 57),(R Z6729 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3595,Z7212,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3839,Z7439,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z906 84),(R (R Z4772 u76 76) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1659,(R Z5406 u124 124),Z1659,Z1659⟩,⟨Z2825,(R Z6840 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),(R Z4088 u107 107),(R Z7690 u28 28),(R u7 Z339 7)⟩,⟨Z1075,(R Z4894 u76 76),Z1075,Z1075⟩,⟨(R u102 Z1903 102),(R (R Z5530 u100 100) u124 124),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6943,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4308 u124 124),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1235,(R Z5024 u107 107),Z1235,Z1235⟩,⟨Z2204,(R (R Z5700 u100 100) u124 124),Z2204,Z2204⟩,⟨Z3447,Z7112,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z739 71),(R Z4491 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5281 u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6748,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3635,(R Z7250 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,Z7296,(R u1 Z14 1)⟩,⟨(R u112 Z794 112),Z4625,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5319,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R Z2637 u52 52),Z6776,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3955,(R Z7472 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z969,(R (R Z4804 u76 76) u107 107),Z969,Z969⟩,⟨Z1728,Z5438,Z1728,Z1728⟩,⟨(R u127 Z2860 127),Z6875,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u1 Z395 1),Z4203,(R Z7745 u28 28),(R u1 Z395 1)⟩,⟨(R Z1125 u118 118),(R Z4940 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1993 7),(R Z5584 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3323,(R Z6996 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z637,(R Z4362 u124 124),Z637,Z637⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5194,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5825,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3517,Z7158,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,Z7347,(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R Z4686 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u127 Z1588 127),(R Z5343 u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2659,Z6799,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4014 u76 76) u107 107),(R Z7578 u28 28),(R u7 Z305 7)⟩,⟨(R u84 Z1014 84),(R (R Z4826 u76 76) u100 100),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1773,(R (R Z5479 u107 107) u124 124),Z1773,Z1773⟩,⟨Z2914,Z6898,Z2914,Z2914⟩⟩,⟨⟨Z441,(R Z4247 u124 124),(R Z7801 u52 52),Z441⟩,⟨(R u71 Z1167 71),Z4963,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2049,Z5628,Z2049,Z2049⟩,⟨Z3372,(R Z7051 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u46 Z665 46),(R Z4416 u124 124),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1365 u28 28),Z5217,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z6714,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3564,(R Z7192 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,Z7415,(R u65 Z65 65)⟩,⟨Z884,(R Z4737 u76 76),Z884,Z884⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5385 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6822,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4057,Z7615,(R u71 Z327 71)⟩,⟨Z1049,(R (R Z4871 u76 76) u107 107),Z1049,Z1049⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5509 u100 100),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u121 Z2957 121),Z6917,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z499,Z4284,Z499,Z499⟩,⟨Z1212,Z4987,Z1212,Z1212⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3424,Z7079,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z707 7),Z4459,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1389,Z5242,Z1389,Z1389⟩,⟨(R u121 Z2535 121),Z6734,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3609,Z7222,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,(R Z7444 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,(R Z4780 u76 76),Z928,Z928⟩,⟨(R u1 Z1669 1),Z5412,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2831,(R Z6845 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z343 7),Z4103,Z7698,(R u7 Z343 7)⟩,⟨Z1082,(R (R Z4901 u76 76) u124 124),Z1082,Z1082⟩,⟨(R u102 Z1951 102),(R Z5555 u107 107),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6957 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z551,Z4319,Z551,Z551⟩,⟨(R u57 Z1245 57),Z5030,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2209,(R Z5790 u107 107),Z2209,Z2209⟩,⟨Z3469,Z7123,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z746 71),(R Z4502 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u94 Z1475 94),Z5287,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6752,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3645,(R Z7256 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,(R Z7310 u28 28),(R u1 Z18 1)⟩,⟨(R u112 Z804 112),Z4632,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1553,Z5324,Z1553,Z1553⟩,⟨Z2643,(R Z6783 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R Z269 u38 38),(R Z3982 u76 76),Z7494,(R Z269 u38 38)⟩,⟨(R u84 Z1001 84),(R Z4809 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R (R Z5445 u100 100) u107 107),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u127 Z2865 127),Z6885,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4219 u107 107),(R (R Z7752 u28 28) u52 52),(R u1 Z402 1)⟩,⟨(R u7 Z1137 7),Z4947,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),(R Z5593 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3328,Z7017,Z3328,Z3328⟩⟩,⟨⟨Z646,(R Z4386 u107 107),Z646,Z646⟩,⟨(R u94 Z1325 94),Z5200,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5833 u124 124),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3524,Z7166,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,(R Z7359 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),Z4699,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u127 Z1592 127),Z5348,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2663,Z6806,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z314 7),(R Z4020 u76 76),(R Z7590 u28 28),(R u7 Z314 7)⟩,⟨(R u84 Z1018 84),(R Z4834 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1790,Z5485,Z1790,Z1790⟩,⟨(R (R Z2928 u118 118) u128 128),Z6902,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z454,Z4259,Z7824,Z454⟩,⟨(R u71 Z1174 71),(R Z4970 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2055 u48 48),Z5639,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3378,Z7061,Z3378,Z3378⟩⟩,⟨⟨Z679,(R Z4434 u107 107),Z679,Z679⟩,⟨Z1372,(R Z5223 u100 100),Z1372,Z1372⟩,⟨(R u112 (R u108 Z2485 108) 112),Z6718,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,⟨Z3570,Z7197,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R Z7421 u52 52),(R u65 Z69 65)⟩,⟨(R u84 Z891 84),(R Z4745 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1637,Z5391,Z1637,Z1637⟩,⟨Z2758,(R Z6827 u52 52),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z331 71),Z4065,(R Z7645 u28 28),(R u71 Z331 71)⟩,⟨Z1056,(R Z4878 u76 76),Z1056,Z1056⟩,⟨Z1888,Z5516,Z1888,Z1888⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6922 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z515,Z4297,Z515,Z515⟩,⟨(R u84 Z1221 84),(R Z4994 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2128 121),(R Z5684 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3430,Z7088,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4477 u100 100) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1393,(R (R Z5249 u100 100) u107 107),Z1393,Z1393⟩,⟨(R u121 Z2544 121),Z6739,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3613,Z7232,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3862,(R Z7448 u28 28),(R Z162 u20 20)⟩,⟨(R Z940 u20 20),(R Z4786 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1689 65),(R Z5419 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2846 u63 63),Z6849,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4108,(R Z7710 u52 52),(R u71 Z363 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4924,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z5561,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u127 Z3255 127),Z6971,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4338,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u121 Z1268 121),(R Z5034 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2214 u44 44),(R (R Z5794 u107 107) u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3475,(R Z7132 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z754,(R Z4590 u107 107),Z754,Z754⟩,⟨Z1484,Z5298,Z1484,Z1484⟩,⟨Z2602,Z6757,Z2602,Z2602⟩,⟨Z3656,Z7267,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3666,Z7275,(R u1 Z4 1)⟩,⟨Z772,(R Z4602 u107 107),Z772,Z772⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z5305 u124 124),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2613,Z6764,Z2613,Z2613⟩⟩,⟨⟨Z194,Z3875,(R Z7459 u52 52),Z194⟩,⟨(R u84 Z945 84),(R Z4794 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1700 65),Z5427,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2852,(R Z6861 u52 52),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z368 71),Z4191,(R Z7725 u52 52),(R u71 Z368 71)⟩,⟨(R u94 Z1107 94),Z4932,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1977,Z5573,Z1977,Z1977⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6977,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z621,Z4349,Z621,Z621⟩,⟨(R u121 Z1277 121),Z5047,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2304 46),(R Z5808 u107 107),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3496,(R Z7143 u52 52),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3749,Z7325,(R u65 Z23 65)⟩,⟨(R u1 Z819 1),(R Z4643 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1559,Z5332,Z1559,Z1559⟩,⟨Z2649,Z6790,Z2649,Z2649⟩⟩,⟨⟨(R u102 Z288 102),(R Z3988 u76 76),Z7532,(R u102 Z288 102)⟩,⟨(R u84 Z1007 84),(R (R Z4817 u76 76) u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1757 102),(R Z5451 u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2878,Z6890,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z424 65),Z4232,(R (R Z7766 u28 28) u52 52),(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),Z4953,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),(R Z5619 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3341,Z7040,Z3341,Z3341⟩⟩,⟨⟨Z652,Z4397,Z652,Z652⟩,⟨Z1341,(R Z5206 u124 124),Z1341,Z1341⟩,⟨(R Z2423 u48 48),Z5857,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3534,Z7181,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3787,(R Z7381 u52 52),(R u1 Z42 1)⟩,⟨Z864,(R Z4714 u124 124),Z864,Z864⟩,⟨Z1600,(R Z5357 u100 100),Z1600,Z1600⟩,⟨(R u84 Z2699 84),Z6811,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4038 u76 76),(R Z7596 u28 28),(R u71 Z319 71)⟩,⟨Z1023,(R (R Z4843 u76 76) u100 100),Z1023,Z1023⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5497 u124 124),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z2941 57),(R Z6907 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4268 u100 100),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1196,Z4976,Z1196,Z1196⟩,⟨(R u112 (R u102 Z2071 102) 112),(R Z5648 u124 124),(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,⟨Z3386,Z7069,Z3386,Z3386⟩⟩,⟨⟨(R u94 Z686 94),Z4440,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1378,Z5231,Z1378,Z1378⟩,⟨(R u57 Z2509 57),Z6724,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,Z7204,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,Z7436,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z903 84),(R Z4768 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u94 Z1646 94),Z5403,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6836,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4074 u100 100),Z7673,(R u7 Z336 7)⟩,⟨Z1072,(R Z4890 u76 76),Z1072,Z1072⟩,⟨(R u102 Z1899 102),(R Z5527 u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z3032 57),(R Z6936 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4304,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u84 Z1227 84),(R (R Z5000 u100 100) u124 124),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z5696 u100 100) u124 124),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3443,Z7102,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),(R Z4484 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5277 u107 107),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨Z2556,Z6745,Z2556,Z2556⟩,⟨Z3619,(R Z7246 u52 52),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3691,Z7293,(R u1 Z11 1)⟩,⟨(R Z782 u48 48),(R Z4610 u107 107),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5314,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2633,Z6771,Z2633,Z2633⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3915,(R Z7466 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z952 84),(R Z4799 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1706,(R Z5434 u107 107),Z1706,Z1706⟩,⟨(R u127 Z2856 127),(R Z6867 u52 52),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z387,Z4196,(R (R Z7739 u28 28) u52 52),Z387⟩,⟨Z1114,Z4937,Z1114,Z1114⟩,⟨(R u7 Z1987 7),(R Z5579 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3318,(R Z6990 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z631,Z4355,Z631,Z631⟩,⟨Z1288,(R Z5052 u124 124),Z1288,Z1288⟩,⟨Z2334,(R (R Z5814 u107 107) u124 124),Z2334,Z2334⟩,⟨Z3503,Z7153,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,Z7337,(R u65 Z29 65)⟩,⟨(R u1 Z827 1),Z4679,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1579 u63 63),Z5337,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2656,Z6795,Z2656,Z2656⟩⟩,⟨⟨(R u102 Z293 102),(R Z3998 u76 76),(R Z7550 u52 52),(R u102 Z293 102)⟩,⟨(R u84 Z1011 84),(R Z4822 u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1768,(R Z5476 u107 107),Z1768,Z1768⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6894,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4240,Z7777,(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),Z4960,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),(R (R Z5623 u107 107) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3355,Z7046,Z3355,Z3355⟩⟩,⟨⟨Z657,Z4411,Z657,Z657⟩,⟨(R Z1362 u28 28),(R Z5213 u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u112 Z2429 112),(R Z5866 u124 124),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3548,Z7189,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3805,Z7404,(R u65 Z62 65)⟩,⟨Z881,(R Z4734 u76 76),Z881,Z881⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5361 u100 100) u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2735,Z6818,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z324 71),Z4053,Z7609,(R u71 Z324 71)⟩,⟨Z1044,(R (R (R Z4847 u76 76) u100 100) u124 124),Z1044,Z1044⟩,⟨Z1825,Z5503,Z1825,Z1825⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6912,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z487 u76 76),Z4281,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1205 u20 20),Z4983,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2095 57),(R (R Z5675 u100 100) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3413,Z7074,Z3413,Z3413⟩⟩,⟨⟨(R u94 Z695 94),Z4453,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1386,(R Z5238 u107 107),Z1386,Z1386⟩,⟨(R u57 Z2518 57),Z6731,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,(R Z7217 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3840,Z7441,(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,(R Z4776 u76 76),Z909,Z909⟩,⟨(R u1 Z1663 1),Z5408,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2826,(R Z6841 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z340 7),Z4089,(R Z7691 u28 28),(R u7 Z340 7)⟩,⟨Z1076,(R Z4895 u76 76),Z1076,Z1076⟩,⟨(R u102 Z1905 102),(R Z5551 u107 107),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6947,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z545 u107 107),Z4313,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 Z1239 57),(R Z5025 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2206,(R Z5702 u100 100),Z2206,Z2206⟩,⟨Z3449,(R Z7118 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z740 71),(R Z4492 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5282 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6749,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3641,(R Z7252 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,Z7300,(R u1 Z15 1)⟩,⟨Z798,Z4627,Z798,Z798⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5321,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R Z2638 u52 52),Z6779,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3967 u124 124),Z7474,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z997 84),(R Z4805 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5439,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u127 Z2862 127),(R Z6876 u52 52),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4206 u100 100),(R (R Z7746 u28 28) u52 52),(R u1 Z396 1)⟩,⟨Z1129,(R Z4943 u107 107),Z1129,Z1129⟩,⟨(R u7 Z1995 7),(R (R Z5589 u100 100) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3325,(R (R Z6999 u28 28) u52 52),Z3325,Z3325⟩⟩,⟨⟨Z638,Z4371,Z638,Z638⟩,⟨(R (R Z1312 u28 28) u58 58),Z5195,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5826 u124 124),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3519,(R Z7161 u52 52),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R Z7351 u52 52),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R Z4687 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u127 Z1589 127),Z5344,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2660,Z6801,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z306 7),(R Z4017 u76 76),Z7581,(R u7 Z306 7)⟩,⟨(R u84 Z1015 84),(R Z4830 u76 76),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1779,Z5482,Z1779,Z1779⟩,⟨Z2923,(R Z6899 u52 52),Z2923,Z2923⟩⟩,⟨⟨Z443,(R Z4248 u124 124),Z7809,Z443⟩,⟨(R u71 Z1169 71),(R Z4964 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2052 u38 38) u48 48),Z5629,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3373,Z7054,Z3373,Z3373⟩⟩,⟨⟨(R u46 Z667 46),(R Z4422 u100 100),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1366 u28 28),Z5218,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z6715,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3566,Z7193,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3822,Z7416,(R u65 Z66 65)⟩,⟨(R Z885 u20 20),(R Z4738 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u94 Z1633 94),(R Z5386 u107 107),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6823,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4059,(R Z7616 u52 52),(R u71 Z328 71)⟩,⟨Z1050,(R (R Z4872 u76 76) u107 107),Z1050,Z1050⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5512 u107 107),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u121 Z2961 121),Z6918,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z500,Z4291,Z500,Z500⟩,⟨(R u84 Z1215 84),Z4988,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5681 u100 100),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3425,(R Z7080 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),(R Z4462 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1390,Z5243,Z1390,Z1390⟩,⟨(R u121 Z2538 121),Z6735,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3610,Z7224,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z141,Z3859,(R Z7445 u28 28),Z141⟩,⟨Z932,(R (R Z4782 u76 76) u124 124),Z932,Z932⟩,⟨(R u1 Z1672 1),(R Z5413 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2832,(R (R Z6846 u28 28) u52 52),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z344 7),Z4104,Z7705,(R u7 Z344 7)⟩,⟨Z1088,Z4921,Z1088,Z1088⟩,⟨(R u102 Z1954 102),(R Z5556 u107 107),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6958,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z557,(R Z4322 u100 100),Z557,Z557⟩,⟨(R u57 Z1248 57),Z5031,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u44 44),(R Z5791 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3470,(R Z7126 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z748 71),(R Z4504 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u94 Z1476 94),Z5288,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2589,Z6753,Z2589,Z2589⟩,⟨Z3647,Z7258,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,Z7313,(R u65 Z19 65)⟩,⟨(R Z805 u76 76),Z4635,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1554,(R Z5325 u124 124),Z1554,Z1554⟩,⟨Z2644,Z6785,Z2644,Z2644⟩⟩,⟨⟨(R Z270 u38 38),(R Z3984 u76 76),Z7506,(R Z270 u38 38)⟩,⟨(R u84 Z1003 84),(R Z4810 u76 76),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u102 Z1744 102),(R Z5446 u100 100),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u127 Z2866 127),Z6886,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4220 u107 107),(R Z7753 u28 28),(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),Z4948,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),(R Z5594 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3333,(R Z7020 u52 52),Z3333,Z3333⟩⟩,⟨⟨Z647,(R Z4387 u107 107),Z647,Z647⟩,⟨(R u94 Z1326 94),Z5202,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),(R Z5835 u124 124),(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48)⟩,⟨Z3527,Z7173,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3782,(R (R Z7360 u28 28) u52 52),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R Z4702 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u127 Z1594 127),Z5349,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2664,Z6807,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z315 7),(R Z4026 u76 76),(R Z7591 u28 28),(R u7 Z315 7)⟩,⟨(R u84 Z1019 84),(R Z4835 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1791,(R Z5486 u124 124),Z1791,Z1791⟩,⟨(R Z2929 u128 128),Z6903,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z457,Z4260,(R Z7825 u52 52),Z457⟩,⟨(R u71 Z1175 71),Z4971,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u112 (R u102 Z2058 102) 112),Z5640,(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,⟨Z3380,Z7062,Z3380,Z3380⟩⟩,⟨⟨Z680,(R Z4435 u107 107),Z680,Z680⟩,⟨Z1373,(R Z5226 u107 107),Z1373,Z1373⟩,⟨(R u112 (R u108 Z2487 108) 112),Z6719,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3572,Z7199,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,Z7423,(R u65 Z70 65)⟩,⟨(R u84 Z892 84),(R Z4746 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1638,Z5392,Z1638,Z1638⟩,⟨Z2761,(R Z6829 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z332 71),Z4067,(R Z7647 u28 28),(R u71 Z332 71)⟩,⟨Z1058,(R Z4879 u76 76),Z1058,Z1058⟩,⟨(R Z1893 u38 38),(R Z5519 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3018,Z6925,Z3018,Z3018⟩⟩,⟨⟨Z517,Z4298,Z517,Z517⟩,⟨Z1222,(R Z4996 u100 100),Z1222,Z1222⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5685 u100 100) u124 124),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3433,Z7090,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4478 u100 100) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1421,(R Z5250 u100 100),Z1421,Z1421⟩,⟨(R u121 Z2547 121),Z6740,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,(R Z7238 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z163,Z3863,(R Z7450 u28 28),Z163⟩,⟨(R Z941 u20 20),(R (R Z4787 u76 76) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1692 65),(R Z5422 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2848,Z6851,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z364 71),(R Z4113 u124 124),Z7713,(R u71 Z364 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4925 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5562,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u127 Z3256 127),(R Z6972 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4340,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u121 Z1270 121),Z5042,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2295,(R Z5802 u107 107),Z2295,Z2295⟩,⟨Z3488,(R Z7134 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z758,(R Z4592 u107 107),Z758,Z758⟩,⟨Z1485,Z5299,Z1485,Z1485⟩,⟨(R (R Z2607 u118 118) u122 122),Z6758,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3658,Z7269,Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R Z7276 u52 52),(R u1 Z5 1)⟩,⟨Z775,(R Z4603 u107 107),Z775,Z775⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5308 u124 124),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2626,Z6766,Z2626,Z2626⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,Z7461,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z947 84),(R Z4795 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1701 65),Z5428,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2853 127),Z6863,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4192,(R Z7734 u28 28),(R u71 Z369 71)⟩,⟨Z1108,Z4933,Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z5574,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z6980 u52 52),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z623,Z4351,Z623,Z623⟩,⟨(R u121 Z1279 121),Z5048,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2310,(R (R Z5809 u107 107) u124 124),Z2310,Z2310⟩,⟨Z3498,Z7145,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3750,Z7332,(R u65 Z25 65)⟩,⟨(R u1 Z821 1),(R Z4644 u124 124),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1574,Z5334,Z1574,Z1574⟩,⟨Z2651,(R Z6791 u52 52),Z2651,Z2651⟩⟩,⟨⟨(R u102 Z289 102),(R Z3990 u76 76),Z7539,(R u102 Z289 102)⟩,⟨(R u84 Z1008 84),(R Z4818 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u106 Z1758 106),(R (R Z5452 u100 100) u124 124),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2888,(R Z6891 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z427 65),Z4235,(R (R Z7768 u28 28) u52 52),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),(R Z4954 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),(R Z5620 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3351,Z7042,Z3351,Z3351⟩⟩,⟨⟨Z653,Z4399,Z653,Z653⟩,⟨Z1355,Z5208,Z1355,Z1355⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z5858 u124 124),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3545,Z7182,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,(R Z7386 u52 52),(R u1 Z43 1)⟩,⟨Z869,(R Z4715 u124 124),Z869,Z869⟩,⟨Z1606,(R Z5358 u100 100),Z1606,Z1606⟩,⟨(R u84 Z2705 84),Z6813,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4041 u76 76) u124 124),Z7598,(R u71 Z320 71)⟩,⟨Z1027,(R (R Z4844 u76 76) u100 100),Z1027,Z1027⟩,⟨(R Z1817 u107 107),Z5499,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2945 57),Z6909,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4277 u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1197,(R Z4977 u124 124),Z1197,Z1197⟩,⟨(R u102 Z2072 102),(R Z5650 u124 124),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3388,Z7070,Z3388,Z3388⟩⟩,⟨⟨Z689,Z4447,Z689,Z689⟩,⟨Z1379,Z5232,Z1379,Z1379⟩,⟨(R u57 Z2512 57),Z6726,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,Z7208,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,Z7437,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z904 84),(R Z4769 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1649,Z5404,Z1649,Z1649⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6837 u52 52),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4075 u100 100),(R Z7676 u52 52),(R u7 Z337 7)⟩,⟨Z1073,(R Z4891 u76 76),Z1073,Z1073⟩,⟨(R u102 Z1900 102),(R Z5528 u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z3033 57),Z6939,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4306 u124 124),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1228,(R Z5021 u107 107),Z1228,Z1228⟩,⟨Z2200,(R Z5698 u100 100),Z2200,Z2200⟩,⟨Z3445,(R Z7105 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z733 71),(R Z4489 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1447,(R Z5279 u107 107),Z1447,Z1447⟩,⟨Z2560,(R Z6746 u52 52),Z2560,Z2560⟩,⟨Z3620,(R Z7248 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3692,Z7294,(R u1 Z12 1)⟩,⟨(R Z783 u48 48),(R Z4612 u107 107),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z5315 u100 100),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R Z2634 u52 52),Z6772,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3927 u100 100),Z7469,(R u71 (R u65 Z221 65) 71)⟩,⟨Z958,(R Z4800 u76 76),Z958,Z958⟩,⟨Z1712,Z5435,Z1712,Z1712⟩,⟨Z2858,Z6868,Z2858,Z2858⟩⟩,⟨⟨(R u1 Z389 1),Z4199,(R Z7741 u28 28),(R u1 Z389 1)⟩,⟨(R u94 Z1116 94),Z4938,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u7 Z1990 7),Z5581,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3319,(R Z6993 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z632,Z4356,Z632,Z632⟩,⟨Z1296,(R Z5054 u124 124),Z1296,Z1296⟩,⟨Z2336,Z5823,Z2336,Z2336⟩,⟨Z3505,Z7155,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R Z7341 u52 52),(R u65 Z30 65)⟩,⟨(R u1 Z828 1),Z4683,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u127 Z1583 127),(R Z5338 u124 124),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2657,(R Z6796 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z294,(R (R Z4002 u76 76) u100 100),Z7558,Z294⟩,⟨(R u84 Z1012 84),(R Z4823 u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1770,(R Z5477 u107 107),Z1770,Z1770⟩,⟨Z2910,Z6895,Z2910,Z2910⟩⟩,⟨⟨Z436,(R Z4245 u124 124),(R Z7780 u52 52),Z436⟩,⟨(R u71 Z1163 71),Z4961,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,Z5626,Z2030,Z2030⟩,⟨Z3357,Z7048,Z3357,Z3357⟩⟩,⟨⟨(R u46 Z659 46),(R Z4414 u124 124),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1363 u28 28),Z5214,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z5869 u124 124),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3550,Z7190,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3806,Z7406,(R u65 Z63 65)⟩,⟨Z882,(R Z4735 u76 76),Z882,Z882⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5382 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6819 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4055,Z7612,(R u71 Z325 71)⟩,⟨Z1046,(R (R Z4868 u76 76) u107 107),Z1046,Z1046⟩,⟨Z1831,(R Z5504 u124 124),Z1831,Z1831⟩,⟨(R u121 Z2955 121),Z6914,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z496,Z4282,Z496,Z496⟩,⟨(R Z1207 u20 20),Z4985,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2097 57),(R (R Z5676 u100 100) u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3415,Z7075,Z3415,Z3415⟩⟩,⟨⟨(R Z700 u110 110),Z4455,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1387,Z5239,Z1387,Z1387⟩,⟨(R u57 Z2521 57),Z6732,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3606,Z7219,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3841,(R Z7442 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,(R Z4778 u76 76),Z915,Z915⟩,⟨(R u1 Z1666 1),Z5409,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2828,(R Z6842 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z341 7),Z4099,(R Z7692 u28 28),(R u7 Z341 7)⟩,⟨Z1077,(R (R Z4896 u76 76) u124 124),Z1077,Z1077⟩,⟨Z1911,(R Z5553 u107 107),Z1911,Z1911⟩,⟨(R u121 Z3059 121),Z6950,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z547,Z4315,Z547,Z547⟩,⟨(R u57 Z1242 57),(R Z5026 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R (R Z5703 u100 100) u124 124),Z2207,Z2207⟩,⟨Z3452,Z7121,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z742 71),(R Z4494 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5283 u107 107) u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6750,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3642,(R Z7254 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,Z7301,(R u1 Z16 1)⟩,⟨(R u112 Z799 112),Z4628,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5322,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2640,Z6780,Z2640,Z2640⟩⟩,⟨⟨Z247,(R Z3974 u76 76),(R Z7481 u52 52),Z247⟩,⟨(R u84 Z998 84),(R Z4807 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5440,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2863,(R Z6881 u52 52),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z398 1),(R Z4208 u100 100),(R Z7749 u28 28),(R u1 Z398 1)⟩,⟨(R u7 Z1132 7),Z4944,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R Z5590 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3326,Z7002,Z3326,Z3326⟩⟩,⟨⟨Z641,(R Z4374 u100 100),Z641,Z641⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5196 u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5830 u124 124),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3521,Z7164,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,(R Z7355 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R Z4688 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1590,Z5346,Z1590,Z1590⟩,⟨Z2661,Z6803,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z308 7),(R Z4018 u76 76),(R Z7588 u28 28),(R u7 Z308 7)⟩,⟨(R u84 Z1016 84),(R Z4832 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1787,Z5483,Z1787,Z1787⟩,⟨(R (R Z2925 u118 118) u128 128),Z6900,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z446,Z4253,(R Z7810 u52 52),Z446⟩,⟨(R u71 Z1171 71),Z4966,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2053 u38 38),(R Z5630 u124 124),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3375,Z7056,Z3375,Z3375⟩⟩,⟨⟨(R u46 Z670 46),(R Z4423 u100 100),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1368,Z5219,Z1368,Z1368⟩,⟨(R u127 Z2441 127),Z6716,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3568,Z7194,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,Z7418,(R u65 Z67 65)⟩,⟨(R Z887 u20 20),(R (R Z4739 u76 76) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u94 Z1634 94),(R Z5387 u107 107),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R Z2745 u61 61),Z6824,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4060,Z7624,(R u71 Z329 71)⟩,⟨Z1053,(R (R (R Z4874 u76 76) u107 107) u124 124),Z1053,Z1053⟩,⟨(R (R Z1844 u44 44) u52 52),Z5513,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z2962 121),Z6919,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z503,Z4292,Z503,Z503⟩,⟨Z1217,(R Z4989 u124 124),Z1217,Z1217⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5682 u100 100),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3427,Z7082,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z713 7),(R Z4463 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1391,Z5244,Z1391,Z1391⟩,⟨(R u121 Z2541 121),Z6737,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,Z7227,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z156,Z3860,(R Z7446 u28 28),Z156⟩,⟨Z935,(R Z4784 u76 76),Z935,Z935⟩,⟨(R u1 Z1674 1),(R Z5415 u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2837,(R Z6847 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z361 71),Z4105,Z7707,(R u71 Z361 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4922,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z1957 102),(R (R Z5557 u107 107) u124 124),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6961 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4334 u107 107),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u57 Z1254 57),Z5032,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2212 u44 44),(R Z5792 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3471,(R Z7128 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4506 u100 100) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u94 Z1479 94),Z5289,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2590,(R Z6754 u28 28),Z2590,Z2590⟩,⟨Z3649,Z7262,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,Z7314,(R u65 Z20 65)⟩,⟨Z811,Z4636,Z811,Z811⟩,⟨Z1555,Z5327,Z1555,Z1555⟩,⟨Z2645,Z6786,Z2645,Z2645⟩⟩,⟨⟨(R Z271 u38 38),(R Z3985 u76 76),(R Z7510 u52 52),(R Z271 u38 38)⟩,⟨(R u84 Z1004 84),(R (R Z4811 u76 76) u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u106 Z1746 106),(R Z5448 u100 100),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u127 Z2868 127),Z6887,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4223,(R Z7760 u28 28),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),Z4949,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),(R Z5595 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3335,(R Z7025 u52 52),Z3335,Z3335⟩⟩,⟨⟨Z649,Z4390,Z649,Z649⟩,⟨Z1328,Z5203,Z1328,Z1328⟩,⟨Z2401,Z5853,Z2401,Z2401⟩,⟨Z3528,Z7176,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,Z7370,(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R Z4703 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u127 Z1595 127),(R Z5350 u124 124),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2665,(R Z6808 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z316 7),(R Z4028 u76 76),(R Z7592 u28 28),(R u7 Z316 7)⟩,⟨(R u84 Z1020 84),(R (R Z4836 u76 76) u124 124),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5494,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6904,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R Z462 u42 42),Z4263,(R Z7830 u52 52),(R Z462 u42 42)⟩,⟨Z1182,Z4973,Z1182,Z1182⟩,⟨(R u102 Z2059 102),(R Z5641 u124 124),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3382,Z7065,Z3382,Z3382⟩⟩,⟨⟨(R u94 Z681 94),(R Z4436 u107 107),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1375,Z5227,Z1375,Z1375⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6720,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3574,(R Z7200 u52 52),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,Z7427,(R u65 Z71 65)⟩,⟨(R u84 Z894 84),(R Z4747 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1640,Z5393,Z1640,Z1640⟩,⟨Z2764,Z6831,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z333 71),Z4068,(R (R Z7650 u28 28) u52 52),(R u71 Z333 71)⟩,⟨Z1064,(R Z4880 u76 76),Z1064,Z1064⟩,⟨(R Z1894 u38 38),(R (R Z5523 u100 100) u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z3020 57),Z6926,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z518,Z4299,Z518,Z518⟩,⟨Z1224,(R Z4997 u100 100),Z1224,Z1224⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5693 u100 100),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3437,Z7096,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4479 u100 100) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1422 84),(R Z5252 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2548 121),Z6741,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,Z7240,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3864,(R (R Z7451 u28 28) u52 52),(R Z164 u20 20)⟩,⟨(R Z942 u20 20),(R (R Z4790 u76 76) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1694 65),Z5423,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2849 u63 63),Z6856,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4114 u124 124),Z7715,(R u71 Z365 71)⟩,⟨Z1103,(R Z4928 u107 107),Z1103,Z1103⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z5563,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u127 Z3257 127),Z6973,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z599,Z4345,Z599,Z599⟩,⟨(R u121 Z1271 121),Z5043,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2296 46),(R Z5803 u107 107),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3489,(R (R Z7135 u28 28) u52 52),Z3489,Z3489⟩⟩,⟨⟨Z761,(R Z4598 u107 107),Z761,Z761⟩,⟨Z1487,Z5300,Z1487,Z1487⟩,⟨(R (R Z2608 u118 118) u122 122),Z6759,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3661,(R Z7270 u52 52),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R Z7285 u52 52),(R u1 Z6 1)⟩,⟨Z779,(R Z4604 u107 107),Z779,Z779⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5310 u124 124),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2629,Z6767,Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3895 u76 76),Z7463,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z948 84),(R Z4796 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1703 65),(R Z5429 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2854,Z6864,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z370 71),Z4193,(R Z7735 u28 28),(R u71 Z370 71)⟩,⟨(R u94 Z1110 94),Z4934,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1984 7),(R Z5575 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z6982 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z625,Z4352,Z625,Z625⟩,⟨(R u121 Z1280 121),(R Z5049 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2313,(R Z5811 u107 107),Z2313,Z2313⟩,⟨Z3500,Z7149,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3752,(R Z7333 u28 28),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z4675,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1577 u63 63),Z5335,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2652,Z6793,Z2652,Z2652⟩⟩,⟨⟨(R u102 Z291 102),(R Z3994 u76 76),Z7541,(R u102 Z291 102)⟩,⟨(R u84 Z1009 84),(R Z4820 u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1765,(R Z5473 u107 107),Z1765,Z1765⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6892,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4236,Z7769,(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),(R Z4957 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),(R Z5621 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3352,(R Z7043 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z654,Z4403,Z654,Z654⟩,⟨Z1358,Z5209,Z1358,Z1358⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z5860 u124 124),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3546,Z7185,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3801,Z7399,(R u1 Z44 1)⟩,⟨Z871,(R Z4716 u124 124),Z871,Z871⟩,⟨Z1614,(R Z5359 u100 100),Z1614,Z1614⟩,⟨(R (R Z2713 u100 100) u124 124),Z6815,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4042 u76 76) u124 124),Z7605,(R u71 Z321 71)⟩,⟨Z1030,(R (R Z4845 u76 76) u100 100),Z1030,Z1030⟩,⟨Z1819,Z5500,Z1819,Z1819⟩,⟨(R u57 Z2946 57),Z6910,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u106 Z485 106),(R Z4278 u107 107),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1202,(R Z4979 u100 100),Z1202,Z1202⟩,⟨(R u112 Z2076 112),(R (R Z5672 u100 100) u107 107),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3390,Z7071,Z3390,Z3390⟩⟩,⟨⟨(R u94 Z690 94),Z4448,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1384,(R Z5233 u124 124),Z1384,Z1384⟩,⟨(R u57 Z2515 57),Z6728,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3594,Z7210,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,Z7438,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z905 84),(R Z4770 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1657 u128 128),Z5405,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2771 u125 125),(R Z6839 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4086 u107 107),(R Z7689 u28 28),(R u7 Z338 7)⟩,⟨Z1074,(R (R Z4892 u76 76) u124 124),Z1074,Z1074⟩,⟨(R u102 Z1902 102),(R Z5529 u100 100),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z3034 57),Z6941,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4307 u124 124),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1232,(R Z5023 u107 107),Z1232,Z1232⟩,⟨Z2202,(R Z5699 u100 100),Z2202,Z2202⟩,⟨Z3446,(R Z7108 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z736 71),(R Z4490 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1461,(R Z5280 u107 107),Z1461,Z1461⟩,⟨Z2570,Z6747,Z2570,Z2570⟩,⟨Z3633,(R Z7249 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3694,Z7295,(R u1 Z13 1)⟩,⟨(R u112 Z788 112),(R (R Z4614 u107 107) u124 124),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z5318 u107 107),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R Z2635 u52 52),Z6773,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3939 u107 107),Z7471,(R u71 (R u65 Z231 65) 71)⟩,⟨Z961,(R (R Z4801 u76 76) u100 100),Z961,Z961⟩,⟨Z1715,Z5437,Z1715,Z1715⟩,⟨(R u127 Z2859 127),(R Z6872 u52 52),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4200,(R Z7743 u28 28),(R u1 Z392 1)⟩,⟨(R u94 Z1119 94),Z4939,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u7 Z1992 7),(R Z5582 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3321,(R Z6994 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z635,Z4359,Z635,Z635⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5193,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2339,Z5824,Z2339,Z2339⟩,⟨Z3506,(R Z7156 u52 52),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,Z7346,(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z4684,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u127 Z1586 127),(R Z5340 u100 100),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2658,Z6798,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4004 u76 76) u100 100),(R Z7568 u28 28),(R u7 Z304 7)⟩,⟨(R u84 Z1013 84),(R (R Z4824 u76 76) u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1771,(R Z5478 u107 107),Z1771,Z1771⟩,⟨Z2911,Z6896,Z2911,Z2911⟩⟩,⟨⟨Z440,(R Z4246 u124 124),Z7800,Z440⟩,⟨(R u71 Z1165 71),Z4962,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2036,Z5627,Z2036,Z2036⟩,⟨Z3359,Z7050,Z3359,Z3359⟩⟩,⟨⟨Z663,(R Z4415 u124 124),Z663,Z663⟩,⟨(R Z1364 u28 28),Z5216,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u112 Z2431 112),Z6713,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3563,Z7191,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3809,(R Z7413 u28 28),(R u65 Z64 65)⟩,⟨Z883,(R Z4736 u76 76),Z883,Z883⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5384 u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6821,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4056,Z7613,(R u71 Z326 71)⟩,⟨Z1047,(R (R Z4870 u76 76) u107 107),Z1047,Z1047⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5506 u124 124),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z2956 121),(R Z6915 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z497,Z4283,Z497,Z497⟩,⟨(R u84 Z1209 84),Z4986,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2099 57),(R (R Z5677 u100 100) u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3422,Z7077,Z3422,Z3422⟩⟩,⟨⟨Z705,Z4457,Z705,Z705⟩,⟨Z1388,Z5241,Z1388,Z1388⟩,⟨(R u57 Z2524 57),Z6733,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3608,Z7220,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,Z7443,(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R Z4779 u76 76),Z917,Z917⟩,⟨(R u1 Z1668 1),(R Z5410 u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2829,(R Z6843 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z342 7),Z4100,(R (R Z7695 u28 28) u52 52),(R u7 Z342 7)⟩,⟨Z1079,(R (R Z4899 u76 76) u124 124),Z1079,Z1079⟩,⟨Z1923,(R Z5554 u107 107),Z1923,Z1923⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6953,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z548,Z4316,Z548,Z548⟩,⟨(R u57 Z1244 57),(R (R Z5027 u107 107) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2208,(R (R Z5705 u100 100) u124 124),Z2208,Z2208⟩,⟨Z3456,Z7122,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z745 71),(R Z4498 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5286,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6751,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3644,(R (R Z7255 u28 28) u52 52),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3735,(R Z7305 u52 52),(R u1 Z17 1)⟩,⟨(R u112 Z800 112),Z4631,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u94 Z1547 94),Z5323,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2642,Z6782,Z2642,Z2642⟩⟩,⟨⟨Z268,(R Z3976 u76 76),(R Z7491 u28 28),Z268⟩,⟨(R u84 Z1000 84),(R Z4808 u76 76),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5441 u124 124),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2864,Z6884,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z401 1),(R Z4218 u107 107),(R Z7751 u28 28),(R u1 Z401 1)⟩,⟨(R u7 Z1135 7),Z4946,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R Z5592 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3327,(R Z7014 u52 52),Z3327,Z3327⟩⟩,⟨⟨Z644,(R Z4376 u100 100),Z644,Z644⟩,⟨(R u94 Z1315 94),(R Z5199 u107 107),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5832,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3522,(R Z7165 u52 52),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,(R Z7356 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),Z4695,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1591,Z5347,Z1591,Z1591⟩,⟨Z2662,(R Z6804 u52 52),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z312 7),(R Z4019 u76 76),(R Z7589 u28 28),(R u7 Z312 7)⟩,⟨(R u84 Z1017 84),(R Z4833 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1788,Z5484,Z1788,Z1788⟩,⟨(R (R Z2926 u118 118) u128 128),Z6901,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z452,Z4255,(R Z7815 u52 52),Z452⟩,⟨(R u71 Z1172 71),(R Z4967 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2054 u38 38) u48 48),Z5638,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z3376,Z7057,Z3376,Z3376⟩⟩,⟨⟨(R Z673 u30 30),(R Z4424 u100 100),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1369,(R Z5220 u124 124),Z1369,Z1369⟩,⟨(R u127 Z2443 127),Z6717,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3569,Z7195,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,Z7420,(R u65 Z68 65)⟩,⟨(R Z888 u20 20),(R Z4743 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u94 Z1635 94),(R (R Z5388 u107 107) u124 124),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2757,Z6826,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z330 71),Z4064,(R Z7641 u52 52),(R u71 Z330 71)⟩,⟨Z1054,(R Z4877 u76 76),Z1054,Z1054⟩,⟨Z1871,Z5515,Z1871,Z1871⟩,⟨(R u121 Z2963 121),Z6920,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z514,Z4295,Z514,Z514⟩,⟨(R u84 Z1220 84),(R (R Z4993 u100 100) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2126 121),(R Z5683 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3428,Z7084,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z714 7),(R Z4464 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1392,(R Z5245 u124 124),Z1392,Z1392⟩,⟨(R u121 Z2542 121),(R Z6738 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3612,Z7231,Z3612,Z3612⟩⟩⟩,⟨⟨⟨Z159,Z3861,(R Z7447 u28 28),Z159⟩,⟨(R Z938 u20 20),(R Z4785 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u1 Z1675 1),Z5418,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2838,Z6848,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z362 71),Z4107,Z7709,(R u71 Z362 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4923,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z1963 102),Z5560,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u127 Z3254 127),Z6964,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4335 u107 107),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u121 Z1265 121),Z5033,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2213 u44 44),(R Z5793 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3472,(R Z7130 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4508 u100 100) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u94 Z1481 94),(R Z5290 u124 124),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2596,Z6756,Z2596,Z2596⟩,⟨Z3651,Z7265,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3742,Z7320,(R u65 Z21 65)⟩,⟨(R u1 Z814 1),Z4639,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1556,(R Z5328 u100 100),Z1556,Z1556⟩,⟨Z2646,Z6787,Z2646,Z2646⟩⟩,⟨⟨(R Z272 u38 38),(R Z3986 u76 76),(R Z7520 u52 52),(R Z272 u38 38)⟩,⟨(R u84 Z1005 84),(R Z4813 u76 76),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5449 u100 100),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u127 Z2869 127),Z6888,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4224,(R (R Z7761 u28 28) u52 52),(R u65 Z421 65)⟩,⟨(R u7 Z1143 7),(R Z4950 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),(R (R Z5596 u100 100) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3337,Z7038,Z3337,Z3337⟩⟩,⟨⟨Z650,Z4391,Z650,Z650⟩,⟨(R u94 Z1331 94),Z5204,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2412,Z5854,Z2412,Z2412⟩,⟨Z3530,(R Z7178 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3784,Z7377,(R u1 Z40 1)⟩,⟨(R u65 Z856 65),(R Z4704 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u127 Z1597 127),(R (R Z5354 u100 100) u107 107),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2693,Z6809,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z317 7),(R Z4030 u76 76),(R Z7594 u28 28),(R u7 Z317 7)⟩,⟨(R u84 Z1021 84),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1814 u100 100),Z5495,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2939 57),Z6905,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z465 u42 42),Z4264,(R Z7832 u52 52),(R Z465 u42 42)⟩,⟨Z1184,Z4974,Z1184,Z1184⟩,⟨(R u112 Z2064 112),Z5643,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3384,(R Z7066 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z683,Z4437,Z683,Z683⟩,⟨Z1376,Z5229,Z1376,Z1376⟩,⟨(R (R u112 (R Z2504 u110 110) 112) u128 128),(R Z6721 u28 28),(R (R u112 (R Z2504 u110 110) 112) u128 128),(R (R u112 (R Z2504 u110 110) 112) u128 128)⟩,⟨Z3579,Z7201,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z87,Z3828,Z7428,Z87⟩,⟨Z897,(R Z4748 u76 76),Z897,Z897⟩,⟨(R u94 Z1643 94),Z5394,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6832,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z334,Z4071,Z7667,Z334⟩,⟨Z1067,(R (R Z4881 u76 76) u124 124),Z1067,Z1067⟩,⟨(R Z1895 u38 38),(R Z5524 u100 100),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z3021 57),Z6931,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z519,Z4300,Z519,Z519⟩,⟨(R u84 Z1225 84),(R Z4998 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u106 Z2171 106),(R Z5694 u100 100),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3439,(R Z7097 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4480 u100 100) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1425 84),(R Z5254 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2550 121),Z6742,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3616,Z7241,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3866,(R Z7452 u28 28),(R Z166 u20 20)⟩,⟨Z943,(R Z4791 u76 76),Z943,Z943⟩,⟨(R u65 Z1695 65),Z5425,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2850 u63 63),Z6858,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4115 u124 124),(R Z7716 u52 52),(R u71 Z366 71)⟩,⟨(R u94 Z1104 94),Z4929,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5564 u124 124),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6975,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z609,Z4347,Z609,Z609⟩,⟨(R u121 Z1274 121),Z5044,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2297 46),(R Z5804 u107 107),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3491,Z7138,Z3491,Z3491⟩⟩,⟨⟨Z764,(R Z4599 u107 107),Z764,Z764⟩,⟨Z1490,(R Z5301 u124 124),Z1490,Z1490⟩,⟨(R (R Z2611 u118 118) u122 122),Z6761,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3663,Z7272,Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39339 ok39339)
