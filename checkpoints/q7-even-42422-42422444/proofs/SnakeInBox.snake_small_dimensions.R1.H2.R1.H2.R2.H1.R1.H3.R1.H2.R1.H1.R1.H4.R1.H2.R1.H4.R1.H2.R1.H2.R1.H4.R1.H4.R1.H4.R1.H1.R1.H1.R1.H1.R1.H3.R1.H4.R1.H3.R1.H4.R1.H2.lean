import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s33757 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11544002699) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 123156845821992) (lf 11476983971) (lf 11476983971)) (node (lf 14832672909) (lf 8486511196778003169364) (lf 14832672909) (lf 14832672909)) (node (lf 132507192090799) (lf 738671708118220820) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1138699) (lf 1116992771199516683) (lf 1138699) (lf 1138699)) (node (lf 1062944631225090188) (lf 125357211877476) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839052823) (lf 9150666050922397696102) (lf 5839052823) (lf 5839052823)) (node (lf 16577781943) (lf 891802891542118436) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 1035951068658057312) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 1053942375476953142) (lf 135802102669479) (lf 135802102669479)) (node (lf 105785658228184424395685918) (lf 1103478676466827296) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3277083)) (node (node (lf 8043492070650799079562) (lf 123158188490848) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235326147) (lf 1117012567241195610) (lf 15235326147) (lf 15235326147)) (node (lf 16040911075) (lf 828755799051681800) (lf 16040911075) (lf 16040911075)) (lf 3490133))) (node (node (node (lf 1138823) (lf 131951865454704) (lf 1138823) (lf 1138823)) (node (lf 125355399856260) (lf 116553870278696) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989319) (lf 8412697199984778100822) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762097385646) (lf 1071938082557263892) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 11611021453) (lf 136352327729163) (lf 11611021453) (lf 11611021453)) (node (lf 16040468655) (lf 1008922876307046484) (lf 16040468655) (lf 16040468655)) (node (lf 9076798001593970114710) (lf 1103490769484300296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310388927) (lf 828759099868315690) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10537312403) (lf 1117019160754192486) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 9150548930943806783542) (lf 16711688377) (lf 16711688377)) (node (lf 140202699579551) (lf 1103475378334548006) (lf 140202699579551) (lf 140202699579551)) (lf 3457321)) (node (node (lf 2214846487) (lf 139648446742600) (lf 2214846487) (lf 2214846487)) (node (lf 14295801989) (lf 963886874261880904) (lf 14295801989) (lf 14295801989)) (node (lf 16711999717) (lf 7453376393276635529224) (lf 16711999717) (lf 16711999717)) (lf 3424613))) (node (node (node (lf 1409392645) (lf 128652189450280) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 1053959967663112232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728595) (lf 9372026971011221946454) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 882790194729222170) (lf 2007267) (lf 2007267))) (node (node (lf 1187975) (lf 136348502523976) (lf 1187975) (lf 1187975)) (node (lf 132504104607919) (lf 1053962171115716698) (lf 132504104607919) (lf 132504104607919)) (node (lf 1558297154224275530) (lf 1103503963892465676) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3482023) (lf 130854232637520) (lf 3482023) (lf 3482023))) (node (node (lf 14429642899) (lf 126454307012648) (lf 14429642899) (lf 14429642899)) (node (lf 12953575607) (lf 8855491097756464660534) (lf 12953575607) (lf 12953575607)) (node (lf 15101313184) (lf 134702925742142) (lf 15101313184) (lf 15101313184)) (lf 3359031)) (node (node (lf 12819095703) (lf 1117010365802020950) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 1008926169741606984) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411962059) (lf 7231790286609372577804) (lf 131407411962059) (lf 131407411962059)) (lf 3309935))) (node (node (node (lf 1105927) (lf 136350985674872) (lf 1105927) (lf 1105927)) (node (lf 129204227498147) (lf 105565331488822) (lf 129204227498147) (lf 129204227498147)) (node (lf 8043744303020015894674) (lf 8855464099248444571744) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147479) (lf 882793493264105504) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731789) (lf 981902375571374166) (lf 2214731789) (lf 2214731789)) (node (lf 1466531) (lf 1117021361992040554) (lf 1466531) (lf 1466531)) (node (lf 14832853149) (lf 134702523662358) (lf 14832853149) (lf 14832853149)) (lf 3244303)) (node (node (lf 12416458889) (lf 139649520730238) (lf 12416458889) (lf 12416458889)) (node (lf 106115691389105) (lf 1026937276158738516) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 7305586267904576503816) (lf 1876069) (lf 1876069)) (lf 3227975)) (node (node (lf 106113677893777) (lf 1080989265364385892) (lf 106113677893777) (lf 106113677893777)) (node (lf 12175328513094792527882) (lf 1144040757645852744) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1941733) (lf 7305703363693911605260) (lf 1941733) (lf 1941733)) (lf 3449251)))) (node (node (node (node (lf 155659) (lf 10470121544) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 139649520484392) (lf 15235113123) (lf 15235113123)) (node (lf 129755929673868) (lf 9371954912317672259668) (lf 129755929673868) (lf 129755929673868)) (node (lf 140203907735727) (lf 747678907372978196) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 614411) (lf 12886040648) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 139650863038590) (lf 3288719399) (lf 3288719399)) (node (lf 122609976631495) (lf 9372063014101892137072) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130745) (lf 7305703377987562766374) (lf 16712130745) (lf 16712130745))) (node (node (lf 10134659219) (lf 1117015861950873696) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 7896161326730020814902) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202833862875) (lf 1103503965234642976) (lf 140202833862875) (lf 140202833862875)) (lf 3211553)) (node (node (lf 86322065875085) (lf 131954281513072) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 1117015865776078944) (lf 14161633475) (lf 14161633475)) (node (lf 16040911047) (lf 7305703361494888349704) (lf 16040911047) (lf 16040911047)) (lf 3342681))) (node (node (node (lf 1204363) (lf 139648446816382) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 128649974579240) (lf 30239724216359) (lf 30239724216359)) (node (lf 14966972619) (lf 8412724221582542372950) (lf 14966972619) (lf 14966972619)) (node (lf 202317723713616) (lf 7305658333195195957270) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 11611119757) (lf 117656804573256) (lf 11611119757) (lf 11611119757)) (node (lf 12819226791) (lf 1117009267364134996) (lf 12819226791) (lf 12819226791)) (node (lf 6510272585) (lf 1103512759717183496) (lf 6510272585) (lf 6510272585)) (node (lf 140204243271870) (lf 1071957878195994672) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14295474325) (lf 1144042956669141003) (lf 14295474325) (lf 14295474325)) (node (lf 12819194011) (lf 8486511180285328752694) (lf 12819194011) (lf 12819194011)) (node (lf 9371954918371161129118) (lf 1103512761730449446) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3244331)) (node (node (lf 4228112411) (lf 1026937273742819412) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 1053958868151468104) (lf 1630279) (lf 1630279)) (node (lf 136355549855972) (lf 909801896888844296) (lf 136355549855972) (lf 136355549855972)) (lf 3424615))) (node (node (node (lf 4630683653) (lf 11543314439) (lf 4630683653) (lf 4630683653)) (node (lf 26940786647049) (lf 1053965465221333032) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107619411) (lf 8855446081551400173658) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 738678305187987488) (lf 2023635) (lf 2023635))) (node (node (lf 1302667) (lf 1008922871206674439) (lf 1302667) (lf 1302667)) (node (lf 132504104607889) (lf 1026943871886327904) (lf 132504104607889) (lf 132504104607889)) (node (lf 12765570287405265141786) (lf 1103469879568367636) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227913) (lf 1071961172301447230) (lf 3227913) (lf 3227913))) (node (node (lf 100615985488019) (lf 100067102130230) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115691372703) (lf 9372062982216054931510) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181475939) (lf 134705073340496) (lf 7181475939) (lf 7181475939)) (lf 3162431)) (node (node (lf 158331889238032) (lf 1053962170041974874) (lf 158331889238032) (lf 158331889238032)) (node (lf 44535120453701) (lf 1144034160575987784) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071986469458690250) (lf 8191020978444014092300) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3441009))) (node (node (node (lf 581639) (lf 105565330522123) (lf 581639) (lf 581639)) (node (lf 15771984035) (lf 1008906383632629814) (lf 15771984035) (lf 15771984035)) (node (lf 1531270608053633044) (lf 8855473106447699329120) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800631) (lf 7305658340891777351716) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473609) (lf 1035945571099918422) (lf 3288473609) (lf 3288473609)) (node (lf 169328146415636) (lf 1144050656337707128) (lf 169328146415636) (lf 169328146415636)) (node (lf 1810645) (lf 1103512760656707606) (lf 1810645) (lf 1810645)) (lf 3178773)) (node (node (lf 101165137297544) (lf 963870386285101110) (lf 101165137297544) (lf 101165137297544)) (node (lf 869299194036617376) (lf 1117009268706312276) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 195719848296484) (lf 693629114774667272) (lf 195719848296484) (lf 195719848296484)) (lf 3162443)) (node (node (lf 15100813457) (lf 1117019161895043174) (lf 15100813457) (lf 15100813457)) (node (lf 15772278987) (lf 1117024657037197384) (lf 15772278987) (lf 15772278987)) (node (lf 62129856929895) (lf 882782498147827724) (lf 62129856929895) (lf 62129856929895)) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 119857237147659) (lf 548883) (lf 548883)) (node (lf 6778331173) (lf 1116992771199516712) (lf 6778331173) (lf 6778331173)) (node (lf 1695823) (lf 8855473099850629562452) (lf 1695823) (lf 1695823)) (node (lf 140203773485263) (lf 1071957876316946452) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1663115) (lf 119859653066763) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 125355869110344) (lf 4228243499) (lf 4228243499)) (node (lf 122609976533143) (lf 1103466580228128776) (lf 122609976533143) (lf 122609976533143)) (node (lf 1941725) (lf 909828290939273254) (lf 1941725) (lf 1941725))) (node (node (lf 10403111059) (lf 1053967664244621323) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 8855392018564662329398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202833862863) (lf 134702523777060) (lf 140202833862863) (lf 140202833862863)) (lf 3227941)) (node (node (lf 121506840682637) (lf 117658213859400) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042021443) (lf 1117018064799334500) (lf 55531042021443) (lf 55531042021443)) (node (lf 15503777959) (lf 909828288926007304) (lf 15503777959) (lf 15503777959)) (lf 3473755))) (node (node (node (lf 1597587) (lf 12886007848) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 963886874261880872) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16040845519) (lf 9150593984532266614870) (lf 16040845519) (lf 16040845519)) (node (lf 16175177905) (lf 1071957876451164182) (lf 16175177905) (lf 16175177905))) (node (node (lf 385041) (lf 123154362794056) (lf 385041) (lf 385041)) (node (lf 62125695688745) (lf 1026938374328189014) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120967253) (lf 1103469879031496716) (lf 8120967253) (lf 8120967253)) (node (lf 3162371) (lf 104465953325118) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 100066027552808) (lf 1237015) (lf 1237015)) (node (lf 12752076954) (lf 9371954895824997842998) (lf 12752076954) (lf 12752076954)) (node (lf 6510338129) (lf 1103486374122078256) (lf 6510338129) (lf 6510338129)) (lf 3211569)) (node (node (lf 6375858207) (lf 1117009266290393172) (lf 6375858207) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 981902372551442504) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16644964580) (lf 5682263784414951669772) (lf 16644964580) (lf 16644964580)) (lf 3391851))) (node (node (node (lf 11074084997) (lf 116559775957003) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 1144039658134208552) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 8634112174264247173210) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 747685504442744864) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 1026937269984591883) (lf 1433735) (lf 1433735)) (node (lf 8855301943827497320592) (lf 1117015864433901664) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245001371) (lf 134702523645972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 999907975236288582) (lf 3178765) (lf 3178765))) (node (node (lf 10134659209) (lf 117659288174678) (lf 10134659209) (lf 10134659209)) (node (lf 12819292335) (lf 125357211287624) (lf 12819292335) (lf 12819292335)) (node (lf 15369789635) (lf 7231754255613330292744) (lf 15369789635) (lf 15369789635)) (lf 3350935)) (node (node (lf 10805829789) (lf 1026943870812586080) (lf 10805829789) (lf 10805829789)) (node (lf 44535120453641) (lf 1080987063388209224) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071985919098699946) (lf 6272586616372495335436) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3391859))) (node (node (node (lf 1630343) (lf 963870381587218443) (lf 1630343) (lf 1630343)) (node (lf 130304007577771) (lf 1080963977670688822) (lf 130304007577771) (lf 130304007577771)) (node (lf 1098999269653364932) (lf 9150639026026098540640) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114800375) (lf 855785095276511268) (lf 17114800375) (lf 17114800375))) (node (node (lf 5436219409) (lf 1117010363385823243) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578646) (lf 1008911881861857334) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034775) (lf 1103475377529241626) (lf 53332690034775) (lf 53332690034775)) (lf 3211543)) (node (node (lf 1270031589404983306) (lf 1053942378832674870) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115221553312) (lf 1035945574925123670) (lf 106115221553312) (lf 106115221553312)) (node (lf 15906676901) (lf 7231862342004387381256) (lf 15906676901) (lf 15906676901)) (lf 3178833)) (node (node (lf 1335331) (lf 1117024659453182064) (lf 1335331) (lf 1335331)) (node (lf 129207314800843) (lf 8412679184486756958292) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826438324327) (lf 7305604288900155785236) (lf 69826438324327) (lf 69826438324327)) (lf 3408255)))) (node (node (node (node (lf 1138821) (lf 125354795368459) (lf 1138821) (lf 1138821)) (node (lf 125905692565637) (lf 123158187999272) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449747535) (lf 9150639019429028773972) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762366017742) (lf 882786896194338836) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 147335631970314) (lf 125357211287563) (lf 147335631970314) (lf 147335631970314)) (node (lf 7449600047) (lf 136350985551944) (lf 7449600047) (lf 7449600047)) (node (lf 999917328870719638) (lf 1103475376321282056) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1720444884563640414) (lf 882796791798988838) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14161240211) (lf 1053968763756265483) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 8412679167994082541622) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245099679) (lf 1103492970386636836) (lf 122610245099679) (lf 122610245099679)) (lf 3260711)) (node (node (lf 990878240020267148) (lf 126454307012680) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14295802051) (lf 1080992566315188330) (lf 14295802051) (lf 14295802051)) (node (lf 131407143297191) (lf 7305766411889671651336) (lf 131407143297191) (lf 131407143297191)) (lf 3342687))) (node (node (node (lf 872488965) (lf 117656804573224) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 1144030862041055272) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12396716465226540187664) (lf 8634112172065223917654) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 811091) (lf 999881586957221910) (lf 811091) (lf 811091))) (node (node (lf 647199) (lf 126452897726536) (lf 647199) (lf 647199)) (node (lf 1369155862660497424) (lf 1117010366875762774) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1549304248956272712) (lf 134702523580428) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3285391) (lf 1071964475802632260) (lf 3285391) (lf 3285391))) (node (node (lf 10256777044239291965446) (lf 117658213859368) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 69823216672815) (lf 8634112154473037873206) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025212065) (lf 134703731900490) (lf 123710025212065) (lf 123710025212065)) (lf 3391797)) (node (node (lf 14966595743) (lf 1026938373254447190) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768159698950) (lf 1053959967663112264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098538) (lf 6272559594774731063308) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3162479))) (node (node (node (lf 13221601413) (lf 126455380754443) (lf 13221601413) (lf 13221601413)) (node (lf 96218878664867) (lf 1080992560946429992) (lf 96218878664867) (lf 96218878664867)) (node (lf 14430134467) (lf 9150666044325327929434) (lf 14430134467) (lf 14430134467)) (node (lf 2007253) (lf 101165807829024) (lf 2007253) (lf 2007253))) (node (node (lf 1695919) (lf 1117009264881107028) (lf 1695919) (lf 1695919)) (node (lf 450611) (lf 1053968768185483366) (lf 450611) (lf 450611)) (node (lf 990912328639266970) (lf 1103469879702585366) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293453) (lf 1071978764487606352) (lf 3293453) (lf 3293453))) (node (node (lf 12416376969) (lf 126455381196902) (lf 12416376969) (lf 12416376969)) (node (lf 17114325151) (lf 139650862661704) (lf 17114325151) (lf 17114325151)) (node (lf 15504007331) (lf 7305577260705321746440) (lf 15504007331) (lf 15504007331)) (lf 3227973)) (node (node (lf 15100813471) (lf 1117015863360159840) (lf 15100813471) (lf 15100813471)) (node (lf 4899512329) (lf 1144039658134208584) (lf 4899512329) (lf 4899512329)) (node (lf 15906726061) (lf 720652911562194956) (lf 15906726061) (lf 15906726061)) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 1035927979182309430) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 116561118855252) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653250196) (lf 9372063005305799114848) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17114783975) (lf 999900283352629284) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805715081) (lf 1053962166686400523) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091751) (lf 954863182198407222) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701855) (lf 1103492969715548186) (lf 69825498701855) (lf 69825498701855)) (lf 3326231)) (node (node (lf 10537361555) (lf 12886179912) (lf 10537361555) (lf 10537361555)) (node (lf 5033746499) (lf 1008926176184107098) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 7231871349203642138632) (lf 61029808136231) (lf 61029808136231)) (lf 3293521)) (node (node (lf 11208532131) (lf 12886310952) (lf 11208532131) (lf 11208532131)) (node (lf 15906463941) (lf 8855419056655101018196) (lf 15906463941) (lf 15906463941)) (node (lf 110621361574202983892762670) (lf 6125057704176870785044) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 9060024331))))) (node (node (node (node (node (lf 155653) (lf 12886179975) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 126455380754472) (lf 12013854883) (lf 12013854883)) (node (lf 15906414733) (lf 8634085149367948017748) (lf 15906414733) (lf 15906414733)) (node (lf 140203907735783) (lf 8191093040436098662420) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 106507) (lf 1144014369366392843) (lf 106507) (lf 106507)) (node (lf 1062946280693858444) (lf 128655746760810) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641470487) (lf 9372063008604333998182) (lf 52232641470487) (lf 52232641470487)) (node (lf 16577650871) (lf 999889283538616356) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 1035951066443415563) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 1080963973643829302) (lf 135802102669463) (lf 135802102669463)) (node (lf 105785658223678075989245982) (lf 134702523744288) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3293467)) (node (node (lf 88521223397525) (lf 125357211746404) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 1144034165005467738) (lf 13624729795) (lf 13624729795)) (node (lf 15504007367) (lf 7305676339897124077576) (lf 15504007367) (lf 15504007367)) (lf 3178841))) (node (node (node (lf 1204359) (lf 136349911933048) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 117653516124200) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731143) (lf 8486484176279750525014) (lf 7449731143) (lf 7449731143)) (node (lf 9372022478413690945710) (lf 7305631311597431685142) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 95118293049477) (lf 139650862661643) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452199) (lf 1026937274816561236) (lf 11745452199) (lf 11745452199)) (node (lf 6510272597) (lf 1103492968507588616) (lf 6510272597) (lf 6510272597)) (node (lf 140204310257855) (lf 891813893100847152) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14295408787) (lf 1144040757645852683) (lf 14295408787) (lf 14295408787)) (node (lf 136352328261814) (lf 9371909859828724056118) (lf 136352328261814) (lf 136352328261814)) (node (lf 9371954918371161194702) (lf 134702523793446) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3522857)) (node (node (lf 4228128799) (lf 963886878959517780) (lf 4228128799) (lf 4228128799)) (node (lf 15369543813) (lf 1008922871206674504) (lf 15369543813) (lf 15369543813)) (node (lf 16712081639) (lf 891787498379329544) (lf 16712081639) (lf 16712081639)) (lf 3457381))) (node (node (node (lf 2483134469) (lf 136347495235595) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 1144031961552699432) (lf 26940786663461) (lf 26940786663461)) (node (lf 5839167571) (lf 8412724223781565628506) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 7231862355198526914592) (lf 2007251) (lf 2007251))) (node (node (lf 1302673) (lf 136348770959432) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 1080983768879988826) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558297154224275482) (lf 1103512759985618956) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 7305793463174249873470) (lf 3547567) (lf 3547567))) (node (node (lf 12282224791) (lf 131951865233448) (lf 12282224791) (lf 12282224791)) (node (lf 12953575599) (lf 9150639002936354357302) (lf 12953575599) (lf 12953575599)) (node (lf 15101296800) (lf 1103490773510832196) (lf 15101296800) (lf 15101296800)) (lf 3424567)) (node (node (lf 14966579351) (lf 1008926173768187994) (lf 14966579351) (lf 14966579351)) (node (lf 1035945575395639430) (lf 1026940568519524424) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407411962027) (lf 7305577262904345001996) (lf 131407411962027) (lf 131407411962027)) (lf 3342703))) (node (node (node (lf 73735) (lf 136350985551883) (lf 73735) (lf 73735)) (node (lf 15772000427) (lf 100067101442102) (lf 15772000427) (lf 15772000427)) (node (lf 1744981) (lf 9150612004428334268512) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 8191237162221244547104) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473613) (lf 1008923973335646294) (lf 3288473613) (lf 3288473613)) (node (lf 1466515) (lf 1144042959756312682) (lf 1466515) (lf 1466515)) (node (lf 15101305045) (lf 1103486372377247766) (lf 15101305045) (lf 15101305045)) (lf 3260687)) (node (node (lf 828750302433935496) (lf 105565331357750) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115691389089) (lf 1035944475413495892) (lf 106115691389089) (lf 106115691389089)) (node (lf 195719848542276) (lf 675614716265152520) (lf 195719848542276) (lf 195719848542276)) (lf 3260743)) (node (node (lf 123705863938193) (lf 1117018062383415396) (lf 123705863938193) (lf 123705863938193)) (node (lf 99740291233317385788735498) (lf 1080992560946430024) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 101164465651724) (lf 15906676909) (lf 15906676909)) (lf 3473785)))) (node (node (node (node (lf 286731) (lf 116558702633044) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 954863182198259752) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129757137682572) (lf 8486529211176512684116) (lf 129757137682572) (lf 129757137682572)) (node (lf 140203773485287) (lf 8191102047635353419796) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1155211) (lf 116561118134283) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 116559775957064) (lf 4228259887) (lf 4228259887)) (node (lf 122609976631447) (lf 1103458883646619656) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905708437688) (lf 855785095410728998) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10403094675) (lf 1117015860944044043) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 8265096208204882935862) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025162959) (lf 1103473179177041956) (lf 123710025162959) (lf 123710025162959)) (lf 3244321)) (node (node (lf 121506572230805) (lf 136352328024184) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235375299) (lf 1144037463540351072) (lf 15235375299) (lf 15235375299)) (node (lf 16040911015) (lf 792708306576998408) (lf 16040911015) (lf 16040911015)) (lf 3359067))) (node (node (node (lf 1335435) (lf 139648446742539) (lf 1335435) (lf 1335435)) (node (lf 56628540153895) (lf 131948912115752) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714443) (lf 8486511197877514797142) (lf 16040714443) (lf 16040714443)) (node (lf 202317723713584) (lf 747680006884605974) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 6346382602072256233604) (lf 117653516124171) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 1144030865128407124) (lf 16040452263) (lf 16040452263)) (node (lf 8120967255) (lf 1103463281961631756) (lf 8120967255) (lf 8120967255)) (node (lf 140204243140798) (lf 882802289357127728) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14295408773) (lf 1117024657037197323) (lf 14295408773) (lf 14295408773)) (node (lf 12013887643) (lf 8634085132875273601078) (lf 12013887643) (lf 12013887643)) (node (lf 9371954918370892693662) (lf 134702523826218) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3309867)) (node (node (lf 6375596059) (lf 1035944472997576788) (lf 6375596059) (lf 6375596059)) (node (lf 43435608825923) (lf 1080980466318344264) (lf 43435608825923) (lf 43435608825923)) (node (lf 16108011748) (lf 999873890375827464) (lf 16108011748) (lf 16108011748)) (lf 3457383))) (node (node (node (lf 4630814725) (lf 11543830600) (lf 4630814725) (lf 4630814725)) (node (lf 1333091880732508196) (lf 1117015860944044072) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6107586627) (lf 9150593986731289870426) (lf 6107586627) (lf 6107586627)) (node (lf 2023603) (lf 8191093047033168429088) (lf 2023603) (lf 2023603))) (node (node (lf 1433739) (lf 1008922873824018516) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 1035951071141085280) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610379350171) (lf 1103472078591655956) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260681) (lf 891820483728162884) (lf 3260681) (lf 3260681))) (node (node (lf 118209782145171) (lf 12886311068) (lf 118209782145171) (lf 118209782145171)) (node (lf 140200686117047) (lf 116561118134344) (lf 140200686117047) (lf 140200686117047)) (node (lf 7181492323) (lf 134706147213392) (lf 7181492323) (lf 7181492323)) (lf 3244351)) (node (node (lf 1297089471455674384) (lf 1080983767806247002) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 4899528773) (lf 1026943867054456904) (lf 4899528773) (lf 4899528773)) (node (lf 1071986469458690218) (lf 8781316788803793485836) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3457393))) (node (node (node (lf 1122439) (lf 100064618414134) (lf 1122439) (lf 1122439)) (node (lf 8633859947400709554314) (lf 1026920782142144566) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510330785989) (lf 9150621011627589025888) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986798679) (lf 828759099465662500) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957257) (lf 1035945568885194763) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 105565330669622) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 1103469879971020826) (lf 14832803997) (lf 14832803997)) (lf 3195157)) (node (node (lf 101165808402568) (lf 981884784794615862) (lf 101165808402568) (lf 101165808402568)) (node (lf 106115624272048) (lf 1144030866470584404) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789637) (lf 7305631303900850290696) (lf 15369789637) (lf 15369789637)) (lf 3195211)) (node (node (lf 15101075617) (lf 1144040759659315302) (lf 15101075617) (lf 15101075617)) (node (lf 14698504387) (lf 1144046255204073544) (lf 14698504387) (lf 14698504387)) (node (lf 69826572574827) (lf 891789697402585100) (lf 69826572574827) (lf 69826572574827)) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 119857237549146) (lf 548899) (lf 548899)) (node (lf 6778298373) (lf 12885491752) (lf 6778298373) (lf 6778298373)) (node (lf 5436465227) (lf 9150621005030519259220) (lf 5436465227) (lf 5436465227)) (node (lf 140203773485231) (lf 7305766418486741418004) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1206973497100812292) (lf 123158188318816) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449468971) (lf 126455380754504) (lf 7449468971) (lf 7449468971)) (node (lf 135804653068439) (lf 1103469878763061256) (lf 135804653068439) (lf 135804653068439)) (node (lf 16376496348) (lf 101166210482214) (lf 16376496348) (lf 16376496348))) (node (node (lf 12013723795) (lf 1080989262411497483) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 9150539923744552026166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202833862815) (lf 1103486373316771876) (lf 140202833862815) (lf 140202833862815)) (lf 3309861)) (node (node (lf 720662262378037388) (lf 119857237147720) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042054213) (lf 1144039662563606628) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 101164197216264) (lf 131407143526599) (lf 131407143526599)) (lf 3490139))) (node (node (node (lf 1597603) (lf 12885229579) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 1008922871206674472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1071978770998051014) (lf 9371954913417183887446) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507124990128) (lf 7305793441184017317910) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 385035) (lf 123151745351691) (lf 385035) (lf 385035)) (node (lf 62125695639569) (lf 1035945573582946390) (lf 62125695639569) (lf 62125695639569)) (node (lf 8120868937) (lf 1103472078054785036) (lf 8120868937) (lf 8120868937)) (node (lf 3187075) (lf 1071961177267748926) (lf 3187075) (lf 3187075))) (node (node (lf 10256632915856606773254) (lf 12886179880) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11946770586) (lf 8486529194683838267446) (lf 11946770586) (lf 11946770586)) (node (lf 6510338081) (lf 134702926594110) (lf 6510338081) (lf 6510338081)) (lf 3244337)) (node (node (lf 10805829787) (lf 1144030864054665300) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 1008923970718318664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 5903624713299868942348) (lf 1925227) (lf 1925227)) (lf 3441003))) (node (node (node (lf 13221568645) (lf 117659288035414) (lf 13221568645) (lf 13221568645)) (node (lf 1342097980609806346) (lf 1053968763756265512) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14295916739) (lf 9150621008329054142554) (lf 14295916739) (lf 14295916739)) (node (lf 1108019663920054450) (lf 7305703374689027883040) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695879) (lf 1035944471588290644) (lf 1695879) (lf 1695879)) (node (lf 1080969475564880016) (lf 1144037462198173792) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 999920078253867210) (lf 1103486372243030036) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195149) (lf 1071965570347958342) (lf 3195149) (lf 3195149))) (node (node (lf 12416376981) (lf 119858311430234) (lf 12416376981) (lf 12416376981)) (node (lf 12819292319) (lf 128655746220104) (lf 12819292319) (lf 12819292319)) (node (lf 15369789603) (lf 7305541231908302716936) (lf 15369789603) (lf 15369789603)) (lf 3547567)) (node (node (lf 106113677910173) (lf 1035951070067343456) (lf 106113677910173) (lf 106113677910173)) (node (lf 4899528713) (lf 1117015860944044104) (lf 4899528713) (lf 4899528713)) (node (lf 16175177963) (lf 693631313797922828) (lf 16175177963) (lf 16175177963)) (lf 3424627))) (node (node (node (lf 1122313) (lf 981884780365135883) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 1116992774689718326) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269653364884) (lf 9371999954911015813216) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130791) (lf 882806693040783396) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 1144031962157006934) (lf 9731940489) (lf 9731940489)) (node (lf 11437512780695877238806) (lf 1026926280371372086) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701915) (lf 134702523695130) (lf 69825498701915) (lf 69825498701915)) (lf 3227927)) (node (node (lf 10404368998033136959498) (lf 1080963976596946998) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1597507) (lf 1053959973434638422) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 7305649318299359805448) (lf 15369543845) (lf 15369543845)) (lf 3211601)) (node (node (lf 2617548835) (lf 1144046257217454192) (lf 2617548835) (lf 2617548835)) (node (lf 129207314768067) (lf 9150548947436481200212) (lf 129207314768067) (lf 129207314768067)) (node (lf 110621361578709332567834670) (lf 693635711844433940) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 126454307012619) (lf 1204357) (lf 1204357)) (node (lf 94569074278532) (lf 125357211287592) (lf 94569074278532) (lf 94569074278532)) (node (lf 5302214727) (lf 9371999948313946046548) (lf 5302214727) (lf 5302214727)) (node (lf 9372026984762366017710) (lf 891794095449096212) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9731940485) (lf 126456722931723) (lf 9731940485) (lf 9731940485)) (node (lf 11879702699) (lf 139649520484424) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568553951382) (lf 134702523547656) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1720444884563640382) (lf 891803991053746214) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7748434236364146507923) (lf 1080990363466727526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 8486466144289054965814) (lf 12953526455) (lf 12953526455)) (node (lf 140202699612367) (lf 134701180911652) (lf 140202699612367) (lf 140202699612367)) (lf 3309863)) (node (node (lf 990879889489035404) (lf 128653330301000) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15369543875) (lf 1117021363334217834) (lf 15369543875) (lf 15369543875)) (node (lf 135805189808295) (lf 855758701360300040) (lf 135805189808295) (lf 135805189808295)) (lf 3514795))) (node (node (node (lf 1409359877) (lf 123154362794024) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 1008923970718318632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396716473473078771728) (lf 8855473100950141190230) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 811059) (lf 1071939182068891670) (lf 811059) (lf 811059))) (node (node (lf 647215) (lf 126450682888203) (lf 647215) (lf 647215)) (node (lf 11216124826914795094032) (lf 1144031964640034902) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1794139) (lf 1103489670241091596) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 108863999836230) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 119857237147688) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1432179319744348190) (lf 8855473083357955145782) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15101313244) (lf 16443179088) (lf 15101313244) (lf 15101313244)) (lf 3473717)) (node (node (lf 10671579287) (lf 1035945572509204566) (lf 10671579287) (lf 10671579287)) (node (lf 127008023044291) (lf 1080981565829988424) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545428901930) (lf 6493920523659648335884) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3244399))) (node (node (node (lf 11074183301) (lf 128654404280426) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 1144042956669141032) (lf 11745468587) (lf 11745468587)) (node (lf 14430134419) (lf 9372026973210245202010) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 7305766425083811184672) (lf 2023543) (lf 2023543))) (node (node (lf 7600842271574581133446) (lf 1117009263874179083) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499315) (lf 1080990365949755494) (lf 1499315) (lf 1499315)) (node (lf 15101305051) (lf 1103472078725873686) (lf 15101305051) (lf 15101305051)) (lf 3326221)) (node (node (lf 10805747849) (lf 128654404452458) (lf 10805747849) (lf 10805747849)) (node (lf 140200551833775) (lf 963886881375436884) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772442819) (lf 666607517010395144) (lf 15772442819) (lf 15772442819)) (lf 3342661)) (node (node (lf 10805813393) (lf 1144037461124431968) (lf 10805813393) (lf 10805813393)) (node (lf 5436416009) (lf 1053968763756265544) (lf 5436416009) (lf 5436416009)) (node (lf 16175177957) (lf 828753600296828940) (lf 16175177957) (lf 16175177957)) (lf 3375481))) (node (node (node (lf 79791760605864921497911300) (lf 1053942375476805643) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 792728653582860428) (lf 117660630483030) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1761367) (lf 9150621013826612281444) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 1071957877390688292) (lf 17114783959) (lf 17114783959))) (node (node (lf 11879456905) (lf 1117012562409111563) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091735) (lf 963870381587365942) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364451415) (lf 1103472079396962336) (lf 69825364451415) (lf 69825364451415)) (lf 3162395)) (node (node (lf 14698127515) (lf 116561118724180) (lf 14698127515) (lf 14698127515)) (node (lf 13356277955) (lf 1026940574693621850) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219142) (lf 7305658325498614562824) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342673)) (node (node (lf 11476967587) (lf 11543314472) (lf 11476967587) (lf 11476967587)) (node (lf 13624713357) (lf 9150566961834990714964) (lf 13624713357) (lf 13624713357)) (node (lf 132507192090855) (lf 6493992585651732906004) (lf 132507192090855) (lf 132507192090855)) (lf 126452897726475))))) (node (node (node (node (node (lf 286725) (lf 12886179851) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 131952938975272) (lf 15235080355) (lf 15235080355)) (node (lf 129757137682628) (lf 8855446078252865290324) (lf 129757137682628) (lf 129757137682628)) (node (lf 132507192058031) (lf 828753600833699860) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 221195) (lf 12885491719) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 131954281644144) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 9150666053121420951658) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 828755801064947750) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 1035951068926492768) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 1116992771199664182) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195735) (lf 1103486373048336416) (lf 123710025195735) (lf 123710025195735)) (lf 3326235)) (node (node (lf 88521223397517) (lf 126456723374182) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161600707) (lf 1026943873228505184) (lf 14161600707) (lf 14161600707)) (node (lf 15504007335) (lf 828759097586614280) (lf 15504007335) (lf 15504007335)) (lf 3227993))) (node (node (node (lf 1335431) (lf 136349911810059) (lf 1335431) (lf 1335431)) (node (lf 125355869642884) (lf 123151745351720) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449862223) (lf 8634058128869695373398) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 720658409120333846) (lf 1974385) (lf 1974385))) (node (node (lf 10537246853) (lf 116557292929096) (lf 10537246853) (lf 10537246853)) (node (lf 12819226795) (lf 1035944474071318612) (lf 12819226795) (lf 12819226795)) (node (lf 5839167561) (lf 134699301863432) (lf 5839167561) (lf 5839167561)) (node (lf 140203773386943) (lf 909828291610361904) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 117108525670547) (lf 1080992560946429963) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819259563) (lf 9150566945342316298294) (lf 12819259563) (lf 12819259563)) (node (lf 8265145767599913156766) (lf 1103490771497566246) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3162411)) (node (node (lf 6375612447) (lf 981901277469032532) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182341) (lf 1026937269984591944) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712081637) (lf 8191246156226359771144) (lf 16712081637) (lf 16712081637)) (lf 3539301))) (node (node (node (lf 4630618117) (lf 139646432772107) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 1026943867054456872) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107603027) (lf 8486511200076538052698) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 7305649331493499338784) (lf 2007219) (lf 2007219))) (node (node (lf 1433745) (lf 139647037456456) (lf 1433745) (lf 1433745)) (node (lf 132504104607917) (lf 1117012565899018330) (lf 132504104607917) (lf 132504104607917)) (node (lf 1558297154224209946) (lf 1103464382010146836) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178761) (lf 882809985938522174) (lf 3178761) (lf 3178761))) (node (node (lf 14429708439) (lf 136349911810088) (lf 14429708439) (lf 14429708439)) (node (lf 12953575583) (lf 9371999931821271629878) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 134703328395332) (lf 1859683) (lf 1859683)) (lf 3473719)) (node (node (lf 14966841503) (lf 1026940572277702746) (lf 14966841503) (lf 14966841503)) (node (lf 1035945575865442438) (lf 1053962166686400584) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407411765419) (lf 7453151215494289850380) (lf 131407411765419) (lf 131407411765419)) (lf 3375473))) (node (node (node (lf 188423) (lf 136350985707640) (lf 188423) (lf 188423)) (node (lf 11745452195) (lf 954863188104085558) (lf 11745452195) (lf 11745452195)) (node (lf 5704933397) (lf 9371972933313251541088) (lf 5704933397) (lf 5704933397)) (node (lf 8523800679) (lf 891800692518862880) (lf 8523800679) (lf 8523800679))) (node (node (lf 5435957261) (lf 1008923973604081750) (lf 5435957261) (lf 5435957261)) (node (lf 417829) (lf 1117024660526923888) (lf 417829) (lf 417829)) (node (lf 1843421) (lf 1103489670912180246) (lf 1843421) (lf 1843421)) (lf 3293455)) (node (node (lf 87970997764232) (lf 100066027700278) (lf 87970997764232) (lf 87970997764232)) (node (lf 106115691323553) (lf 1053958873923010644) (lf 106115691323553) (lf 106115691323553)) (node (lf 195719848542244) (lf 8191029983444245594120) (lf 195719848542244) (lf 195719848542244)) (lf 3293511)) (node (node (lf 123708011454621) (lf 1144039660147687524) (lf 123708011454621) (lf 123708011454621)) (node (lf 13893198019) (lf 1117021358502264904) (lf 13893198019) (lf 13893198019)) (node (lf 1941677) (lf 7305766414088694906892) (lf 1941677) (lf 1941677)) (lf 3539321)))) (node (node (node (node (lf 548875) (lf 116558702215179) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 963870381587218472) (lf 1351717) (lf 1351717)) (node (lf 1062970471896088716) (lf 9150611997831264501844) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 131407411994831) (lf 792714903646765076) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1269899) (lf 117660630179926) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 117659287601224) (lf 7449485359) (lf 7449485359)) (node (lf 118211661586583) (lf 1103463281693196296) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007277) (lf 882806693175001126) (lf 2007277) (lf 2007277))) (node (node (lf 12013707411) (lf 1144037459715145824) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 8412670160794827784246) (lf 135801968320663) (lf 135801968320663)) (node (lf 140202833862871) (lf 1103475378200330276) (lf 140202833862871) (lf 140202833862871)) (lf 3277089)) (node (node (lf 121506572230797) (lf 139650862907518) (lf 121506572230797) (lf 121506572230797)) (node (lf 8338874188302428700867) (lf 1053967670016032868) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577781959) (lf 882806691161735176) (lf 16577781959) (lf 16577781959)) (lf 3391835))) (node (node (node (lf 1597579) (lf 11543052299) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 136347495497768) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966972615) (lf 8634085150467459645526) (lf 14966972615) (lf 14966972615)) (node (lf 16175194349) (lf 101165136740374) (lf 16175194349) (lf 16175194349))) (node (node (lf 139275) (lf 117657073008712) (lf 139275) (lf 139275)) (node (lf 16040583343) (lf 981902378054402134) (lf 16040583343) (lf 16040583343)) (node (lf 8120885321) (lf 1103464381473275916) (lf 8120885321) (lf 8120885321)) (node (lf 140203706269886) (lf 891809488611885104) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 117108525670533) (lf 1144050653250650123) (lf 117108525670533) (lf 117108525670533)) (node (lf 12752142506) (lf 8855446061760190873654) (lf 12752142506) (lf 12752142506)) (node (lf 9371950412022486253726) (lf 134701583564842) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326251)) (node (node (lf 4228112407) (lf 1053958871507091540) (lf 4228112407) (lf 4228112407)) (node (lf 56630151028807) (lf 1117009263874179144) (lf 56630151028807) (lf 56630151028807)) (node (lf 16644882660) (lf 1071931485487497224) (lf 16644882660) (lf 16644882660)) (lf 3539303))) (node (node (node (lf 9463472261) (lf 11543314443) (lf 9463472261) (lf 9463472261)) (node (lf 1333088032240467976) (lf 1053967664244621352) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6107586579) (lf 9371954915616207143002) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 828753601639006240) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 1008922871206674443) (lf 1695883) (lf 1695883)) (node (lf 1080969475564880044) (lf 1053965469650600032) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122610245066955) (lf 1103473178103300116) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293449) (lf 909834882237677636) (lf 3293449) (lf 3293449))) (node (node (lf 7896026205551422750854) (lf 11544002632) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 140200686117039) (lf 117660629778504) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504023779) (lf 1103512765488545886) (lf 15504023779) (lf 15504023779)) (lf 3277119)) (node (node (lf 1297089471455674384) (lf 1117012564825276506) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 40136939708425) (lf 1035951066443415624) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458493610) (lf 7305586270103599759372) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3482023))) (node (node (node (lf 1237127) (lf 954863185621057590) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 1035927981396901942) (lf 97318390292645) (lf 97318390292645)) (node (lf 117112149942421) (lf 9371981940512506298464) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798647) (lf 7305703376888051138596) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288604689) (lf 1053959967663112203) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 954868686333313078) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810589) (lf 1103472078994309146) (lf 1810589) (lf 1810589)) (lf 3227925)) (node (node (lf 101165808386184) (lf 1008906382558887990) (lf 101165808386184) (lf 101165808386184)) (node (lf 106115624272032) (lf 1008923977160851542) (lf 106115624272032) (lf 106115624272032)) (node (lf 15369789605) (lf 720650712538939400) (lf 15369789605) (lf 15369789605)) (lf 3244363)) (node (node (lf 123708011454609) (lf 1117021360918298730) (lf 123708011454609) (lf 123708011454609)) (node (lf 15772246211) (lf 1144050653250650184) (lf 15772246211) (lf 15772246211)) (node (lf 69826572574823) (lf 7305586274501646270484) (lf 69826572574823) (lf 69826572574823)) (lf 3359103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123155772399712) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 116561118134312) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436465223) (lf 9371981933915436531796) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452495) (lf 855765298430066708) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1206973497100812292) (lf 123158187999243) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 4228243495) (lf 128654404042824) (lf 4228243495) (lf 4228243495)) (node (lf 135804116066455) (lf 1103472077786349576) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 999900283486847014) (lf 2089087) (lf 2089087))) (node (node (lf 14161207443) (lf 1117018059967332363) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 9371900852629469298742) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245099727) (lf 1103489671851704356) (lf 122610245099727) (lf 122610245099727)) (lf 3162407)) (node (node (lf 990879889489084564) (lf 123155772080200) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953868501719538221060) (lf 1080990367291932774) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 127008828350631) (lf 999900281473581064) (lf 127008828350631) (lf 127008828350631)) (lf 3277151))) (node (node (node (lf 7158066364012550996100) (lf 9060286504) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360931) (lf 1035944469373550632) (lf 100617059360931) (lf 100617059360931)) (node (lf 62128917192777) (lf 8486529212276024311894) (lf 62128917192777) (lf 62128917192777)) (node (lf 974947) (lf 882787995705966614) (lf 974947) (lf 974947))) (node (node (lf 385031) (lf 123154631229512) (lf 385031) (lf 385031)) (node (lf 1369121227842846736) (lf 1053959972092461142) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8120967241) (lf 1103473177566429196) (lf 8120967241) (lf 8120967241)) (node (lf 3227907) (lf 891820490707484740) (lf 3227907) (lf 3227907))) (node (node (lf 10256777031044682629126) (lf 10469572648) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104465551409306) (lf 8855464076158700388406) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332689952801) (lf 134703329247300) (lf 53332689952801) (lf 53332689952801)) (lf 3309873)) (node (node (lf 10805829783) (lf 981902376980660310) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821732469624815622) (lf 1026938369496236104) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076604459) (lf 6051198665889813790732) (lf 61030076604459) (lf 61030076604459)) (lf 3457387))) (node (node (node (lf 10000375941) (lf 119858310889483) (lf 10000375941) (lf 10000375941)) (node (lf 1342130966160039946) (lf 1080990361923141672) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 14295916691) (lf 9371981937213971415130) (lf 14295916691) (lf 14295916691)) (node (lf 2040053) (lf 792721500716531744) (lf 2040053) (lf 2040053))) (node (node (lf 1433759) (lf 1035944469373550603) (lf 1433759) (lf 1433759)) (node (lf 1080969475564863632) (lf 1117018063457157220) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 999920078253867162) (lf 134700107169812) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244301) (lf 8781650087062056714310) (lf 3244301) (lf 3244301))) (node (node (lf 10805764233) (lf 123156846313568) (lf 10805764233) (lf 10805764233)) (node (lf 17114325175) (lf 131954281152584) (lf 17114325175) (lf 17114325175)) (node (lf 15772475619) (lf 8781280757807751200776) (lf 15772475619) (lf 15772475619)) (lf 3178821)) (node (node (lf 123705863954589) (lf 1053965468576858208) (lf 123705863954589) (lf 123705863954589)) (node (lf 5436416069) (lf 1144037459110920264) (lf 5436416069) (lf 5436416069)) (node (lf 15906726117) (lf 8781343810401557757964) (lf 15906726117) (lf 15906726117)) (lf 3473779))) (node (node (node (lf 40134926016521) (lf 1008906381149601846) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390243469) (lf 1144014372453990454) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098995421161226388) (lf 9150666047623862812768) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130775) (lf 891813892295540772) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715085) (lf 1026940568519524363) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 1053947878135644214) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701911) (lf 1103486372645683226) (lf 69825498701911) (lf 69825498701911)) (lf 3277079)) (node (node (lf 10671595675) (lf 1116992773615976502) (lf 10671595675) (lf 10671595675)) (node (lf 4765294659) (lf 1117010368217940054) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 738665111048454152) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244369)) (node (node (lf 2885984291) (lf 1144050655263965304) (lf 2885984291) (lf 2885984291)) (node (lf 8634058124478159274122) (lf 9371909876321398472788) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110620845065368920025317422) (lf 720657309608706068) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 128653330300939) (lf 1335429) (lf 1335429)) (node (lf 125355869642914) (lf 131954281152552) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989323) (lf 9150666041026793046100) (lf 6375989323) (lf 6375989323)) (node (lf 8855513644349823500462) (lf 909808493958610964) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 95118293082253) (lf 128655746220043) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 963886880033259604) (lf 11879702695) (lf 11879702695)) (node (lf 1108003719927611542) (lf 1103486371437723656) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1720444884563509310) (lf 999890383050244134) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1220629) (lf 1080990361923141643) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 8634040096878999814198) (lf 136902151184567) (lf 136902151184567)) (node (lf 140202699612319) (lf 1103503965503078436) (lf 140202699612319) (lf 140202699612319)) (lf 3326247)) (node (node (lf 1302559) (lf 131951865233480) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 1144046259633373296) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870067985174806694) (lf 7305793433487435923464) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375461))) (node (node (node (lf 2483101701) (lf 126452897726504) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1026938369496236072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 101553901350691461298454544) (lf 9150621006130030886998) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1666396739890462770) (lf 6051252716781923729434) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81605370723245044590002182) (lf 128652189450312) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 1008926174841929818) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909905995) (lf 1103490769752735756) (lf 52232909905995) (lf 52232909905995)) (node (lf 3350935) (lf 999907981276201030) (lf 3350935) (lf 3350935))) (node (node (lf 10671546515) (lf 123155772080168) (lf 10671546515) (lf 10671546515)) (node (lf 1432213954964602910) (lf 9150620988537844842550) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 123709958095008) (lf 134705074077790) (lf 123709958095008) (lf 123709958095008)) (lf 3506485)) (node (node (lf 12819095707) (lf 1053959971018719318) (lf 12819095707) (lf 12819095707)) (node (lf 127008023109831) (lf 1117010363385823304) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630361895557480490) (lf 828743704692031500) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3260783))) (node (node (node (lf 13221666949) (lf 128654404042763) (lf 13221666949) (lf 13221666949)) (node (lf 129204361732267) (lf 1117024657037197352) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698569923) (lf 9372063002007264231514) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 855771895499833376) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187857) (lf 1144030862645379156) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 1117019162968784998) (lf 12282388643) (lf 12282388643)) (node (lf 14832853205) (lf 1103473178237517846) (lf 14832853205) (lf 14832853205)) (lf 3162383)) (node (node (lf 12416458901) (lf 131952939335792) (lf 12416458901) (lf 12416458901)) (node (lf 140200551833759) (lf 981901279884951636) (lf 140200551833759) (lf 140200551833759)) (node (lf 15772442787) (lf 8191020976244990836744) (lf 15772442787) (lf 15772442787)) (lf 3162439)) (node (node (lf 12953329821) (lf 1035953269090599012) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 1080990361923141704) (lf 1663051) (lf 1663051)) (node (lf 1974509) (lf 747674509326467084) (lf 1974509) (lf 1974509)) (lf 3408249))) (node (node (node (lf 9740205152083120300038) (lf 1080963975187660854) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062946280693907620) (lf 119859653738586) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6376054855) (lf 9150639029324633423974) (lf 6376054855) (lf 6376054855)) (node (lf 17114783927) (lf 882795692287361060) (lf 17114783927) (lf 17114783927))) (node (node (lf 11879587985) (lf 1144034161180262490) (lf 11879587985) (lf 11879587985)) (node (lf 135802505339063) (lf 1008906378532159542) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364451359) (lf 1103473178908606496) (lf 69825364451359) (lf 69825364451359)) (lf 3195163)) (node (node (lf 14698143899) (lf 117660630351958) (lf 14698143899) (lf 14698143899)) (node (lf 13624713411) (lf 1053962172457893978) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219110) (lf 747672310303211528) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391829)) (node (node (lf 12013838499) (lf 116559775957032) (lf 12013838499) (lf 12013838499)) (node (lf 14832722061) (lf 9371927890719907987540) (lf 14832722061) (lf 14832722061)) (node (lf 140203907735787) (lf 828752501322055700) (lf 140203907735787) (lf 140203907735787)) (lf 10470088744))))) (node (node (node (node (node (lf 548869) (lf 10470088776) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 136350985551912) (lf 12013887651) (lf 12013887651)) (node (lf 120959836651660) (lf 9150593983432754987092) (lf 120959836651660) (lf 120959836651660)) (node (lf 140203907735759) (lf 7305658332095684329492) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 352267) (lf 12886007880) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 136352328155256) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 9372063010803357253738) (lf 52232641372183) (lf 52232641372183)) (node (lf 25233924214) (lf 828759099599880230) (lf 25233924214) (lf 25233924214))) (node (node (lf 1812127763) (lf 1053965465221333003) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 1144014369366540342) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025195727) (lf 134700912476192) (lf 123710025195727) (lf 123710025195727)) (lf 3178785)) (node (node (lf 121506840682651) (lf 128655746629738) (lf 121506840682651) (lf 121506840682651)) (node (lf 15235342531) (lf 1053965470992777312) (lf 15235342531) (lf 15235342531)) (node (lf 16577847527) (lf 7231916385199915925512) (lf 16577847527) (lf 16577847527)) (lf 3277145))) (node (node (node (lf 1597575) (lf 136349911965816) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 126450682888232) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 9371927891819419615318) (lf 13893198023) (lf 13893198023)) (node (lf 62129856716849) (lf 828753600967917590) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11610988677) (lf 117653516124167) (lf 11610988677) (lf 11610988677)) (node (lf 16040452267) (lf 1053958872580833364) (lf 16040452267) (lf 16040452267)) (node (lf 8120885333) (lf 1103503963624030216) (lf 8120885333) (lf 8120885333)) (node (lf 140204243271902) (lf 101166881570864) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10537312389) (lf 1117021358502264843) (lf 10537312389) (lf 10537312389)) (node (lf 12819259547) (lf 8412724203990356328502) (lf 12819259547) (lf 12819259547)) (node (lf 9371954918371161194654) (lf 134701315129382) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3195179)) (node (node (lf 2080595991) (lf 1008922875233304660) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276495052932) (lf 1035944469373550664) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136355549855972) (lf 8781541966586139164680) (lf 136355549855972) (lf 136355549855972)) (lf 3359079))) (node (node (node (lf 2483200005) (lf 12886310923) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663433) (lf 1035951066443415592) (lf 26940786663433) (lf 26940786663433)) (node (lf 5704933395) (lf 8634085152666482901082) (lf 5704933395) (lf 5704933395)) (node (lf 2023651) (lf 7453223284083444187168) (lf 2023651) (lf 2023651))) (node (node (lf 1695889) (lf 963886877550231636) (lf 1695889) (lf 1695889)) (node (lf 132503030833297) (lf 1144034163663290458) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558295504352788506) (lf 1103466581033435156) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211529) (lf 891817185193279550) (lf 3211529) (lf 3211529))) (node (node (lf 14429905047) (lf 139648446742568) (lf 14429905047) (lf 14429905047)) (node (lf 17114341567) (lf 9372026953419035902006) (lf 17114341567) (lf 17114341567)) (node (lf 6913040483) (lf 134703462613062) (lf 6913040483) (lf 6913040483)) (lf 3522871)) (node (node (lf 1318945) (lf 1035947771532460122) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 1117012562409111624) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 129207851638955) (lf 666609716033650700) (lf 129207851638955) (lf 129207851638955)) (lf 3408241))) (node (node (node (lf 319495) (lf 139649520484363) (lf 319495) (lf 319495)) (node (lf 15772016811) (lf 963870387358842934) (lf 15772016811) (lf 15772016811)) (node (lf 5704818709) (lf 8634112177562782056544) (lf 5704818709) (lf 5704818709)) (node (lf 8523800663) (lf 828753601907441700) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731785) (lf 1026938369496236043) (lf 2214731785) (lf 2214731785)) (node (lf 303125) (lf 1144046258291196016) (lf 303125) (lf 303125)) (node (lf 15101304989) (lf 134700241387542) (lf 15101304989) (lf 15101304989)) (lf 3326223)) (node (node (lf 101165808402580) (lf 954863187030343734) (lf 101165808402580) (lf 101165808402580)) (node (lf 106115288670369) (lf 1080980471687282772) (lf 106115288670369) (lf 106115288670369)) (node (lf 1603336999258325028) (lf 7305604282303086018568) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342663)) (node (node (lf 12953329809) (lf 1080990364876013670) (lf 12953329809) (lf 12953329809)) (node (lf 14698537163) (lf 1144042956669141064) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 855760900383555596) (lf 1957999) (lf 1957999)) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 117658214260822) (lf 286739) (lf 286739)) (node (lf 6778298403) (lf 1008906378532012072) (lf 6778298403) (lf 6778298403)) (node (lf 129757137633420) (lf 8634112170965712289876) (lf 129757137633420) (lf 129757137633420)) (node (lf 131407411994799) (lf 999900282278887444) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1400971) (lf 117660629778443) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 123156845822024) (lf 3154468903) (lf 3154468903)) (node (lf 135804653068487) (lf 1103464381204840456) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007261) (lf 891813892429758502) (lf 2007261) (lf 2007261))) (node (node (lf 14161191059) (lf 1035953265466703883) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 8634031089679745056822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025162911) (lf 1103478676735262756) (lf 123710025162911) (lf 123710025162911)) (lf 3326241)) (node (node (lf 88521223348365) (lf 116558702215240) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 1080989267780304996) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 891813890416492552) (lf 16577781927) (lf 16577781927)) (lf 3440987))) (node (node (node (lf 1335443) (lf 100059182333963) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 139646433034280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714439) (lf 8855446079352376918102) (lf 16040714439) (lf 16040714439)) (node (lf 16175194289) (lf 999900282413105174) (lf 16175194289) (lf 16175194289))) (node (node (lf 253969) (lf 123151745351687) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 1008923975818674262) (lf 1450033) (lf 1450033)) (node (lf 6510256201) (lf 1103466580496564236) (lf 6510256201) (lf 6510256201)) (node (lf 1148553160883421374) (lf 999895880608383024) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 954848892909928580) (lf 11544002600) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12752142490) (lf 9150593966940080570422) (lf 12752142490) (lf 12752142490)) (node (lf 1843297) (lf 1103512761998884906) (lf 1843297) (lf 1843297)) (lf 3178801)) (node (node (lf 6375596055) (lf 1080980469271363668) (lf 6375596055) (lf 6375596055)) (node (lf 56630687899719) (lf 1144030862041055304) (lf 56630687899719) (lf 56630687899719)) (node (lf 16644964582) (lf 5534689831825006821388) (lf 16644964582) (lf 16644964582)) (lf 3359083))) (node (node (node (lf 10000343173) (lf 116559775956999) (lf 10000343173) (lf 10000343173)) (node (lf 1333091880732491784) (lf 1080989262411497512) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14430150867) (lf 9371972930014716657754) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 7305658338692754096160) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 1008922874092453972) (lf 1302663) (lf 1302663)) (node (lf 1080961229026328720) (lf 1080987067414872160) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610245066907) (lf 1103475377126588436) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326217) (lf 999906875724660804) (lf 3326217) (lf 3326217))) (node (node (lf 10805764245) (lf 116559776546900) (lf 10805764245) (lf 10805764245)) (node (lf 140200686117023) (lf 123158187999304) (lf 140200686117023) (lf 140200686117023)) (node (lf 15772459235) (lf 5460866824533992112136) (lf 15772459235) (lf 15772459235)) (lf 3309887)) (node (node (lf 158336117121040) (lf 1144034162589548634) (lf 158336117121040) (lf 158336117121040)) (node (lf 5436416071) (lf 1053965465221333064) (lf 5436416071) (lf 5436416071)) (node (lf 1062978719843958954) (lf 675616915288408076) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3359091))) (node (node (node (lf 1368199) (lf 963870384875814966) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 1053942379906416694) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330671253) (lf 8855491120846208843872) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 792723699739787300) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436088337) (lf 1117010364392734806) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578662) (lf 963875885588070454) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 1103473178505953306) (lf 1826911) (lf 1826911)) (lf 3162391)) (node (node (lf 1269787) (lf 1026920781068402742) (lf 1269787) (lf 1269787)) (node (lf 106115624206496) (lf 1026938375670366294) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906676933) (lf 828752500516749320) (lf 15906676933) (lf 15906676933)) (lf 3342667)) (node (node (lf 8265006124671624773776) (lf 1144042958682570858) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15772377291) (lf 8265105231896812109908) (lf 15772377291) (lf 15772377291)) (node (lf 62129856897103) (lf 675621313334919188) (lf 62129856897103) (lf 62129856897103)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 125354795368455) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 119859653066792) (lf 125905692565667) (lf 125905692565667)) (node (lf 6376005711) (lf 8855491114249139077204) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452463) (lf 7305793440084505690132) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1206973497100812292) (lf 125357211287559) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449468967) (lf 131952938975304) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568553951430) (lf 1103473177297993736) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826438225983) (lf 1071957877524906022) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013756563) (lf 1144039658134208523) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 8265105215404137693238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202699612375) (lf 1103490771363348516) (lf 140202699612375) (lf 140202699612375)) (lf 3227943)) (node (node (lf 990879889489084556) (lf 125354795368520) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953940559313576148996) (lf 1117019164310962278) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135805726941383) (lf 1071957875511640072) (lf 135805726941383) (lf 135805726941383)) (lf 3318163))) (node (node (node (lf 1089541) (lf 116557292929064) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 1117009263874179112) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396644407632502259728) (lf 9371972927815693402198) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974931) (lf 891795194960723990) (lf 974931) (lf 974931))) (node (node (lf 385055) (lf 125353386082376) (lf 385055) (lf 385055)) (node (lf 11216124826914795094032) (lf 1080981569856733270) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1549291054145634376) (lf 1103475376589717516) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3260675) (lf 107764488208452) (lf 3260675) (lf 3260675))) (node (node (lf 10256777044238822162438) (lf 116558702215208) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564735) (lf 9150611981338590085174) (lf 1564735) (lf 1564735)) (node (lf 6510223393) (lf 134703463465030) (lf 6510223393) (lf 6510223393)) (lf 3375413)) (node (node (lf 12819112095) (lf 1008923974744932438) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768226848774) (lf 1035945568885194824) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545429098570) (lf 6124985642184786214924) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506539))) (node (node (node (lf 11074117765) (lf 125355869110283) (lf 11074117765) (lf 11074117765)) (node (lf 10994736874783047434250) (lf 1117019159478976552) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698602707) (lf 8855491117547673960538) (lf 14698602707) (lf 14698602707)) (node (lf 2007269) (lf 891813892027105312) (lf 2007269) (lf 2007269))) (node (node (lf 1695903) (lf 1053958868151468043) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 1144039661221429348) (lf 1466419) (lf 1466419)) (node (lf 999920078253801626) (lf 1103512760522489876) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260685) (lf 999910174259544138) (lf 3260685) (lf 3260685))) (node (node (lf 12416458903) (lf 125355869569124) (lf 12416458903) (lf 12416458903)) (node (lf 17114325167) (lf 136352327729224) (lf 17114325167) (lf 17114325167)) (node (lf 15504007363) (lf 6051198663690790535176) (lf 15504007363) (lf 15504007363)) (lf 3195205)) (node (node (lf 12953329823) (lf 1080987066341130336) (lf 12953329823) (lf 12953329823)) (node (lf 44535120437257) (lf 1117018059967332424) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941739) (lf 7305631306099873546252) (lf 1941739) (lf 1941739)) (lf 3506547))) (node (node (node (lf 9740061023700435124228) (lf 1026920777309929483) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304007577765) (lf 12886310984) (lf 130304007577765) (lf 130304007577765)) (node (lf 9003002017000365523092) (lf 9372026976508780085344) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 101166076264484) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456909) (lf 1035947767908483083) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957911) (lf 1144019870683217974) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690001951) (lf 1103489671180615706) (lf 53332690001951) (lf 53332690001951)) (lf 3293463)) (node (node (lf 120407194837147) (lf 1144014371380248630) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033730115) (lf 1144031965982212182) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 828753600028393480) (lf 1892455) (lf 1892455)) (lf 3260753)) (node (node (lf 2886000675) (lf 100067101294632) (lf 2886000675) (lf 2886000675)) (node (lf 14832722117) (lf 8634058127770183745620) (lf 14832722117) (lf 14832722117)) (node (lf 110621361578709332299202606) (lf 8191075026037589147668) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 131951865233419) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 139650862661672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 9372062998708729348180) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762365821102) (lf 999880487445594132) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10537279629) (lf 131954281152523) (lf 10537279629) (lf 10537279629)) (node (lf 12819243183) (lf 981901278542774356) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553853078) (lf 1103489669972656136) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1720444884026638398) (lf 1071947978161913894) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1243039678052057092) (lf 1117019159478976523) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711622839) (lf 8855401025763917086774) (lf 16711622839) (lf 16711622839)) (node (lf 140202699579599) (lf 1103512761596231716) (lf 140202699579599) (lf 140202699579599)) (lf 3408169)) (node (node (lf 2214846491) (lf 136349911810120) (lf 2214846491) (lf 2214846491)) (node (lf 15369674949) (lf 1144050657679884408) (lf 15369674949) (lf 15369674949)) (node (lf 16175128805) (lf 882780299124572168) (lf 16175128805) (lf 16175128805)) (lf 3391845))) (node (node (node (lf 4630585349) (lf 126453166161960) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652230) (lf 1035945568885194792) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12396716473473078722576) (lf 9371981935014948159574) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2023669) (lf 828753601236353050) (lf 2023669) (lf 2023669))) (node (node (lf 1187979) (lf 136347495497735) (lf 1187979) (lf 1187979)) (node (lf 132503030849709) (lf 1026940573351444570) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232909840411) (lf 134699570298892) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 122058139484240) (lf 3449251) (lf 3449251))) (node (node (lf 12282159251) (lf 125354795368488) (lf 12282159251) (lf 12282159251)) (node (lf 11732696719070564040734) (lf 9371981917422762115126) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123709958095008) (lf 134706147819630) (lf 123709958095008) (lf 123709958095008)) (lf 3522869)) (node (node (lf 14966579355) (lf 1080981568782991446) (lf 14966579355) (lf 14966579355)) (node (lf 963883583311200390) (lf 1144031961552699464) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13355938164155175485482) (lf 7010429357724455305228) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3285391))) (node (node (node (lf 13221798021) (lf 131952938975243) (lf 13221798021) (lf 13221798021)) (node (lf 11611234467) (lf 1144046255204073512) (lf 11611234467) (lf 11611234467)) (node (lf 14698569875) (lf 8486529217773582450784) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 7305793446681575456800) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140957193) (lf 1144030862041055243) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 1144040760733057126) (lf 12282388627) (lf 12282388627)) (node (lf 1810651) (lf 1103475377260806166) (lf 1810651) (lf 1810651)) (lf 3211535)) (node (node (lf 12416360585) (lf 136350985846904) (lf 12416360585) (lf 12416360585)) (node (lf 9371810785588483047582) (lf 1008922877649223764) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8634112179769926238370) (lf 8781316786604770230280) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211591)) (node (node (lf 15100813469) (lf 1053967667600113764) (lf 15100813469) (lf 15100813469)) (node (lf 12175256455500754599946) (lf 1117019159478976584) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177901) (lf 828759097855049740) (lf 16175177901) (lf 16175177901)) (lf 3424633))) (node (node (node (lf 79174032212100) (lf 1080963975456096310) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062946280693907596) (lf 123158188621920) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6376054807) (lf 9371999958209550696550) (lf 6376054807) (lf 6376054807)) (node (lf 16577781975) (lf 8191237164420267802660) (lf 16577781975) (lf 16577781975))) (node (node (lf 792721505079361672) (lf 1144034160575987723) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 101717107859607) (lf 1035927976699035702) (lf 101717107859607) (lf 101717107859607)) (node (lf 105784551419033653416149022) (lf 1103475377931894816) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244315)) (node (node (lf 14698111123) (lf 119859653607514) (lf 14698111123) (lf 14698111123)) (node (lf 14161584323) (lf 1080983770222166106) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238163494748198) (lf 8781397851398063046664) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424597)) (node (node (lf 15235063971) (lf 117659287601192) (lf 15235063971) (lf 15235063971)) (node (lf 15906463885) (lf 8412724220483030745172) (lf 15906463885) (lf 15906463885)) (node (lf 132507192090831) (lf 7305649324896429572116) (lf 132507192090831) (lf 132507192090831)) (lf 11544002571))))))
set_option maxRecDepth 524288 in
private def p33757 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x176413f502d8bfa1ab23a7c7970e9d2ab627a8aac8edf1d443b746fb8fce1bea815c103026540a631782cea04f084477b502180de4082812c1b501b53ff60fc82209f1f3e3c12b4f9d854e188a371c42d0b3902f637180bc812700547ce809280ff009400e807e9f3b3ff436a40979f3a025a7f5c2a11fd5408e3138438a043162c11d4a5f8bd2297a80fc0871f79407606d80f701fa066a80dc75d0d891af603180890d7a401a80ccfd703993de61478f788ed71fa43b54f9f811e0a6c06d4f01858e036a3b0c0631e011b8605e8f9f02691b7605e86dd0dc21f9c3ec86c50ec23c0603c800707610fd604883f494b33c0421e4a5594aa29642f88a5ea02f01bc14e80daa02b0f5c21b50139f7e0732808c1a9010a40427ffc0631ffd1c6e176871aa023041c1768fbca01f031c1695003a0060fd2806c039012d402e3648728a00f104c0318379200d4026031900787a20eca800d001017940163b88438a007009c06d50018dc21b2403d4fff800e01e2373c6e701793ff63ec86b49ff7018c09a4fe58a6a3f927fcc6c90ee93fde36e80bc8fd7167c10e4225844a08ba3e8c7eb0fa218f27fac063048a00f403b4ff38d921cca7cbcf9700f93fc629a843c9f0f067434b833e8e37018c7d387970e3608b400780051f0d3e9e03186cd0dee3e9a3a6c7bf0e993e3605e8f8d03993fbe37986fe8e571e5c39547598fb21d627f6c1fb04fd1d9e3a887669fd718bc1694f9d9f3a02f27f4c05704e63f9e0fd821a8dbf1b7c05e4eff817a3bfc21b4fe5817a10f477fceff0db93f8e07b82ca9f2b07e47ca4fc380b63f0a7f0c06301be024c03c8fdf8d921b527eec10702653f6e22484f109853f662788c648f9701bc3e54253810e094a390cf6d0fc61f34390824a9faf1bcc38546d98e561e5c36c4fd581ee09d41654fb5811603dc13a8fb49fa707740ca46bb8d761dea7e8c29d04713f3e3e687209ee702f47b980789f9b053c1b647cb853a1f2a7e5c7f10f1b1fac3c647df8fc21f7a372c6e501791df63f5877c9f9307941b74fc78cce13d434e47ed8fde1fb47b146eb8dd61fa43634fc5886214a256dc0f315b53f0e0fc821a9f1f02f47c787268e4b1f9c3924fc183ee15e411947178fb21c5a7dfc70b0d931f643644fbb80ce091c7dd4fbd80ca02f47cf813a9f7700ec03b46d38fd21b4a7bacf75056d3ee6774879c9f6f15947bfc63d1efe1e727dac05701553ece3f487269f53019c7d44f9d8dba1f9c3684adb8116013405547158bd62b6a35ec7670d7702f435e86e68d671c5438d86b30d761b143b28f9c9f631b8405e4f9d9f3a01ea7d7c375017a0ecc3708fad8fb21d827d5c71b0f2e1d927d4c1f7045d3e9e03b800302653e960288f0485730ae405e4fa38fd21cc27d0cf9f01791ae635c80bc8de71f643794f9f8de61f6437046b98d721b8a15cc6e505721cd635d87349f3b001c1d946ef8fce1bba7cdc065007a039c7ccc0771f2f02f47b9cf730d893e56154806f05f208e2380c7bf0e011bd61088c288d731ae437a81329f073e0c38a4f93834e04ca7c8c7e70e291bf63f486fc8ebb1f9c3ae4f8f8fd21b7a7c6cf730e0d3e2e06182ca9f131bd43df87189f0f04cc03b8f858dde3e0e3f386c49f031fa43754f7f8fde1f3a78ec0911e393df635d871a9ef71fc43d8c7eb0f61089638d80bd0d761b9210ec21d003a08927bcc1f704593dde15a8f75817a1cbc7b9c7e70db93dc603782a90f9707e411c46c18d821f2a7b7c01f0066086a775c65d1dd53db632e86868c07180c35447478d060c6c0a382dd06251b0e36187469ed719643454f69840608143294f4189da3d027b3c09f081d3d9608e81649ec7197434e47398fd61ce27b0c6770caa0c743454f5f9e4200d27aec6690d391d063f787409eb7196422784eb025211ca7acc4df0d253b4e2f683af1da51f4e3e9863c8eff1f843bf4f578ce21aa23c5c7ef0f153d563c587ef0fb53d4e07e82ca8d7f1afc3a182f09ea3130c31e878f0fc21f4a7a7c32f06620b841354f4d86de3d2e16482c101b53d2631686929e8f00bc018855e9e8b13b404f81e3032d3d0e10482a704d53d060f0809f032d3cfe3208ef89e7b0a8c1354f3b89d217841cf8404889b11142268395002a1d543f386b09e731a6431487ed0fde1f1279bc1fd03f60cca79ac32f0666023c0fd82a504d53cce1a3832e9e631244244811a9e5f0244213838307e93cb621681c3092214923a4c7e70e913cae03883c10cfe0efa794c7631e4f1efc37a4f2587823c8e2c1858d0ca53c860fe81ff0ca53c7e0388427077d3c7621483f49e3719c433a85229e3310c406d4f1789ca102a78ac6470c9a126a789c1b90a493c46272840e9e1f17943494f0d8caa19c43454f0b81aa07ba784c5b10b5619cc3454f0780d603ec03f4f0580d601fa781c0fd06ce0b4a780c75d1dff1f9c3b8449f8542188224cc49f0c921262293c07106f60f02291c52701ae148a77dc5e51df53bf624581669df7190c77cc4ed0d253bde34385651deb1f743cfc7eb0f3d3bce3218ef18bca3bbe27286929ddb19742ce85e71dd71a1c34d87db1dd31fbc3f64ee782320602772c45308aa00d2771c20105460902770c4f10892130276fcedf095612b45a74edf969a12d45b64edd9dba2bec25a8b169dbb12ac2568afc9db72dd45c484a916ad) (ReplayFast.packedGroup 6 0x137c32b8fa2a23f138488ac17b09a9441e2a985510069440e22884d2a1ef447c3c887b521ee440c88a86931232195c8835103a23e1e443da85e12206243a87bd0f7225b44b4481512f8c8e15d2896c4e7103544ae04480870b753c0615f8f00a25318fc3495127898e23da892c6090c0e075429f41e38c12036a0eac1e303aa036a891c12908e5447e87b89032232447c47b90f712064486284853aa23f43dc4819119010a022488ec4c5223713bc29d5119810a022426d84e3222f23dc87788d4a2230b141b750fd84c6172a87bd0fd010a0224888891921ee1a4c32c86450cae235448790ff1036226c3db8f330f2605ec87788f6a1ef021404490f70f6e1e4c26f88f721de441646a84eb103543de888891921ee022404385bb0bce44143545111a22243f488ad1050d26191442c911384c60cb2888c4ed1035443e1628632a21b2474885c5df10b144260fd826aa20f43fc4875105868e226a881d0ff123244062ec8858a1ff022404390f0a1fb179442c50fb8fbe1eca87cc6a3065d43de33d88eb0ce212ac48f50f5868e1aa2879c089010e176c2e9890f123243c62a485bca1df111426350ed80ce1d947d68f7d1f62002c11750eb811603d406d50e98036086a873c4df09b143961bd83bea1c70fd41be8f10a1c3016c11050df87b601e286ec6d30ebd436e1d9901b00f54366020806501c202543e990d78dde1b4286ac28b0675434e32b8220a1a315542e450cf8dca43363a7833aa197038c0228096a193139c0cd50c7807e0f341d990c5a03601e2861c5e5081943062678ee6a17f031c06290430aaa187a85ec67b0d5142ee14f90b9a1020b3a85bc0fb216b014c78250b388ae136c28284d2a1630dec248905c8db30a3c0fb86d8a15f03940228094a0cb175483250ad8d8a01ea81cc55d2071165e018810d021e0f1c2c9c5930b2e194a855c6950a5942a627490a78cb21a4a852c08b0331428e2758692a143143429d509f870e0e143294f8f810e0a447c7509d9f0608ba7eec2ed1fba3e24116509b8c0e1a9a84cc29f01fa0d94165509789e2072a84ac1f31fea3e0c1165093882e1e6a848c06d0382036a847c67b0a1a1aaa846c0791fbe0252845c6cf0ef610f2844c5d70b9d421e2e990858bfa1732814c2a1205140960369024a10709dc34950818bba1a4a83fc35f20fb0b6c199507b868a036a83cc5dd1df13c660e28f18a0ef15542e750758a6e10da839c375076141c62ff80daa0df1764140506d82120532835c577078141a60e580950da61c22833c381074d416e218905a9e330ab478c50658a9e173a831cf81023d41862e985cea0bf3fe421b505d885a0efa82dc6a52085416631285aaa0af13a423950558a6e072a829c13520a33e241194015826a3c9c00a504d8f361b9c36287672099413e1ed807ca09b01ec00383b0a097195434950498a6611fc0e58fd70269411e02680f31e094116243813aa00b1e6c8025043855a1882820c467023d40fe1bd83c684f309e4349502b8d9201ea80ac3750765404633d86a6a01b1dc421b50098bae1a4a7fdc6a5055a0d7a7fbc573074d3fc6364807c9fc30dec1d346d9812a1b6412b419183221a4a7e0c4e503dd0e061c0837f0ca53eae03b8f851f253e6e20c84389e4b19ec28686a6862f13ac0cb430f861e192c18b444d9f560eca04bc083012d089603382248897112c2264edb80e23c9235ec41b0d791ace03486b28fdf06847cd47e981d640523f3c4171fe11f8614a90108fb301a47e047d781063f823eacedf1db51f4e0d0902a8f9b06847fd47c3882a40223e0c08320191efe02d821a80f7018c03d407780c601da03cc06300f101f6031807c82e302140b8422d80ce08b20b9c08502e50ed603483b4876701a41d943e181120f821d8c06907610ee603483b8876f01a41db423380ce08ca117c067045d08c603382308277019409d413580ca04d209bc065026d04e603281388267019409943df81120f7a04ac08301290266041809884af021c12b43e381120f8a12ac08704a91ee63f087d28f531f843d447438fc21d0a3d0c7e10f411ad63ec86b48f0b1f643c247118fb21c42376c7d90dd91e6e3f38ff68d631f9c35847698fce1ee23a9c7e70ed11cfe3a9873e8e471d4c39147938f361e4a3c0c79b0f011ed63e687b48f571f343d547a38f9a1e8a35bc7ef0d6d1ebe3f787ae8f4f1fbc3d347518ea21f0a3ccc7510f311e263a887888ef71d443bd475b8ea21d6a3cbc7970f811c4e3cb87128f2b1efc3ca47878f7e1e1a386c7bf0e191d5e3f487568c7b1f5c31e47cf8faa18f235bc7cf0c79005635b80148d6b1ad400a46b18d6200527bcc0671ef13e4e08380651f2540ee0cf903a9fa301bc7e84f6b8cea3daa7a1c08f1e853cf60478f3c847301bc11c424180de090211ec06f047908ee037823a847f01bc11f426b811e09aa239c65908e50f0603883c0829b01b40a640ab811602aa2bac6570ae911e632c847888eb196423a44718cb211c223bc65908ed1a2e32a868a9dcf02347734181811a06021e1c07107850f1603883c4877f01c41df4f1f87063c7a81ec0511e0d3b8e0378ee2a07702140828170a073156c01a4fbb81d23eea7d1c5e10d251c9e7d18726a06f17942024fdd8352019c1768fdc878f01c41e35035837214b2819c5290a5640c622b84d8a05f)) (q (ReplayFast.packedGroup 6 0x13843494e6b848e0914735526190d6497e11588b8a4bb0094110525b8b4a088292cc5e51eb1495e365876307a21d8286ac1a321a94956341909ea4a70a2411252518d6608ba927c64d0ca2082a926c2db065d492e1ba83cb076149260f99247852e08ba922c437205740ac3ba52438eb21db2920c42f078148fe2c891aaa47b0a8c10082711e7a174c167523b8cfa1aa291ccf69047148de25f81728277069c083813aa46b01940d786e4a4671164918c38b0ca548be1478232a45b0454246814ca4570e9402d8574a3e3476c8e1814f23e148a63da8790a44f0c6c1b6522580da01ac0f58164a44701bc11d802b01b548863ee879f0ac5487e33c86a6a43b113c90dc6830ca5486631d82e8a42f0e4c90ac5490ac5484e33e834b0d5548460db916ca41b13cc90686390c6e16dc907cf7b0d31483627982d52411482e1f7840c920717ac2a489030b6d482627984c0a40f15243ce87af0b6d48162f4854b0b6d480e2f280a904fd41de048808f20ed48061b591ff855e18aa8fece851d2216d474b51fb841a15923e4c7a10f9147e639c82e88327022c04681dd0325427684e807aa3ef07ac1b651e9819a032c048808f0c8e19cc33891e88c0719e430151f58122023427084d6a3e700ac11c51d989ca47628f8c44f0a1a19ec24d51ef83d60dc28f6cee90d354796048808f20ca022c01680190bae4792842c5d3210947ae276840aa3d3173c2e885d30c41479e2f3869aa3b317748ec51e5874e10328f1c08b0032023c015822105014736045808f058a47328f0c69104fd477e045808d09d604a40cc51dd8cc61a1a8edc4e322154766048808b0815475e2a48564a3ab168411051d38122023426e845109b1474600c802b043516062c08652a39f434c14051cd8bbe09fa8e5c321236d472614091c7803200ac11047e58fca1a1a842c091011e421235fc6bf0fe5471613b82ce8fcb1b0c3f251c38a1a14f28e0c4f3098540c6048808d206146fe01c908ca37b07741b651bb8f721fca8dcc5fd0c6546de33a868aa36b0a8c100823aa3673e1409951b1853a46aa103c2070412194a8d7c65304120cca8d6c087050e1b928d5c1f904751ac603381f30d6146a607e83670595469e2bc83b6a34b041c37051a387ea137c88251a1811210743cd519f852a06c47d8519d8a6614dc6d545018a621402731c5310a6e398a8cdc6650d35466607e9197836e036a8cac4e523270fe4349519181fa463e0dc80daa31b10bc1e2518b853609ac16785d30b911fb63f687daa313152477b5187888a130a8c2c5691deb3bd4343518188b2123c1c38652a22b01b48c050fb88ae44522b3c5490acd369e8b680db011a0cca6bfd0fb0b71357e31586c10fc5355686283b08127019404485b51aaa369c6bf8d5f01c601041bc81f70206024a8c1cfcb098546060388498a2ff10bc353517d81ea371a8bdc3d1076d45e625f83dea2ef1d4439651759ff210e28b9c4030d2545c60fb916f8b6a095a820c049208145b604782a501b545ae79791698bae172a8b3c2a904711bae1ec84670dd601e28b2c103020e36c2375c6eb023d1b8603286e0a2c7040c0b8c1a702e23fbc09a500ba016094a8b0c05f0ae608828afc05f006945762ab915b8d02194a8acc0c7018a1a9430f5157858617948aac0a104fd1c9e14382b50e4e094a8a9c5e10ae9454606c80c7229f01fc11d514d837604440a6514b885a0f1240dc42710353e860d08fa1027145262dc9147866e094419642d58f261fdc3c887b50bd616dc31a8698859b0b5406282cca28b0d048a1c2db065944fe27680a9033544ee2a38564a26f15f4899c7a70f393ede2a38fb6a25b139c29e511989c61a4a88bc4e308e1441622b84d4a20317ac34d50f7866e3f1a879c4e72095248e152835e923f114423848bb8ba61a4a42cc3210d15206e1c183c08b4f22ec2d3881b2209169e2d3891f0caa216434985e30bbe16aa48cc5e30d25243e32a8f0e9207158c47bc7a10f65226e2ec8692903712bc89647fb89ba114423945a78b4e1f7488045a79136243c3d885a721fe24622d3c7b10b4e43cc3c680850112206c48191190d26190c32c87fb222d206e3d885a721e644cc3c690f712460214044913111ee21643498085010e206c131817b19e144ce3c690f71246021404484df2265169e44d86850b4d24762288476913744043ee87b1113643dc4918089010e176c2ea91431239226e88087dd0f1a226c4819119224f195c349489ba2021f743c6889b227643dc49180850112449c89888f709ba0e7c23b511d8d060c4a886c7b50b79442e2278472a20343dc7b6892291d70e7c2ba48d58d06051c189489b9036226c89b890309ce1a4c32c88d5096622ea44dc89b11ee44dc481910b123a216434890f71246021404480870bb224642dd87b70f26447244dc89b2202443244dc8eb226e240c26d86930ff7136c3fd8081010a020c44d881b10b244fc0bd8cf509aa32bc1a283430a0e027406d511b84c60cca880d1371206136c87b89230cba02240439101123217ac2dd87b50fea446c34c48eb88a2115c46a84a711d5450e48c85bb8bd616ea8a0c54f0b9144fe19b84db02f60cbc89ec6450d2544de89b913b8962235289cc4df07de134a89bc129103544d63418147093544ce47b913189e61312893c0850112110422891269f47) (q (ReplayFast.packedGroup 6 0x344912888c81a301bc0358d7d01a60344013801723b614347fb83a71aea16942d08f030c42362c41e8dac9acf01ac08e806d02ca077c411485b80920f3c41c8481023a12cc42d811d019e01b4035802302ca077c0c091631ad13586038806d0932437427791a49a870fdc34948d3835e01862438134809320e4036804900d604740b4404980c201240388d4311a60f6c75648d39ac249f441c804922e603a401d807111a63eec36386d3012a0f6c6f54d61809201c46b34d4380e236846b0927d1a85368606892869b0717742f282d09acf0f6c1ec8eca9ac30d9c34980cf018213b47e04d5389be102a41ac2451cd91ba60388017004a434c68b40618dd220e2024c07100d620e46c78061009106460708094823f1a0c18c404980d601c406780c10092118c2578467096636740c886e9023e13940f7832112111ba6035806d1ec90646024846300e201ac2338d9d09da047e41a807100d63284349404980d601c4036811d019e008c42d86e91aa601246b38181030a0592024c06b00e21ba46a98ca10182005c02480ab0bca1a4c038806b0802368c1ea8d9c809301ac038806d1ac2040c0d381350de23e043748d53023a047c0248d9d02ca100c035807119420642374c04100d601c40368d610206047c37486ed0dde1b5409a80af0129216e038806d0ff6231c24c84ef0a0a20c446584b511b1018641c806b00e201b46b08d8f08f64a3c6d1847f07aa36940308d9c8127010408f406189ca150c037807100d635ec0368d611942047406980d1019e00943499287106a36243fd8473051214b477985d7232a100c030826b1b4206b46c18d990d4a024c42d406180d601c46d18ca101a201842a18693250e36240789195080636846a984130082025a949c4e521014a3e035807100da4a3c6b052918c9a11da947c47f095212b44188908a50f18c4781519d8cfe12828b9c40122e510ee35d843a9d37191c2504d6b8c9612826accd591b1e0f6475a4d5987a60f2c6c6483990723a6c2779115250235648ce815d250e35ac038806d11260f641ed8ecb1c6e11bc23f88c6a50f13bc8ce911500d6224c1e983cf08fa0f2c463846f1b3d46760ae854090733a6c8ce92811ab220e494784ef222a01ac1e7847d0a76238c0ae9286a51f01c403584ef222a01b46d18d610a6211fc29d88e2907313bc88a807100da0f4c46983db1c6e3ab423f8838a51b03a412382890f361b84362800300ed4a2e36280769073091c41c52878a6635b28ced19d250301c4943926d87a60f6c75d519d80e2467493e928107a6350e6a383d71a854676349919d0c6249e28cec32124d935ae277911500e201b40358d6b233a358423f88e29d374a2c1e98e9aa51307dc1124e9b9ab23a6c945807107b64a2475d4fa9851e3ea284ac24521294a2e74d8d5925124a1a3f6c7ed1ed94a26272815d0a854a1e038806b250b363c1e78d92a507177c349528180e201ac65083cb193d494e1219252a4ff182c354527d804e005c93dc6590cae0e9a93cc0d101820b4a93bc17b249946968d2883124ee242274dd1a51062242474d92778966232a74dd1a51ab204a440a48d380e201bc4698e9a9ab349dc038806b1ab20f6c70d527787a601ac1e78d5aa4eb071c0b252738ec63eb47938fb1001204d28d2c52f2349093639d8fcf049949c63268647093949be2d885af0a9a15d2936c0d1018218c42d885e3059d49ae14a871aa34b469441884b5095e2364930c1291045469641884b5095e12a446c88ef21bb13a48854ff7804e005c7fb50db88021a4a863c65d0d313b461f785c89d7b1794054840e9d1311442924e6f834e4692734cef9030138be26e86929acb004c00290da923700fc03c83970eae1b1a437c5470ac521b616283709077437404a4835804e005c2b783a6906301c4036886d107620c424c8835107120c69368321106121b6038806f00da21b47b091cb064249b474a868b1d7a38bc339848110dd21b643688758cee0c7c345486d9aca21b432a80d1018201c40358027002e009443a8221110e0f3c1ed83d51b3a35cc1d3824309d23624169887d8c621a4a43ac5a10b4a498443a843510fa08ac48d4d659aca21b271cc2d91da13596469888692030dd486348e99cd2092474448d380e201bc03583cf07b635ea436c07100de01ac4748d651c7249c418f883110d621b46be8e9b07a6234c48088a491a701c4037806d00d635f4715926f1d35224e44984a3095e22a2449c8b1094a238a436c893095e221a41bc4a9095e20e4480883690d721ac4368e6f10ea12a4257886f1202234a737c5a30b4239ba436c577045621d425484af10de2404436486ba4c221ac737c017004a088406880c105a649ac12282471cdd49862d09260a4d7030406882d300d6005c01282211aea01ac92fc2431b153b462a3913b0cda3dfa480c07100da113c24e487590ea08ac4804e3981a6033c33a926a907b15e4121883c9acb3b4471c8d6490d721ac2d1925ea4e30c844744835895220d26b2c07100da01ac6b284811b493b46474832100da01c424c888c91d349b44744e3980da01c424c8e391da249be1e98481115123a60368071093201bc75e8e2f1d2a120434586730cee21be474886f045620e2936c0d3019e1a2c8db926b8ce214aa934c4e102f60652933c26d059549961a3836ea4c7) (ReplayFast.packedGroup 6 0xe2c1c48df70cae18cc97492110c961a841974df784be20541fa801f044237da908c653064a1aaa6b5c25b01b648440da8d6b065d496e1ac93069bef2054797932707ea009c1c4837d0062007c097910d04be496c14183fd0122096c05080db1bee14fc3499211265137de14180a11bee48440da832f0c9612844c0898b095625f297bc4f30fd937de4bd8df71301496e82583fd24b60a0a886c81507ea00c41be838b07124c9c1958181018606ec0d9910d04de09b497b8575081e1a3c32989870cb6262c4c189330a92409a97bc3f50062007c097838b07121954329868925ed443640a83f5006206040d981bb01860cac00f812f07160e24993825f221a0a0c99686570b4a194c78292e90cfa4caa996d15307e94cae1918162a2a7007c110510d902a0fd4018818103660ca40b7837d07164c9c12883dd04e60ff48a993070a7e261c4c0897f131a260c88691309eab3d54343510d8a9244343c8532784b60b1477d83f5004e00c400f838907160df4993932b0506103c3478633265a0c941a386530b0e3e72996c2c504be0cbc32586ab25d20882995c2c51df6024405083fd01b61a4c1a293298c8a0cba993c329030206cc1b74efb885618ca40acefb10294c96956816aa6470b0c14153219e020a0a77dc4df02f63bec26a531f875e15ea2dfc54b0be216fa98dc1fb0ae9205640a931aa63b0efc2ce529ba5362f8a98dc4df2633135498bc6430d254c562dd85eb0f6a1fd434d531387464bae10c8574902b4bac40a53118fbe3db2975c3e707d60244988880304be05fc26f92eaa623137c966530f8f721eca986c5ed23354c2e0d980daa6134b242de52eba5d600d4050853f081e03f402f8282a60f44a43554fa180ca3e82982c4af0962267a981c4af09622f5a980c4af09622d5a97fc4af09622f9297ec989131a260c1c98902a5f7197477b52f98092229297bcf0502c54bd635686ab0cf24aaa390c22b0e414bce33886aaa5e3042c09752ed895e12c42518bbca5d318cc153859f0c4549f60d981ee902b205426f83e707d602440bf825f0d2649f497580350cae1954207805f05060b1c2d8527da4fa103a40ac4df07ce0fac04883fb014e0284974881525d7096c0be80daa5d34ba49754d098a6214dc68452eb812205fc12f880b00694ba6893826f02fe04bc04886930caa18fc32092e925da4baa977c2a70c3d4bb619486ab06de0dac0d9831b04b6097c11c861f01b601c42ce85a8a5d30ca431982a725d24bae0be81ef1bed4ba61b781b301b6398e02488069bef4ba429885371cc6119c6fb52e9a5d23b3c2998e60a5d3119c70f85331be949160759244a09306948244f8f83523e3a94ac0eb2529476e07391da9b1703846c551cf8d1a473a92bc0eb24ad467e033919ea5cf039c0e54501882e14027eec2951fb9165e21785968d7b03ac35e52b381fa4aca3d4c5d90f514b960828092a5c7010c04a520d8bd6483291bc1ab246d482e26f920aa43b196490e52e183be44b28d3c423234d466614f919882e3041c0b852df8082025296ec29104a51f9e07787e68fb30a4c3ec52db80721f5a96bc4e125ad4a0626e9280a56b080c95a528780be4a1a910c413244146960df91a490d706fc43541918082064275ec4ed1d79479627291e49ff707147fd50fb89c243ea3e9c0650fa51f0606f87c0a28317548a050d38b0a434a860c1bf21813d0e2e18f42a5b315e492852d782f6135a96ac17b25a713543288332a5a310c415380da91db02244768ee111f14b3e325832ca59b07ac29e52cba596215c2ea885ca597178c2ec8910a5931ecc3ef8686a58f0794896528182f64a02962c1f9047120b62f0882d0bca215a416c5e50bae217487f85490f661e84960882ca5870b6c18852c18422159295fc67921e94af62f392bb869648ea95cc29d047d1c7e3cf871ea56f00bc00d82208dbb1b74000800d1aa94ad617a823ca5670d9c0f752b183f208f2957c0e924a10ed61ba83b4a55b41b40b652ab88560a9c2e2861ca4a3359492852a9886207143528528a45f07dc91752a78cf6115c28b8496a54b016c09752a389c611ca950c0fd0a814a7e3c787930f421fdc2b286350d394a7694d8be10bd22f9a94dc5ed0bd62f6a94cc0fb05a54a5e199826d1e694a561ed853708794a3e7c48138a50f09b410fc57303f6087a940c45109a9494e0728419012d491e3298381244b156401a522186ee0f7a79ec589248123a61008f3c906b23a41238834a3b7069c80c8f92a34b10a42688528a32b175c2ad83ed0b91458e497821112ad186e0e0835e8c33186406c861a8f53098c13e463b8bda1a6c3f987430f520bbc31d857ca26f151c89d85ed226d434e32386410c9a3da4834c29d04753fbe7f781729fef016405548e38cbe151c91086869197238c46584ab118d238e25884a711c503462bc92468093012406883d300da01ac1e78d629f8313b40cd4f658daa1c4410a4ead8c8618fc2504e6d830a06026d2c5e11b43195c7774d8b808241a26b3c1f324a5358625d852490d713440c0485b834203b4370483d843615d241cc2530e5646b241bc4610ca5034602483d3009220e408e806f00d60f3c2408d7d01a2358447184b500920f3c94088e311de0c8418f868910d620da068c04907960f3c0358d9f10721204940811d09ca216c6b385430a76)))) (q (q (ReplayFast.packedGroup 6 0x30743bf8c510b76311e25884b317a930761ee8c1d17b612c46264c1d8962312250bc4b118c11f565cd84ed0faa285c8258b68942f13b41ee89bd20964b1c60f8c1d17f6483460347d59da6311c5cd825107ba1f5450b877f25fa16ec8788b8e942f2dfc5bd8b830a9216ec3d987a12582285a3eac25107ba1f545c0877f0b7a15245c84c47973613b412883dd137a412c9638c4b0efe31642dd8c4718e9316663c84af17d9312e62c8c5d189616ec2f587b10f8e2f8c5e34c7185b20ba25cdcb9b18e22d945cd8c7109624b845c34ed589622e1a638d2c718e22ea660184b5175131c69638c56804f009c76a4b9b89da2e6c8258c18973713b4638904b173531c6276904b258e4bfc6384eef88b200d2612c815094209441ee8ed3249a4bd49748c25260e2d841288eeea60f0f743bf84b121e24c06276853b09662f2a97ec5bd0a922e4a612d2f509da412c5b492f507ba1dfc87884ed20964c046128c62a5d34bd477092e916ba13b429d8b7989622de297acee1221d4ba6276904b221e2e02926c81509423b84926910f16c9493677084ed0a76315c9194c73896231ca919c4ed2096443c5cd477f888a02a427683dd0f661edc3bf879321de05bc0cc811d242348442345229920648461c78ebca41f1524331930883a3074406d4eef8a9216f43d987a11d7a0e3c90a4ee188560fd41be8ebc9dab034c1fa46af86aa1aba769c4ed224d353699784f30f261fdc34c4c2583be14fa60dceef0c7e1a9a4ebcf010c6525ce272904a8d5f19f435745bf8cf21672250c81507ba12842df89730cae275c6128eef183626b2612c6571da6309476a8eef1a9a3b849068f1189662652770c4b113853b564f789c91eaa3bbc4ea4c2593da309477789d89da727c4259899c9cff4d046b5d3110fe5353625889da98df051c24c4c57896212cc5e74c51896212cc5e84c47895e2fa2608c31313d706ec088818093af195c4de8eef130225ec258898a937b0d1c97a49738b7e128412d88151e5e0f744f58c1104a2275c2728ef30d2618fc4de8973188e26c45ed89b2988f18fc62384a70966125c4c84c478c7e27344fa85eb1a9a13ec24b89c092e727c44d7825113e626244f089cb0cba152422285bd0f661edc3dc879305b243bc4b9816f185b0d049264c118856187a4dec9ad1de627b425384971379275e60889d718374c1c4d349d79836276c4ec8bdb13ad306e60d84b1184b273490689f4983727cc99b89e0982326b460889d4982f1f743434c11939227bc5fccf5513d92f6e2dd865d259127ae5ed84e50d264bd431f83590d4e10ac1fa89eb06fa02847884bf7a4660fd25edd2f5068e25ec5ed92f506aa0d1c1ee8bf70d4e196c33d896312fa25fc4c182d90886152431e87931dc226025fbd2f506b210ac35083f513d60e241c5837d01424844347840e97b74bd41a3898693d70fd4013916c93cf0cdc0b7832e8b7f20543ea8655094209441ee869309ca16fc4f5898712f616844f3898c93d74bf44c345bf8caa1a4c2728e7f085620543ea84a11e5e09441ee933b0b422f6c4f58bf7134e16fc90689a48b7f4ba46088bf90cca16fc279920e97ef168412889e793ce31a44eb85bb0f661edc3da87930fea274c4e190ef2336152c332844502de0cdc3dc82d7065d279e4f385bb241a17ac3d887c717c6264a4f3c9e72452272a4f5c9db13e627ac4d085e9240a10d43d887c70c512f8e21a862897b7306c5ed8c1718062fdc5d48d6b181d2f6e5ed8c67188e31bc5e785ed239630b427d8ed497b73094279932f0f261fdc5f19341095e2f6a5f1c4af17c5309662b8bc518a210d476991cb1849306e6398c1b095e2f9a9a0c6650bda1a6299fc54925814cf6108913aa4534cbc91485bea66f15242de87b7266e272a99dc5ab0ce62162994c353062539fe40a84a10caa1a4c2728e7ea5fb25ec97e89789cff39fc3ea83dd130e26044c68989241a25fa76ac3af1da939fe1fa80271cfe0b0c9948f9ea67317ac2f88bdca6530d1419081d706d94c1e4d289b3241a26ba634c5eb0be231a2974c5eb0be2304273fc3f5004e096c0488e7f068a0c841b54e7f81b6079c19083709ad717b427984351db11f5632a86710d4e10ac1fa838907164ba2250c25b102a3cbc12883dd264e35ac06b842b260e13941fb863304da4ca473f93390aea1934327864709421f525d0c4ab096a2e8299cc9871302263499d933916c14cee2a485bd0f664c444c5533989622e42250d32d09420604197814706bd4cde3c9932f888a48227aac445241219747aa4e7f84a2426c323867b0aea39fa994c0d704b63cbc12883dd0b4a4ca49978e7f9cfe261a99ac53508754cce01a82e32663116c329532f8cea1a2c24c84970ca23b9c19782fb06bd4ca6338909aa60f10ac1f280d7018e034c886853b0c664c9c0f79329260d4cb60a084a0a65309bc207912700360e9a983c26f081e4c9c12f8f2f012200d40c083a300ba014c12d904b0d26191431f86410b5a0cbc2ce835f05f20c240b1510da252426a721c4fb185537de19b87ec9ad72054993910d1bee09bc87183f506fa0e2c1368575058e0fd41be8389004e3cbc4c3897b04a202441ee8e431ad639fe4c089830a9216f43db897f12fa1e4c7704e439302260c49989790726084473f8e430a6a39f2974c671242137de886881507ea) (ReplayFast.packedGroup 6 0x19dc32944a1804e221c79783dd094220f450a86570bb61a4c5ae8ef907ee13942cf838b07ea036406b8efb055e2fe48a28c4b0e422fea625c20d0aea19343278647066606049968aa1151612a454e4721955627f4532872115492fe65fc826a942b1284013888716ba2aa444385dd16ba009c50a842b07ea00cc0188c4b01aa0d0c153832d066219147344c4b84d645146254a15910e17745ae883d004e18cc1608a151897299433186870fba1e7c5b1caa3267e27f250acf2f07ba4514616826b11d200bc019820907ea035c0c08ef90c7e167450a4b5d8bba2d749938c4a96bb177497a4a159556443455249738bbe443a250c973004e128453c4973804e221c50a8b9f16ba2dac5af84f307ba167c4b98b6297f72fec60f8c07182613cc4b94a15804e31cc5b58b690cba15248138a14a21b197496492289ecf0b6c19a4ef585c60cb26d0cef5242931ce0138b60973f176c6d04973a4523dec53e483d910e12845cf4567842227e2013c8870ace12845cf883d173e009c1fa803306fa25cc304826b1296177477c84ed18a2191492d8a171b4d25ce1fa803312e52e7e1a386ad18a210ac304935107e9285e2768f6692e7177401380910d5a1a9c1ab83590c9618fc06d826b1df2285c199483d8bba20f2250c5dd110e009c0488b9f0942496c8868f008acf17742b3480383ba066a2b3c567100619544b98ef912b525ce76988039836159c443880312e52fe62a9931a92e70f745718ac1159a3d5457048038ace128440182c51d7a25cc6398c8692e7221c1be83f508560f742b389731daa48ca4b9c9d517f227222b3c567110e46242d289730caa3be41ee895712c215248b192ff0aca1e749a78952a313159c769c6550d262e7e27688028acf306c2b3463d80be0e9a2b3c88707ba159c32b863d0d2613b44b0895f12a63d544aa4b918fba3db25c0c251066529f62f886650d3118f62b38ed31005159e44383dd0ace29f45c08b9115aa2b1422293490a921e443c987b521e209448a28a7305b219a431e4b9187ba19745cf918917221524980d027140146262588abc973f2afc7aa8ac8972311142a4865d265e13cc3c787910f261ee43da87f705ae43c48a38f6297032ba42588ad294fb159c44383dd151229f453f8f55150d159e2b382c50943200c25092028acf2e7c8c48b89110e0f7440184a101520a041068b9117024cbc3c787a10ace0e4c5ab51898962197440184a101520a04106918926012e7e5cf84b117154d46019826aa69f1e2c997534d82de0cc29a5c02f04d54d26562932f15a14d1e33a8652910f17744435345868e31429a1c25122894cee16d9145068219dc18e88e9062128261088a08a66f13d434c52fd8f4e1f6a576c5470cbe3bda443d2fd09be221c576894ea633152c2f8931ea62312cc2588994a6131a0418a5307a02e18ca97ed2fd110e137c57684df2096257a97fc5490b4615944e9879d0f5e48a297ec4df0a76137c4438aed09622552974c8e925854b56153832ca5a719c435352cf8cbe1a1a92ec4e125a948c61c49230a49b129c2588c28871700cc00f838a907b0364063883ca453152c2f885b6907b0b2c77d438b87160df441e520f896225b28aac4db0d253b863258f3298c30d5433e86aa98bf317c2518c34989b19441974c1d89c22bb60bd9318910f137c25092d5100712844018c4b110e313427283fd04fe0a0410c8aed183a035c6308ee103820fd4018812f0b4a455260ec4a11006312c4438c4d09ca0ff413f828104322bb410b82bf058e195c0138091183a07bc1f280350b4a15b4171903d06663b9c97881110ca6483c1af82fd02c5483e1aa932a95db0cb419882db05c62bb497881810b4a06ec8aac323207a058a443c4a11006312c0138091189a0ff413f8281057e4adc8aa8887241e035c0de83f51e6e454a907c18120fd221e196833105c2221c110515598a20d6460e81812136192c1994c51a59e1aaa626c53b0942200c625897b09423144401925b2096312c6264ee1836606dc1984c75894e26da630c2db06a60cb2628c4a118a2316689e833298a3412c25088031896060401883f5221a25ec626c98107ba26344c58f5512fd312e162827d04fe3bec1fe827907ea1914018833318430cb40de81809007137c8938802983b3c046268c1c9007024425083eb07ce137c9698c2102fa05fc4018f01183a312c13e81fd065a3136156863298973c0401a8c25814e09fa610c4df07ce024434982c522ae190c322827d04fe135419680a702fa0d0c92e80da983b3c048aa80da9837139429d4811a1de204250bc0c3142d2eae33d8652973719cc2ce4b7f818e0fd25bcc67f0b392d9e06b835e95db06cc0f78a178302031c01883f4918313d461048878036007c0c080d707e9205602488c48fab0124460477f8092221a357c1dd06dd1286250881504a20f746128b9b0faa2eac3bf86af16ce2f6c5b546af8efe2eac3ea8b9b04a20f7477086af1da62d849078aec8eff2eac3ea8b9b04a22de476983dd16fe1dfc8788a170b762e4a50bc3dd21e24b8450b4b7f96fe2e0c9148b7a96f32eac3ea8b9b04be096c797825107ba3b843578c1b1da62de43bf90f1142e48142de85450962317c11c85be97571f545cd825107ba26f49638c1d17562f6c624cc09096a2eba5d5cc05096a2eaa60ed2c707ba)) (q (ReplayFast.packedGroup 6 0x2b3c53c8f4f068e05bc6258a65154e21444278a9f0cc6152425a86871b423bdc3ee804b041e112c8014839850e20e2560cac1155e2b0463b84a720631a7c5684c7795422b0663b84b11581400e3c687b10fa2130c16b84ef065a1ab47edc2510bce16e2560cc7715824e447a7817b02de1a7c55c84430e3f1c7c2a48ae08e3f4db438f8a7298ef2b049c88f4f02f605bc54e8aa70a922a7c53284491fb61c7e38f878e959f1a7c5544ac194fe29e42588abf8d3e2a1a556d34f01b51a7e92d869f155a2b223e2d1ed0f892ab634f8acd155a472c55f4aad95822afc9b0933b0d3e13b48868ad30a922af45578a69159e199c22484fb155931a635b879d23ad2e6e97993bf0a4902960528fc095c710b49694ad98122400a560cac121f613bc418817b0a2a4e3427085192066195422b817b0cea46bc2709031158713840bd83eb278d2b060bd85490d3e2afc99d8f4f23fe4f14220864d0ca23d049bf832f06662fec19b834506860944474802501b60f9c96b84ef086210b45cd8ab7261e4f2c5988c330e3e1eca55fc69f14fd2ade634939f18ed1c7e16c866f0f711a7e38f91cb0d3d2ab616c93d68d3f1c7c99d93b324b61a7c56b93cf155a230455f832103ba0dc41b6829f066e1a743f8878d15623f6c0b784ed221a3d041674aad8e3e4ecc9e2864910b11a7e55693b30e3e4cec32a84ed0d3e2b8c279832103ba0db41b8833715861fc43c68ab51fb605bc7a090ba8d3f13b48868aad0e3e4cec2a48ad909e64f3419081dd06da0cdc279854926761a7c55b8a711582199c22482d923751a7e2f593c90d3d4f3610882e5140a27fc4fb866727994f5e8dd939ca7ab17ac34c93c99f72475a56ccad9155a4ecc291871f24b64f245048321043a39e29e4c4f115752b0e7e38f5d16392b067e38f5d163d2ab69d98ad90e3e2b045568ac323ff13b48864aad955a2b9e19b8ac7864246f2556cac70bd62ab434f87f50d820c840ee91ff06e12b6638f93b302f64f14220864d0ca24dfc199832f17f600941a2833711d209440bd84e126763d04886916d07ce4b5c2778f19085a2e6c57393d5156a29bc9e48ad90cce0b643f885470fa14f5638a930fa7963dec34f4ae795ce2b8c2a48adf14ea19b42f482d9261e4f2a9e9c63709854d3627985490bd61a7c9a68698a7a305bc26153cf8cce19a458c4aad89e62ab29e6d39d089246ea9e5c5490b711c562f88714a7933f1c55b930d15654f1e9e3936aa35f46bc5fd53c7824e02940cc53c582f6439c88f83e725da14aa9d9d3b30e3f29dc38f8f5b095229ea38fd3c514f1093e38f824ea78b12bc53b53c38a9619b42f493c1845615f29dfcf5708624bca9dec15302ae06529ddc4290a4948c6215923107e94ece7a7817b27654ee684f83c6a76f031c29553b589462ae29d9d1cb26c14ec63c787910fbe1ed434386350b714ebe06c82a727554eb62188524a75742f429286aca75319e435453a788b2194a9d2c5eb1abd4e8e17c832c92470ccc491832ea3f347e43f853a18f4e1f129cfc5e918d94e762f586690d313d3e1a38f4e9897051c625539b83ea1ad43948252a73307ec9b1539786362352913c341244d4e5633d9356a7270c6c9c9411f828e047a9c9c34123794e468a288e90cfa4d129c7c1471741456e32b854d22b5470622291c0a71b145c87d538b873615d26bfcd7f0d0d4e2627685e1014a0e8c207538785c20cb231dc6690c754e1659784af16094df65af84b516954bfe58584b315f92c867e38f5d16414bb606492fe986310a42954021811a00849bb4ba198624bb45d0937ca7074dac1965381804a082c13280da98634e0c9c08c30a7072fbc60384ad17454e0625384b317654dfe046802b17f530c65e984a518614df65f984a917594d86338834726ae3d5c218852501924d829bdc42908564b4a9bcc54b0bd216e29bbc32f0662023c9b55375811a023c198537388623c4a9b8c44f17554dbe0638524a6db2b147ed8ab8a6d70b841718034a14b0234852536983b6066c0798164a6cf154c1054aef8cc619845774f4f86620cbc047864b1e9d3b867709356a6cb0d1c1b65363853609aa9b0c1bf25fd3d3e1a38f4f06624d7e15386a8a6bb19843318b1698970b6c1aa867d18960c629adc52526b310c43544f43865a3d0c3295357868e1aaa9aac5eb218d4d4e32b82e10aa6194a8a4c54b0be245248cd53518bd618a29a6c637066e16e4261825126994d3e0f0836ea693451434088e92689200e0948802a68b0d0418d92c2a65f11042384d5f9abe3db2996c44f08e14c9e2f68628a63710bc1df51278bb6449a97fc0d5038a3d3a5aec25116b9086e790821aa5eb0b6c1aa832ea5d30944964c2db06aa0cb292dc657248f178477c5233806a0b849235229a28a0d0497449bd937a4d128c4c5e12151443e02a80aaa21b177482548c189e62302500c21114013b4e2798a7c9cd31a042ac865298e708445034c4b91d20cb25fdc333065e0a941354a038422280a013c02716c717748544b5d866e0cc250ac4fb1851279e327832c910f097c140483d8cfe194a250c9e71ec5009e01384a1154e009c250888716ba2d921c5c5db0715128625085a516c612840138bfb107a168c50a4bfb8bba128432a8ef9004e25ea5b1c5dd1da6128250ac3dd15562a9491487b30f422d8a390c65505b6) (q (ReplayFast.packedGroup 6 0x86046808f0192032c83f8020a7eb1bf43634d85888a11a257ccaf91b094fce0ab84989833304c2f88c18a7e313b489353ef806a05e49bb53ed88b20e329d3c683274d4fae0db8922a5f34be402484b111613f4e7e984a709662d32882c50522094fa67828164a7cf0e7c20753e5873a114c23b53e38bf6172a738c6971ce14cc633f9330a7c302340478332a79f02449e753df838a0cba9eec0bf01960b2a90dc457243540ce81984d6a7af03649eb53db85360a842e553d9866e3baa7c5c0d51f154f5e06382caa35f0b648d750e9805e43a29e7c37d00694f36519822b18014f2609a80090f354f1e0818134a5ff0b141414af9a5fe12d457c4acf8ca2193c5674aa781862a9a9e2c2a904754ed661884d8a76706140c4816ca73f0ab43115391885a0f029c2c31906454dfe2438e6ea6bb03dc9ae537d89322e829b6c3eb080905de0bb84d4a6c315e44804af995f22bf42588b04a657186c995535f945a28dc2578a4a9cd71a0499786529adf068437047f38fe635bc7358e66a6bb23f4319534d8d064cc29a4ca8f09622a2a997c2dd265d2aa654c8ad1095e2aa29a2c1c302d54cee09f816491fb031406386228fe723f43f9532f85be00d2946c2ab04752436033928c91fb09241218d7691e7243447e84f111e54c7e46e84a311e54c3e341845b05be194a63cc4eb1dca00d40928472989331e4623cc47189147ae05491eaa603051c1874d85a70a2c4a5c4cb4f16ae2da42578b88969f4df425984b1169d31e65f68c1f095e31e23f9ce871cd6361236ec0690db91d0e3a187f2a5db04340878652a5af176482541db837214aa0e8c1db03a14a0627690c2a44b044c24e51f98cae423a8f6c09d032d46be8fc869a9ad735ac86351878d42194a8c1c65724c5449634285aea0f70d0c83d512382ea0cc285dc5d9211f139c3495031813a0b0c13f4f398bd63ce21f2cf1721c60f9478e5003a00612cc2538a8ca0072a742568a8a9fa72d2c2568b5a9f97012c7bdc4e70f1d3d4627381e50a853d06024884a98ef094463b4f3582f6136263bc3dd0b792e4606280c306bd2d7632c907883ab14ec2a1851103a92b3e1c6936a959b0dec1e145b78a9216da562c50d25c12b062f4931e957f0d1c8474abd8ed61dca558c4e70a852aae33384fb0892460c34c4aa7818e14b2539d37f009605ec5fd8f45004a036c1f3850725ad213e1ac8175065d1ee61ab86090d511e3e0ef85428d3f139c89286a68cdf0d5c9af832c841308247ad8c28841312b45e5404b8096082492d8ac8841319bc7ad925b0412012c2558ab08cdf0824025925b09622a8a225c4ab17e1082692d804b0d3e2b52025c66f159a082432886a30896012c337820905b60b5c3c78549154229a455e8ad30cc611143e88b908f1f1384104865102f613641ee804b223e13bc225866f15a61e3c7b6466f8412194433786a389d6448a337c66f089612c4553466f8d463d6c3378549009612c4555865d204e27f23d0cf4b06e11e3e3ee87db0f623ba48788b5d1ec51c7e20c829301791a8e567866f8cde3d6c225466f889613ac2a4820905b60b5c328869f157e1a8c5398ab9158a19bc22487b90f1e4db40b781291fa51a8e0bd8f4f2789082638f8acd18ee15243518659109e1c7c104844f1582280497d8ad2841331dc2a4871f0d46213c1048f35228a4e4412888e9268a196c3408aaf157a2b4c56584fb0be21e8434c4f358a924d749804c778e3e40c2625c67f0ca6155e2ab92248d471c7c566854908961c7c351865d26011a8e025871f15a5082610486a2964305ec1974ae989f6128255ac38f265d213e53f871f8e3e12ac258884f156a3d6c553484f8e3e12c42a4884f0cba409c5678f5b13f92b3e25a84ab1519213e38f84b50956213c7ad8a8c90cb1114250c7dd0fb61e3477484a1098521860bd886121f51c7e2258f5b10ca12ec34f8abf0e3e4e448a28c2d11d205bc9a2868115d213cc567879326d92b3e3fb8ae114fa2b7238fc8650d3e2b3c38f84f3065e0cdc59087f315c229cc55c8549089231da567cabf10ca1a7c567871f82de2ae425d84490e3d2b3e7998ae890cb1a7c55f886504122b12560c3470cf63d0c85e4209a6fe05ec79a8bfb066623a4104486588961a7c56286a382f61a8a430c51912451a8e197865908a24a049e286a3235d213e22584b100962aaa3c8c3dd0981112e225869f15a21a7c567804b157e2ba457085490f22194432282db14e6213c562844518ee1e3c3d987f3269a2192427c69f15c21524574817b278a447c27792ed0a2a21841988251109e219683c8ae490c3219443083431e82036a3c8c69f15c22ba45608ac5088a13cc625816f23821e3c3c887930f6a1fdc8a48add18ee4d245394c7785b219a43dc4c4b985a0cbc539833705b219a48dd8f5c95831a7c432817b06663cd45fd88e9276a08260bd833304120cbc1a290fb0a2a3d049c04a9f8bba103a503c4f323823f2c7ae484f8bd64e743d0cf7b0b71012e92d804b15921e84258925b00962a8a3d0c04b08971a7c92d8ad480972b0433d938d0096112c3d0884f1e9e4d5c0b784ef18962b3455e8a690a92111433182d91ea1213e0258a7e8f43012c550444ba062012e02584b11582012c34f8a8715c215249c68ac50cf63d3c9ab816f09de461c3c787a12582281a025cac1271a) (ReplayFast.packedGroup 6 0xf6c6a254a3851208ba6a4c0a1050534266848d070a6614dc6a449a98cae19544d489e2833306640e8483b81ca20ec45b41998d1e066431f86450cde46929e3c1ad278d52860758d54a93f195c4dc480fa90e203aa4ec68f0a1614eaa4dc6551381526628f909aa92f195432c8aa8a60730349818c62a92312cca4854958cae195432c949397964c0c5d25491896a2ffaa47c6570cb23f82a46c63f0c8606e40da849aa91718fc3218145093606e40b249a98cae19644d484b113a1522632293e0a90f18fc321806d00e2127280ec68f203952163408318a9071764a40c5550b954f0633693c09aff152c2f48d7ea80706e40d98ee0a77f0d1c9df92f31eae500c9b2547f8c16172a851c659214551f6154923887130e2426683f4a8f7097c1994e819aea0f4c74054798c164aeaa3bc5e3050551d6274839f08e14d369a68034a80310c4a0054738cf6148435553df837e4f7a870c1f921c151c6a208249288d51be227946d8d06051c24e50c789e6431aa35c4db09ce0602921c37707c2490c1cb546982a6442a89ac44f2269519e02e8470a8cb17ac2dc54638bb2098c198832d0c9e045c43585cea627155498954618c5e4aaa15ac7170e660ad2a2fc10b021e1352a2ec4eb08ed516e2fd90d0a8b31a3c0ca52d988464b62a2bc6190c3a10c43554c198bce30643548c1ea7a713cc774878b27a61a62a2acc570d55514e2748478a8a337046db8dc3084607cc1ba83cb089929ae1088a6a917b16d445e4f6580863d9493951f3a3e6036aa20c03d2881513e01e8078820f041c09a544d9e424382853c4e3214d512e1009020a89312ec0c042238ae6088aa23cff30569511634285b0a8871614329523da47a1a4aa20c24900ed50fe24084b6a87b00e403c48b991720732a1dc1150299374604380851ba11c9e0fa8726a873068480c8132a86f1d6c36d4993934226542798992a86b03bc82a5433a56e0532a18c96d127a08ac4e9542f84020a8c11c542d884e0e0c1e3542ba1da0ecca14c00d0026089283ac3cf20e920a62ea8828a84f019403382f2a84b177c13e542387de439aa10c2ab047d141e283853aa83f104c21c422380be088a8ddd1bb0d39506e328864b09354f662eb904aa40317b489d8fb90f3e0cdc3e392008f9318a43e48562a63f3bec2ff85c8a5df1eac3fa52af88b612727dcd30d1f7244ea902c31b03ba0da22bdc5eb0cba152c7b68eeb1ad61f743f181b10f621eac360857b00d248127bbc0f1082e3dda3dac5490f461ed4a0d85649abf17ac9ec836f055e357a930c05f279d492e25f8e3ea22b0a2495744698f3e1df42b482e708d11afe33486bf1eb943e6133825b009541162ee85e50599408e0789022a00306240c04fbf80c64002626c5910a4d26f601d810501ce05cc9fa807891e74ad41e393b900660c0411e48ef8842492a471c4150902492a46cc0f90a8522de20d8379076122c6088886a8dd700ec3754893835e4112446c5c525dd20a62a785ca902b17f42e546b1848a1ac2403c55521f9034e40388b101a601b403584ab02ca22340ee880e900f22c440a880709ea20c43ea4807900e23bc42c888c81a7034c41480d3263e22c2411c17b1899034e45880d3104613d441888d89047034c44988c681a7238c06988b7104620c49304823895622c2069c0d3019e14ac4de88f31062114445884ab0d46208a479c45111e526f622880d3019e14ac45884f511e5232e325864902f643e488f4807900e1dfa405c3dd0b91201e403880b116212ac32488cb0d46203a414c129105123ce88f880e91c704a440748e18e9a0cf246ec5dd1379231607381c911733efc03c48b7916223cc27a84f311c1202e40388b100921f544188671115213d44624807a83e19fc02488b91016192445b8471009213ac40348b7871e01241cf88e3116d202e069867b019e445429488b1283e202c88a84ef0cf6192c036806b0046005c0b2812f096223743f683371641202e25881dd1015507e33a87d4a15b13cc43246b1807a1ac4856541d85b6444aa0dd3cb041a094413e54198bfa4502a0bc5e3252215d2993d0fd04c6279a902c5ed0cbe48142a585b9264e357c20e857d03ee505a87ec5d921f9505e07888389163012445854158d9201e2484c5610b51236623d88cb11b2128c48453e38bba438a89bc599251919963329136a4af105492b53138ba64f8a940c0a925013cd62708f34a5c7179498948eb8bc223aa939c0e325c5482e2eb920aa20b136c882491f89ba247a8f8c4e323e13e1e14c8f868d73019435c440980ca49ca203c4090d22101a226c579089a0342a09c1a1278d35561eb803f00f11c6638c86cb00ee001411747cda4ae0f4479387cd0022000c6aa4e6f810a39baa08c0511ebd503e847804aa81b0b0c15e80daa8170d1c1b782c31e9d501e33886a7055a4bca5a1c6790c2e1aa258ecaf516862afc58e4b43a80e0c845a184ad1601501e7868b431602501c25684b3163a2c3c27191c2a81313942a1540783d62bd2a02c6a9054e19bc19881170301078e30381e2a8070daca00c2a12321315e1a7834d01b507b60f6836e9753315c5d453ff89e63d72991c09d2645187e06280c70c3d4ff606a80d70c3d4fee045809108194fe6046809109b1052e0a5849d27ef4e4424d534da65e4d3217ec2fd0ca541fe324864b0235))))) (q (q (q (ReplayFast.packedGroup 6 0x23c04890649233178c1d292ea8fdb154c10b88ea8fcb195c48c47ad8656194a375c42b20851b0e1e88d168a7b0fa42e44465893610b424e41cfa36a0cb20ccc0e9048e3eec14480939fe60aea023c199039e011c32c84650126263a232c6590caa07745c443638c7e191432a919906ce405c9c24199808e04140248655039e19645d0948d0c7e190c24d849d085a066432b85ad0b2214f423283db1a4e041402380490caa073c32c8ba1291a18fc321849b093a10b40cc853d08ca0f6c361831b03ba0d8c1b38af901261bac1238a37096a28ca375cd3105da339a361c655039e19645c444658c8618fc32c81cf0caa2e8424e86570b5a16242c88577008e05846478c971952327c081829708ca3f84191805f05d6325409b81f320a114f60b083d907aa3292232c1610caa196418d836315f20bb464e4199823a195c32a868d02d203e482394b91e0a16c4688801900a634d4233932113f90416023815702aa1b0c023815702aa326c01d8d3b01d601e4367877b020a07740e786590d7e52f40cc84911a7a024c2988ba28333189469d8d37082a10e2082c1cf0caa19645d09489008e055c0aa8c9b0076073c08e84650d8634ec07581051a6a066429e4105808e055c0aa8c9b0dd6041467993b325b632e2361cc9b07b634ea35fc6570caa16c229eca25292a0844a55419982ae055464d806d01d614c403c8d3d0d8a12443ae8d37116e34e421483fb03311196023815702aa326c01d81b5039e07bc06e80f5197234ec1ed80790d8a1b1c365875d1f021e1c049804702ae055464d83db25ca12dc679853113d634f426884911a7222dc69b41cf808e077c0ec81e9101e11940e7853c88cb011c0f581df08ca19644bd4469981a084451b44658a7a18fc321849b0a0a13bc286804703be07ac23284688c0b2794108894688d3191432a898b131a11a44bf453d808e07ac0ef897c8943411c7828053081d11a62508f6c839f522432b86410c7e195434685ad0b62527460d80db09221814983859c808f1afc233811d008e1a3c3618469033652d429e913f0cae196410e8c9519f6345407380591a363f8429b8d17039e1c3492b453da8b21a3c0cd865502da0c8c3d6836f0a7a1914137832c8f5b083432a83230d1a0d8429e832904f914f632b850b0962525a285ca01159111a63618469008e1afc3d68655260a04740b2816d0fca0b6432a81310d1e276429e90a10a1613bca5f89f48fcb04740b282d902da04c433187e505e20cdc28580928f5b1b0c23486bf08ce24e4a4d949f0cc608448c246c3823a011c0b6831b02ca051c35f86550d8612c45ba46c3823a011c0b6831b02ca051c36146f58dea28ea361c68f0a862db2234c6bf023a011c0b2816d0d1e11a48a693bd12d111a632a811d02da059432c846915f2142e32a832306de0514a44806d0d1e195c29e850b1e9616c2234c11d0caa05b41918657066e0d1c234852f09621b0c5a48a11166e5164108816f24d22c94279929f238111a608e816d0caa0c8c1a3868f0a86119423386570caa2c9c597846916611b0e90789748d7f0474023816500da05b431f86550cb2190ca5a86c30f5a1afc585832329122c245898145092e13bc50583370fda0d1c58a4a0b8cb2282c32b8b0d04221954589863f0c8a0dbc5f786a9162a3db43ee8a65065a1e7c13191d7161d2c2e32c814716b51afe08e804702ca19540b694b50d861eb432c8b0b17e6190c31f849709de195432c8a370cae3034108814505b20baca44832300da04c460083370d7e0d1c60f4c018c8618fc24b86550cb228dc17586410c8a1a341b78bef0d520cbc19691a5285e17245bc8c19182608ac6944bef8cae10c4a06821d1a3614dc67d4b0b85b2047402381650d8604c433186870fc61f6c360874105e60bc419b8b0a93fb195c32c94b313f92c2e175816d02ca1a3c31f86590c862c2c24b94ba961719540b682eb06460dbc1138165291201b40e18b0b17de196488889fd04562a925f7c6570caa16a2585c2af0c8218fc32c859d0bce10c4150862f0c5640744d747ad80da04c4320863f0caa196432188cf180e2fbc0a28147092e0c8c58582d90cc61f9417982f1044e4f3419b8b7906de10c43d646c3a96a0474023816500da04c40b686570caa19641d48f11297a05140a38323291234246038bff1616198c16c86c3077a1f94178833706de1eb6a068aa08d8730049e685470afe0bcc36187aca97f0cdc35f54bd8caa19645d04f11823a011c0b2816d0d1e19642488f11297745349de89a29e2319645adc31b16b528c60738078808f28c40234d018de61c2ca1a4a31823a1a3c823819b0a86024e32a93051e222762023c68f0cae18fc32a868d0c86024c51880471a06056424e90470b5a164467e8d01216e103a680c20d0cb21a346808283048627f2518c6570cb228c41088bf0808f52d404994b10a6e011c0ac8d3a808f52c429b8ce7008e040ca0990630de1024ea5d94b91a22056466d810328261bc47c09047012632caa5cc657297152ee32b8cfb29730874028822103f652de3468f07208e09faa5ac68f0a8552ce1088aa2a963195c32c8bff042228caa57c17b185952b64b9804aa957195c32c8d351a2252a602f8221182f00cc1d34aada81a2ab2234c65d08d2305a80dd01b116d529e13191449eff3dfc2b154a587b2) (ReplayFast.packedGroup 6 0x1b0c07580790d8a1bbc65e8cb9183e32ac3478047027a150c0ef865506460bac0ab89bd195a3e4c6574c1f8caa0c8c175868f02a605746568543183e32c265ec6c301d61f048df4c1f827a068409c49bd811e0ca40d9927d137a0602361c7c10d8526f6347863f0c8a195419181570632141c80b47c1887e195c32a862f0b5a15dc1ed8cbf1a961b44693859107a6351a368c0df0da11ba67c886c51fe91b461228ff51f064922358cfff0f8510fe358843f0bbe26f2361d2db197d1ac621f8cb325b610fc65980df0106177c14080630d1e195c32a82c70b5a18bc68d8d1f07a2106468b86e90b22102c68587c1084e0a5c3688f9f033a1e6a21fc2750d86307c21f83d7182e345221fc0a7183e01c436186b104ea09bc6868087087e018c34786570cb20afc2ef86250c5e3f8468f840508320a4c2139005033a43aa60fc62f183d32de02a812e983f1b0c13a8d1707a21054358826f1a1a189468f8c1f07f634642da8379196e10e260fc27504de343468f82930bbe19042e586c31a2e0f4420a86b1010e022c21f82bf0c4a345401f83751976346460f806f26c2342a60fcc1f0852464265dd41f0b6a32de3b9876b07c1307e68e8c1f1a2646640138432983f018c0d88f728d8709d468d46b184ea03ac68d443f857e0b1421f80e701be33ec7ea8cb0887f177c21f86b1183e09d468a8d1b182e1b0a60fc9bd181b0f6c68d49bd8d1e303420746b1857e0b143588d1b1faa46fc65f46b1887e1ac467289bd25b632ea4dec68f0bbe102c4de91bf196126f632b805f044207e40f880250cb209b460f81370c4a32f495291bf196e32d4655828f007601e436286cf0e4a1dec12b87e7087233a42d98cc1017232bc78e84bb137932f632b86590d1e1954162819725b632dc65a8ce90eea1c5c65c862f1fc20c8c6618cbd05d61f62674c6250fce10e46608411037e1192672d2db1965332e02e812e8d6310fc13a8d1507f610fc13a8d1500b204dc32c86251a321ac403c803b199602a409746b1882645d221fc2bf058a18941c7803f087e1ac413a8d1b07ae01e436486cf0eea3394a0f8d1899cb09d403c86c50df6346c09b86590c4a1dec3f38d1d1d7a029c097886b199640ec67646b1871e1a3c2ef840e887f00fc67d8d071faa0f5c658843f215d119632b82c70bbe3c047cf808b239110fea0a86d4826f195c32a82c50c4a4adc09b84650212042c679832302ba0bac3588cdb19da33ec7c986f90ef6346c07383db087d1ac6018801b0cae19641d38137058a1954679832305d611940ae810b021233a43588cf719ca3e4c79386cb294a513a674c0eb01ce341a358ccf308ca05743588136944318943178ce719d2106494a46b18d621a3c1ec854304225252358c68f0cb2150ca5286b1144212c45124cf388ca042409b82c5058e195c95b8d11007a33cc01180291e023c447c0c07302d53c462088625024234ce0f7852f194634ea679c0d708ca04240858cf30cae4adc6888137005e0afc69981c51a7a3e047888d349f0300c400d927a9e2304dc0118029057e00bc23281090cae4adc688810b19e634cc8cc8d0301ce33840808f811e221b2a7c0cd551a753c460d38f270e021c3409a909702e534ce670863f0c8a0c4c69982391a4609140f98fdc8d63195c32a8bd7042228b2232c13700e6008c014863f0c861ac4a45814108ca3c02358c137057e189432b92b7004600a434794bd0a5e150c29d9191085a10a420886b102ae3c446658cd5007a328a788c03b008e328c6a3848119cd328e07583db087a3fe403c46b180e6195c95b8101005e05a409f8111047233cc69d8d111a6e34e4691808501d60f6c1bc86b0949734446688469827a011a09bc01b058e3c1409b413d8cae195409e94b1094e318c1088a4a827b195c32a8659094612ac2344137994a006c01886570cb20e9c651813d058a327c3178ca9083234c409f8c8f05d6040432b86550b5a15dc7888ca106ea0ecc3b18f27090204da788c13f004600a4347863f0c8a195432c8591063246641de842d0a762e82651c01b0062195c32c83a707aa327a09ec2c5003634c409f8c8f05d6195c95b8c95020200c432a8659192604f41d385ad0c5e06840998c9f0aee32a437b83c91efa32842c88c97052e07cc119413d99260b1469882eb0202189409e81090216323c64881a702661be43bd8ca29a6319541918c9a994703bc21fc537087d04f664980ef0cae4adc64a82c7057e177c3128d310c5e32a420c813d0ee610e209ecca9191a00c401180290c8219143218fb30da60644645826f0b96326414981f504ae16d465184291e3a036c268813d023534c664980ef194e1f9c29a87770e1a06940e54d09a36a46c41404c1f8066007c8e74c19a1ae04e260bc059291d303634786570cb2017c205837d074d3006370840917e700441d84bef866606f41964ba383b215025bac64f0b860cca597c529165e036a5b6c01d182d20f6227883c96b7177c8f14b498122023c8304b378bc22cda18bc08b011a0c5a59bc4e9073e4fea597c0cd019202440469032964b176483b4b138a56136c26c4b0d811e02341aa8f669617023c046907c849b09341744a658bbe412a51bc4e9073e4a444754a338bca3be2481c40f08160e3c1ee890294230774094913e9417280412f9382940300d40bf937693fb)) (q (ReplayFast.packedGroup 6 0x21c9444c979b7232461948db0991b05846de4c1f9b8e203e2bc842301e2189c5258d4f1b7a05846d986c3079e1dd47d683b3076e0de43e0847d1b8a203c6e440138af2108c7d687170766004c0684a4b81e20a5c1238a2187a24b624dec1551b5d26a614480671ee922c6000800b21391c6e38d8dae901f071c0d0819f1b5e36c47e088b08ffb32ac349461b882a186c3b487712045186e214809100de0674146862701e210542fa85f70b661a543fe83b31f5a1dd421e852f234a36c40d4819f034e36fc6d98daf05520c2406d81e70c351ff6655837306ea3c746e084df23251f4e2268dbc8f830034146862701e2105403490048f7b46d46dc47619b7a1cce0ac83d31a9d11362c0819f034a068c6d88dc91b7e45340ac847b0922353c6e183d3089a3eb43648760889b4534245849319561ccc226947d1b6d11368a68491065236e46e181591a9e0f4c23d848b092602340368cab089a372c78c86a51ff60d841938dbb0ca6091c15d8625217d113622691a7000e4312226c4230af207dc043829700da019c655844d076609143b28fad0ece36d47be86cf0fb20bac2c38fb102ae240403c8db31b8200dc0cf81a5034636c46e48dbf011a04448a6849309163c8419383810069161e073858182ae36ca250c29908320efc1e0847b092215dc6e48697036217dc28087950f7911a60ac8dbc88cb161c2c0443f8a6e14c472542bf8912123c7b441898a8e15fa0c2c4950ca505de0a28168827b1a0c24d413789c205da082c4ed08090136075902b283d011e0c2804d026e324c09e815d02ae32346478047090211fc6508ca700e2041209ec185026e326a082c1b9085a1192026c185058e0b1402682eb1a620d8c1628655009a0bac1918cd1027a32e40c886d70e1a071c34786571a7606246708543020a292ca1a847b033a50ca0c4c1910dae1c340d09434827b0b1402682eb030a10fa09bc68f058e177c250404d838e1a3c2a1804d0caa19649c78af8809b071c026813702ce013c1638f04826f071c234816a809b01340e38185026e1a3c32b863f0caa190c16285df06460bfc17c82bf191e059464e90e1192a06246848543194a164409e8537093a1bd20c4c65904de32dc64c818903ea203c64842bf82be0134162865506460bfc3e08cc50342071c66a82bf08f6340409c47c1838e011c23d82be849f10bc12746d98cae3ff2127d1370b3200cc1e3404d830a013464b8d2302be05646668cdd21b2411c65a404d809a093c234c2c5030a34c40a381c7057f195432c94b51741093e026815102b233440e3804d058a0544a5a8159030a0afc0e3868f055e11a46888fd504da066c65c8d2b01c2064402086d913521b5438b8f79049e475a38fc1a1090204e2361c4150a6e0f3c21e404d809a071c0c2868f0caa19643618c8f1916020c0708543194a18bc654829708323e8423d8ba08d870134361815f0e3d1cb600f83c08e3f071c347819b0caa19642a1871f0a6e1cb46628047134e129c4ec472d838e1a3c2a1806703421cb4655862f1e0e335c01b829724a51cb6163846921b23e94659471f997e335486c8ce68d87061431f8645058e0b1418a8d311972338486c8cd106c7013c782404d84ea09bc0c28363009a325221fd0471a610d8e1b1826f0c5e1cb40c2804d038e1a3c6478c99194a021c0778419137a3e82026c04d296d0d8e3178185208e32a20c2c1370caa0b1421f86c304de1f0419182eb06c60be417d818501ce18bc38f90950e5b0a3c14b8d2e8e3f039c0318d2119ba1cb46938d29010e0684793871e8e5b196466e87d31f2633346778189196d06163e082c50caa0c8c1b182f9030a0bac361826f087e33fc67e828f212a03ac6834363830a0b1432a87c106460bac361826f087e01cc09b865906c61ff40b28cb703121cb46788cdf19fe476c29b8d2c8e5b1b0c0398655058a1f040c2843f04de0c8c1b187fd02ca196409b8cb703120bac0fa872d1a0a33644078cea8e5b1b0c0398655058a1f040c2843f04de0c8c1b187fd02ca196409b8cb703120bac3968ce319ea476c29b8d40901f307c7c9472d887e07d440792dd0e5a1dec510480f8346195416287c1030a0c8c175843f0d1e203c973870b0de604e44dec5430279203e0d1843f03ea0b1432a87c106460bac297813d183e04e23fec2eb02a60bfc6648ccf19a63334073829121290d8e0c2843f0d1e150c2344185858a19543e083230d8609bc045843f026e19141638157030a07640ef83630665141e288909a86c71a3c3228181065a141c17c836300e21ff4407824519ba120469241858f821954162815702ba0c8c17586c304de10fc4de8ccf198a04f40fa8cad030a05c46634cada56606740db813919a6307e3788fb325b926f6234843e8f831b0c3e0826f0c8a26f40c28332937b1f04361808b087e00f416382bf058a18944de9025036a104469949bd8cb204dc36187c1031e01cc0b4418f831e32da3e0cd0301ce10fc361826f1a5607d403187c1048a348c317806f1a7634fc20c8c1f0d8a513c6aa83d1137a34d260fc293010e1c943cd8257033a06942da84651a7a10a469c47c19a06039c21f86c3007a01dc367877b0c4a1f0469a83fb1a7234ec209843907a226f660b8d368f8318943178d3b1a7e0f5c7cd46c3887e00f41068137058e0b142ef82810f82) (q (ReplayFast.packedGroup 6 0x1fbc7d5803d1b6923ce03f8c8d1956059c17a830111e6427c67148f3991a059c6d78db300ea370c24088f31b9212642998ba3147523ce6e1807f05ea0be44798201236a3f742bb8c9d1b9523ce0df833480ff035411c80c300fd01d64798daf08d201d2479cd0311e601d2681c0d5047200740618f0500e923ce47985770b1616446e58dc3193b030c85a8dc105d632346d98dc708460dd407783c91f760ecc6df8763037a0714793916511263722479c0c301aa453a03ac19d01aa353c03a91ab047646d411f8db51f1236e41758cc71b96021c1498daf1b7a0be44798dc71b66340c07581b322ca1ae203acd4f00c6067406a85770b1616442c78dcb1b86108c03a8daf038206ec0da8dbf1b6236cc14c808501ce240436f8dc11f66327411c942f03e24b746dc4c9d819e03246558237198e0c1c0a48cc31b6901d62c58dcb0b22370c2118d4f1a8201d46e481c5037232726a0cd4f0186035411c81f91b6a09246dd8dbd1a820b4c2d183229a83353c6de82491b760d9c1b08c9d91e636ca03acdc3090e372c2bb819d05d604e437c87671a820ee403a800d00221ae414c8293193a36fa7eec0d520413e266da82491fba36ea6a0c487076d1fbe175942f1b720a4c04380d5047207e46da801d047e030c7828d4f0fde108c6a048f39a9e039c6df819d01aa018c47982eb258a50bc11f8db51b7216442c58dc31b96108c66986c9289e0f446e348f39a9e039c6df80d701aa32ac7c48db5049236ec6de8fdd1b960a647dd8dc30b2208ec8da88f31b7211ec15f80871b9210947d04fdd81ae030c06a862f0b1640a430e91b520dd3eee0ce829908463eec2438dc9037e36c48b28fd5810a1ae27ddc4091f42021c7cdc00d1b720ee42bb91b49f13353c07380d503f248fc8d58dc30aee162c6e58423120245846e04f83a85e021c6dc4f7384da0b3a788c2eb0471352e3cd8005251535062c88dc29a7f12046d74d3d885e0f1a69cc1c10299327664e8db89a6710a46e44d31853a46c411f8cc71b6934be07e90249a5b104c1bb83e09a5700240994d29a13e0f0268cc2ad1e7a10bc01680da8ea315dc6e382a31b72021c14e8dbb0556372c032828501b2035407884190c4e1b9c36f87510dfa17d42fb85b50d2a1a5c6e28dc90a5a12ec2688db122ca05ca250cdcb0c4e10640788577050a036423d84a11b5e01940d68d271b6e0a8c2ca8db9235a1e5c2fa85f70b6a1a5c6e28dc91a3245aa693c1ad00ca0bb46928fb11f7a1c5c00782329a4b002400590529a430aa44078db689430eec2504d1d9f4a353a68ccd1908f612446d7857709a236c409d8dbb050a34746e3413b850a0a7414f8db71b7e07dc176813a9a3b03c4737413b84663e2409d4d1999de372a68ac6e50e9e0bac86a4d0d8342068c6d783091b7d341e0fa828f048a08ba682cdc70826105420b84191b8a370c6e48dcb0706124498d4d039956104c20a84171b8a370c6e482bf285933fe1b08ffa99fb0a1c1294cf788f6121c6574cf5835e06946d78db302aa33066608d4e99e712446e44cf1882e3f92677c4191b8d33b60e286a50b8a2c4e589852c99d736f47ca8db499d33e946da4ce580a236d41218dbb08d236f407d81611b66019c0298dc1003e3cf46e582971b8e36bc0d080ef19ca0f5429b84191b8a3c7c23d843719cf1dd43b886f327913396209808901de42d47828dc1003e3cf46e58ce31b6e019c14b8dbd02b236bc29b83d503423bfa671c59122a20f02670c019017e3c1266fc06b01f6036a66ecdb3199e0bac031807301ba05b417f831b05f636dc6df829503461e6c84a8087000236d46dc8ca304da18941664cd99b9211f46e487610eba333c06e83b1001a001c6de807905fe0bec3648db7233e36fa66bcdc701fa36cc06e80c7018637046aa83d70d8a1b3c3a9877b244210dc25d852f0a6a14946e44cd583460a2c3cd4cd3810e0a447d84cd182ae36f2667cdc7028e10542098dc31e3e3712666c589277133261168f8300f9331e1228cc59b7a0bfc6db4cc38702457a65fc06f1956510403b8db5006e07e401f8035070237023bbc3cf0eee330c6dd477781de0de4209806b01f632fc6e48777034606840cf8dbf1b5e36c40468f1920ea372c3ba8fad116e0ecc23d8579229a0c246db477781de104c29b90750eee1c340e64cbf81de104c29a84370eea3eb465f4cc3998606842348dae998732a40348089082603bc3cd877101de104c83a4ca9850a0a1c144828d1b7236dca258dca937b0a2420a806901e210c42158dc91b8a02244de8db3034a3ec47d683cf197d26f6044841500d20f3c6548fad1f6206bc4de4cc1879e36ec0788249007a01ec36687350d8a1d7465e8dcb086210ac6e48dc5197f11f445b4cbd9b760924078828d1973189c15b44f789ee10f265ac0f922fa353c1e78249007a1eea659c20103f217941404cb186c236f2657c14d1b5d32b61b38dbc8a031a5c2804ca9916e12044de47bb81d601ea3b4c80f1b6e07e407887690ee21eec7d68797084601a41e8843d09ee15dc8da91ab1b720aa48d68dbf035a36bc11e87c185fe36f227bc3d108461f0c80383b70f82371427b861b1b91329e149825722ee17d21c4c29b05a60b2c131802708520e2264ed42f0be70be46de42d1864a1a5406382a504da4a5c16885b30c2218942f98dca9933) (ReplayFast.packedGroup 6 0xafc0c246e9892234f22e1c07f1b8d166e0898111084a108c20f8dc91b863714798942c8b2b044419b8113065d02ce3e080b289ff16542cd8652816700bc11c40b181620a1401780b3047102d691b8dc4816702c40598dcb05323502059c0b1050a00bc81040b181620a1408080310036008c014802f00c236dc14b829505120a3c6e58dbf1b7636e405980db19be353c9b583291b6202d413592971e0236d48ac861d1b920f8c22f83f51b8a3fd49fa923687c732ac23240b59b6e0a3c6dc82951b7e0ca401880290046006c9b580b3052e372c01780611956170c05a8dc9016e116c9998493023502de3528ced08be14b205acdb7051e36e414b8dcb0b8a37142d982951b7e0ca46d882891b7600a40598023233236cc6e380bb016e04040188535097e48dc382876f0f320f8c27f837908f64c6c6e140b39b6e0a5c6e5842b1b8a10bc6e18379086237240118dc7051e36e41448dbb052a36fc05d80b501660404018801b00524dac1948db1097e48dc37f87050ede0f8c91085b31b824a5c6da81f30d6a00f485b8d4e8d771a842e18652857f10ac2e091a2849f02dc0d8844d05f636fa102c24f19560afc6e48205040200cc00e83c11b9636e4149808700fe031c2138dc50ba216d427e85999e0a353a27ec5310832018c1ed8bcf1e4a42cc94e8be7178a10f427e86ba849f00cc1e14207834a33c20cec5b51b7100960f88033003a32ac2bb802505d60b747348237091a36dc78382970466353c7c886c51b8e01fc6aa8ff51b8236d42b983a7077e3c7c23580d9018e102c31891c4804b371c2bb802f003a0184655807f004a36bc0a6922d0cfe081c7908f691b7236d46db8f071a9e1ba468340258aee0674012807f03e200ac0308297049e021c0448db91b8a0a6c0fd84271b6a337c6a782450dd208ba127c29700ca106403f81f100c23ec437287170e561e5c11982ed1b7a36fc14f836106be1a542fb8625059a097c1298db8804b00ac01281af034206b46e48db31b7e10b48cc4139835a019403f85991f0e1b14364875d0dde04e4099847b001200446988dcb049e370c20a87c319a615dc3de4f8780fe437a2ccc1ad00ca01fc0008007000600f40998db50df21bcc8d887670aee1f0c6e185991b9634c620c82991f6134ae0338db9010e1b143cd8dbd0b0336fc0d68daf03461602663c3291b71296621780610542337c00c8f068e3b371c03f8db71b8607cc068871d0ef632346d994510d86189c85b8dba8d63334c6dc430987a2108c35881b1035e06946df8daf1b660a7c65883090aee2962184c29f07a2108c1848a5981fa01fc169862508fa14c452c83b6861315e46db830925711ac61e8807f084601a41498087017a1e6c3738f270d8a1d9c66386b10af236dc8d892b91b6a0bac01e807b1a6236bc2438bf311251ac60438293084601a403f86e70ece1e6c36283d10d61331e034807f0dce1d9c3cd86c507a215dc35848f387923eba12ac29d059e0b4c214831d1b8a401c3af8fb311e636e414985b504a923ce2148dc5200e1d9c36783d100fe09b4a178db5007a0d0403d8dbf198e0a646d781ad0d791fbe149916e863b15dc3f78db7053a4ae416982cf1a12178c2d4831d1b791fbe2bb841500fe01a403085791b9610c4150861d093e416c2d986951b7e10247cf80db1b7202340fb8f8f1b61102614a806d1b5e06b4176833f0e961d343798d2b017906f620483b080eb01d40ddc3830fdd01d69c88075033b16446db414980c20a14146814880eb10b41df84911b5e122423d93910aee32ac6e3807500fe162476d8dcb052e39bc6938db1064e36fa0a4ccdf1b7501d66e384191e7a372a030c0751b6e371c03084171b9207146df81c31b5e0bb40dc8db3037e459403f8537287101866e3807f029236cc0308dbf038206f40e28daf22ca41246e440619b8e01fc4798061029236cc03a8db700ce067414a80bd0e1a06ec6d781c31b9214d40e641bb80ea36dc0338dc700fe01840ce82951f621c5c1768233001e1ae2030cdc700fe01846e180751b6e035c0448085016637146d88383037606f46d78dbf1a4e327623d83be8293371c03f80751b6e06740da81b3036e05246d7407f81d603bc03f48f38aee01846e180d70782206c3f7c37b080d1f8603c800707651c7e1e4907280c3371c0308daf036a36cc0e18dc90a6a15041e7847d028a2eca0a4cdbf1b62459414a82ed1fa901866e3841500ea36dc24080611b6632340d981b71a9e36c46df80eb0fc101866e3819d1a0201d46db871f00c20522101c4691a9d05261768dbe819f03b4074807f9b6632346a74061833a07040de81c51b5e45940308dc880eb080c03a8d4f0f8201fa03ac0cf040606d46d980e700c6070c6e481c11b7e01d40ce80770d920524a178db919a61bde20b8dc682931f0410140cf8406035406780c9195600f401f8db51b8207e411d82390d020c1c0a48cc2840701d46d782031b9623cc64e87ef0ded35062f98dbe9a07164411d4c9d9b5e01d40ce80d51a9e1bdc0738c9d02723c9c365807d00ee0f4c01e8dc3247e36d2101cfdd11e649d410146f79b6606dc6df81b91b9206cc6d880d5040608e47ee82eb1b963e4c37b874f1f0d080e6d981b70366080c1008334993b353c23d807501aa11fc2408dc91b8606fc0dc824f1b6236cc6e580e7247e)))) (q (q (ReplayFast.packedGroup 6 0xd849b58dc700fe0d7c0328c991b720ca46d8811b010a116c11286e503e61e5c6da82d1077d0bee0098daf07c6353c15d85770162040401880cf048e161c21787191e4e0bea2c3c0b1019e0f1c15d857707c6353c1238c991b72004c6d7818505da36fc2c389a9010a32422c3cdcb0c4e371a27fc29f054a36ec6dc80cf048e326224ac59105750f8e0098031003601d478280c7077e3cac22d849a878f01d419ecdc7082e372217dcc9d02690aee01882bb07810afe312862720b6372a15dc0131b5e02c40808411085a109c6e48dc51b8e06bc044807f0dc200c423d83c2830b06142168dc9002636bc20881af1b8e01fc08080b1084e371404486b8830b371c0c2820380ea37220c2c07f00620f042bb83bf08b611ec0098daf0162040465581af082e3ef40428d251b6236dc08b84fe822b01ec002822c8223045c08c8eda816f0a740178f10816b3ef4059c2eb047902be381872b03ee4b72009c0b1020200c46558111022604546d88085016602bc0098dcb05420aac6dd8db7019e019c05a80b71b861ba46e481850b8102de05980131b960a846dd82ab1b6e02dc03381111b620ab46df82a71b7207dc06780af010a02c40808dbd02b2353c399815700fa36cc36286cb0d9a1c943a486fb0f361c3439a82bb067a073412b81730836483205bc247040502d60098dcb022a044c1f14013815e02cc0888db1010a045408980b11956004c6dd829d016a02dc15f8f231b850afe6db80670846170c36f40b7816a02cc0098dbb053a36dc03381111b6202bc04280b10b361b7c2348dbd0b0e353a05ac1111b6202cc0098dbb053636e414e8db703ee02bc06c80b1020200c47d986fd04ae05cc2d985b509760fd46e24013802636dc0178113022a32ac6de82ff047a163ca2140138166031400d8013048e1662009c0cf015e02cc06c81111b62021401880131b92109405a8d4f183e370c83580cf018a359c67440b5815e019c0888db1010a02c43728f7d016a370c6a580d0816b02cc06c803102820efa009ccef019e02bc03381111b6202140588fb10166036401880b51b861d8400940b589220efa057c0b301b203140888db1022a044c0588031004600a405781ab033e06a46e48db31b7e3c6464691990552372c6a78dbb1b6e091c05a8dc307a64b6205accab016d02ce0888db1022a044c0188cab016a164c6e180b30356372405bc4911e460f1a059c0290046018405a80db057e36cc8be80b71b9634bc6dd862708320bec06e80b31b6e04446d8808513510afe05b8dcb19de04446d8819f016a164c6e1803120d602cc6db8067022236c404280b10052008c03080b501b6037405e87010b26370c15f8dc505f604540898101006232ac64c8db902e612ec1fa85c70ca612542c683c68b2702dc6e582fb0052008c03080b501b603740598db7022236c405885790846164a15fc0b71b960bec014802300c202d406d80dd016636dc0888db10162107c15f8dc30af2164e2c98db3033e1aea2c9c0dd191a45f4281c3cf25b2353a15fc2bf016a045408980311956140c1e386790b06194a281c2bf0d2a02dc6e5841f0052008c03080b501b603740598db700ce04446d88085022602c423d8f311b9206ac25f80bd0f2a140a15fc0b71b96107c014802300c202d406d80dd016636dc03381111b62021408980b102020afc6e185931e621dbc6e44593816e372c20f83dd0052008c03080b501b603740598db7022236c408a80b102021a845898dc8857f02dc6e580b31b6e15e438240b7822204540898cab170202dc5ba8652816f0afc05a85930c4218940308111022616546df8b8119da371417d80290046036c06e8db101620404185833306be3d2c6dd82bb0e621bf491b8dc9092602da2c9ccab0222044c08a8b8119da37142bb85930e0a370a676c5c506652e0615f80b50b2a36fc08a8113195611949cf470585f600a40118061016a036c06e80b31b6e04446d880b108361aec0cf8db3191a45f41e792511a9d1aee3b0942a8d43019c042876e857f00a40118061016a036c06e85951b7e02cc6db8067022236c40428115022602c4080803119561a8435286531b9206ac15f85c19b8a107438242fb816a0454089803119560bec76d8dc285f700a40118061016a036c06e85951b7e02cc6db8067022236c404280b1020200c42e08dcb0af2307c2118dbb19be46646a78db31b8e067c6de80bd0dca1af417d83610e021e5c6e28b9102e61a5425d85f90b660fd22e0c029016636dc05a802300c2036c2ca8dbf022a044c65584650b8236e435d86210c4618bc2e28dbb1b8e37141238d4f191a1ddc6d946bb822604542328031005e1a8435d865304d618742af82c70bbe15b414145c18222044c5c042bf8b820afa3dec2fb1b7902d608881130b8602d4199476f83561c1605e8701246d1bfe2148dc4816b10442ca8dbf016202d46de83b385f6113205ac411018e16546df80b31b6e019c0888db1010a02c465580bd0dca3ec438087971f5a02d46e586ff084e370c6e3857907660dd46e08c1f1b761c142d985f50c4a32c41694705805e09ac2f28d42876710441e783b28dff04446d88085016210440598db700ce02f438080b51b963ec47d681011b8a48dc6e4842d1b8615e41bc8761076502d60808431085602d46e442bf87ea137c26a41859a7a) (ReplayFast.packedGroup 6 0x36bc0d08bb30a8201d46e1877706ea06f40a4cdc5085205222c3ca2519ca36da281c42b0542337a1e4c1a1090206f208ac41507924052056cdc31b6e02b46da85031b96292c38e8d4e815b0a24034807f0822031c0098061101e372c21584311b8a37240448379079e02b4372879b1f623df43628fad076233dc17581151a3902b60d28db3191a11f46a780ad116d140e15789bd198113fe1578dcb086237240f8806900fe10440fc82011b6a36e467a883887c70814681430d9b7a0c346dd81391b8d0c361488251010e343407382eb00de018c00982af061a09246da8d1503f210441f1850300f20f646e0805f09fd140e208806f002600dc01f8dc109ff4f3c6268dc50836370a1f1c6c50e924352186cdbb0be636fc186808d1ecd0c3668682eb019e004c16d90d50e961d3c3648fa7197e0c346d743b9a572371c17ccdbd02730bac17f82f91b5e04e46df42bf807a0374518807b1b66092407e8dba8577091c0678ff0839b370401f83db048e0afc026819d903637120c2cdaf035a1c6a09dc3d31f2a4ac46df82ff1b5e12040d68c008237175c088c54f0ae902de0d181cc816b0aac2c5922281670dec79e40b1834a4682057c2f51b79004e0888dc305f6371c00980b71b65004e09d85c30222370c64683cf1a9e004c056c7670d9e01f2009c1111b8602bc6db83cf0052008c0598dcb015a3724a008dbb027632346a791150aee004c6d780b100ca02d42e1811b209a06b46df905b0c5a22dc1d88dc506ea37041fb87fc827702cc6e580af1b6e02b46e48023005202dc6d98c8d2802353c1238dba816f02cc6e5811b0b8602d40098daf016204046b740b3815a372405b85c3016a04446e180131b5e02c4080802900c204ec6dd8dc7016636cc0d087cd1a9e337c2148dc501121b82059c0b3016e02b46e48023027636ec6e380b5002636bc0578db70b8602c40888dc30af2349c6df8029191a46441b280fd079e353c21493d705a6469c1228dc50c4a1d946da879704da06742fa40b39b8e04446e180af1b6e15e42e180b5002636bc05880b3034236cc6468502827704446e180af183e36da05bc0b5015e36dc0888dc3002636bc05885c3016e372c2bc8d271b7e0a7c6dd8d211b8d02de05a80af1b6e004c6d780b102020ab41538dbf1b7206b4176901e816b04446e180131a7d02be05a80131b5e02dc1548dbf035a02bc6d88119022e32ac3a8867f288502d60098daf0222370c24080b7053a36ec06780131b5e0aa46df81ad054636e404380b1020200bc05a40b7815e36c408c80310036008c014802f195608e411d85851cd502b601780ad1b6e02dc1548f11016e004c6d781af0222370c24380af1b6202c408085c31f7a021c66340b79b7e04446e18101002636bc05b88930df21d9c37980ad1b6e06bc24380650162170c7de8cd31f3502de0568db705d6004c6d781af022213bc0578db1023200bc11e8239233a1d42056c1111b8604ec6e58579002636bc24380af1b6202c405b8087015a36e40b9cd27065236fa05bc5c3016d04ee0098daf035e04446e18487016204042e186e1023702bc6d88031010e02246dc8dc5085617140bf83f4816f004c6d780b1035e04446e1848702021b82059d0ed28520ee2057c1111b86004c6d780b1010a0aec6dd80cf015e3724210937e815f04446e182fb016e372c0598dbf0d4a00a415d8dbb015e008c03080cf030a036c0098daf034e02140b7806501620404018801b0dbe1bf49b58173023612ec22d8aa681670aec6dd80b31b6e004c6d782ed02750aee05b8dcb016636dc0098daf034e02140888dc3016204042e18dc7082a36f49bf86b91b920bac1768cff1b7d061605b8dcb002636bc0d380850222370c03280b1082210ac21886e71b8a37246e3876706f2121c1e783b08277033c1f18184815f033c05b8dcb016636dc009816f20fe36bc0d381111b860404018806101b20ab41538dbf1b720bb4057818502e6108420d84bb1b9237141fa8613255e14b205bc0b31b6e04446e182bb016e04446e180b31b6e15e40098daf053636e4240813a816f170c0888dc3016636dc05b82bb983e36ea05bc0131b5e02cc6db82bb1b7a0bb46df81111b86108c0d380b1010a019437387670dca1e5c36f86fd016e15e4080803100c20d841af86950bee17e40b986250b6612ec94c8d4f05a6031c6e383f5092b401c6e242bb82220aec6e140b78222370c21180131b5e069c04280b102020bac2e186b8816700bc05b80b3019e41a46dd40b3816e0f8c01780b303090f8e0888dc305f710546e342d18d4a2a9a05bc5c30aee16142c580b70222370c6e582bb884606160098daf010a069c08080b10d7102de0888dc31b96108c0098daf034e021403280b1020200c4017806105d602dc6dd80cf047250bc36f86e50dce03646dc86fd0f2e1d9c0b984bb22d20fd46e283790b6a48dc1dc85f91b9211ec8554111802636bc0188cab030a06bc0d38dc91b6210b40884185802636bc0c284951b6e36f41768dbf07c6353c1e382bb0aee0bac03280b10062006c011802900c232ac27f82fb1b760d846e3835f00fe1a5433c936b05a209146da85830b12194c6e581191b62021437287970bf216cc94b42d1806200a4011801b002636bc0c282ed1b7e02c415d8577078e0f8c6a784ff05d601846de82fb1b76)) (q (ReplayFast.packedGroup 6 0xd9c1b08dc11b9237146e58db31b7e0f5c0448297034633c2026cdc700fe36ec0578071063a01846de80b51f3e0134208842d084e10bc6da8dc91b8a372c0f9808924920a5c7be8205044902d66de8dc700fe36ec0578071063a01d46a7806300c236e4043828f1f521c5c7be8139016a036c208842d0dca3724102c24f246a36ba05acdb9012220fc05a8dc4827336e4043807f00ea353c03182a1053e372c6df85811a6102d62c185890ba2372c2da8840809b371c6dd80af00e201d46a780611f3e052494384270c4a37046e2803f07ae0132057c0af1b860c7403a8d4f00c2371c03f83d1082a04e46e290071f5a1dd405a8db9011e3e7c80b8db7040a0e243128438840b01b46d780751a9e081435e82950a0508160d081ad040902d66e1831d00ea353c6e381391b8a401c3b28f7d082a01fc05a82551b6e0a3c917830d0d7a0bac3e98dae84ab02d412880af00c201bc14e914523e502d612881391b8a370c03a8d4f1b8e0f44057806104aa36dc86980b5202e174445e8dca84ab0c7403a8d4f200e1d7c7d981f71fd61fbc6e541399b86371c20a80751a9e0f4403f80af063a018c00980610122405c6db813904aa0e246dc82d31fd636f414f8dcb1b7e16046698fad0e2e0edc3ec847b05d60bb4657438980c249e47cf4255815e018404890171b6e370c20a807f063a01d46a7806304aa372c15080db00da36bc1868db9111a1a541a384091b7d0c3620a80751a9e01fc0318dbd06c236fc2c082ed0613334c38b922e84ab105403a8d4f07a201fc18e8063052e13f41228db51b7a0d9c1b08db31b7e068c0a48db91a56334c7d687e082930a6c7b941399b86371c3188cab0d2601d46a7841500fe0c741fb89011b81034614d9266815f370c18e80751a9e32ac06c841101a21a4409c81491fd60b4c6e58dc70c4a09546db90d31a120c342c784331b8a10a46e483091b720e240578652886701d46a783d100fe401c7d687750871095620880751a9e0a5c27e82451b6a09b46dc830903ee10ca0a4c13908220c7403a8d4f04aa36dc6568db301ce371c0a48dcb086210ac24a8dc91b8a3eb4044919f0a0732c46df414980ea353c14b84fd048a36d46de826d06c236e42c083090d7a052227ec0751a9e01fc510449580ea353c21584951b8d095609c82c50d2234242c58dcb04aa371a186d42f0f960a0212ac0751a9e09546e483091b720be4a174139863a036481482cf1b9601d46a78dc707a201fc31293d70822018c27e8db7061a36d46de836706c236cc6df8139034650bc6dc944f0d92334a27ec0751a9e0f4420882971b7a0d9c1b08db31b7e068c35e8dc5085237243f386970ef21e5c2fb430d8fd646c2068c0d91956034485c80d900ea353c3fe86311b0609c413b8db91b6a09146db8dbd1e060d846d98dbf061a32cc7e84433994e37242da86fe81a30c746e180751a9e32ac6e380d1205210ac6e290070ece1b3c234803d210636d2068c4111b8601d46a7831d1b8e01fc1e886b31aca32ac6e580d11b6e10cc6e284291b920c2491e8db8886710446e1831d00ea353c6e383d100fe35943598dcb01a236dc65583dd086621f412a446987a21eea1e4c3d7009a0ddc3dd85e90d8a1d4c1f04205840a36fa18ecdc7063a3fac6e583c91b6e15e46e185771036371420f807100ea353c030807f08d20a6c7cf82cb05a610b413686251b9236d4122803d07b614c484587ba88d301fc18e8feb1b960f246db85791b8615dc40d8dc501120a5c03a8d4f1b7216d419f8dc106f6149c1e1939101b237246c185cd09f90cfe2da841f007e0f5c1bb92431976158482c431d879236dc2bb831d0c5e0b046e58dc7052e15e46e1807f00c233bc03a8d4f00c611a440d842d1b8a37240448cb11b7e1a5c0d888e101790c761e48db70aee0c7481482cf1b96036414f829b0af236e46e185271b8216bc2d583c110363d5c83283731b8a371c20f80751a9e01fc1eb929d19750c761e48db7057a371c2bb80751a9e16bc2d58561067e370c2bc83d1063a372c2818db504da32c4979849f0c3210ac8324503848a07cc01e87bb042a1c4c366433f8aee16ac2d783c91b6e371c030881b08d210b419f842f1b950cfe6e48dc50826022403f80751a9e018c2f3829722824b4c6588dbf0d2e06c4372874f067e08ac52f8a5a88d301c406d802d07810f262bb80750772353a102c3651b65080e6798dae83773c148a8872c829334cc6e240758292372c03a8dc303763cf203ac0751b7632a42348daf1b8e32346d9807f02e710540d083cf090205cc0068c00829301d46dd8ca91b8e01fc6468db308d236bc0d080650832189c0a48dc30d8612046734173879e0f220a4cdc70832179c03a8dbb195201fc2348daf1b7a05246db8203010e02240428db91b8a36c478f881b08f615dc0b942038406371c03f841908d236bc03280751b7632a46468db30342189c99a41499b8e32ac2c88ce322a24ad41028387078a4e9c11e407599c2052403a8dca8293371c6468db300c229642818dc30eee371203ad0b71b8203ec6468db319c2371c782858d003e14dc1ea81491b8601d467185410b0d05266e383d508f6106403f8c8d1b6611a46d781a107521ddc1ba81bd029212622c6d0b71b8211a46d7858d090211fc1018dc28b1b371c1ea8c8d1b6614dc20c807f08d2) (q (ReplayFast.packedGroup 6 0x1d74026807b1b8e009423d80c500ea353c65583b90aee48e42468dc31a0a45ea01bc025009a01d46a7807b006e36dc1dc867f0d8a371c06e80c1017e004c65583db057e35546da8dc10f9607e41838cc2806f1e0c362804d00f603f46d98dc7004a11ec06e80751a9e01c41228db51b7a0f6c29b8a311aaa12dc01b8dc108c64a1c2b98db91fc20a3c6e184150dba0ecc2c04071809a371c030c0dd00ea413c6a74025802601840a68cc500e236ec0128dc3002601840a6804d01ba031c03a8d4f044e091c03f85791b96371c07f83d103d2055c03e86c519b214ac352867d258501fe0388dbb051201d46a78247004a370c0098061029a333c02680dd0ec24942038c01300c2053403887bd1b7d01c602680fd1b66371c0128dc3002601840a68ccf05d6037403a8d4f00c6068c0388db7052a42546da807f0aee15e46e5862f0126370466b8d551b8a1b2495586b0812715cc2d5407f809a037403a8d4f052a42546da80fd1b66068c03189011b824a1c1848db880e3004c03087c1029900966e3801300c2053402680c700ea32ac0128dcb00e236ec07e816d06060bdc6664025804a01ee0388dba804b01d46a783db002601840a6804d01ba031c06080bf195603f46d9816d0a6e0c0c17b8cdd2772427c3628025006a00dc03c407180ea01341578cd101fd013602680cf00fe370c05680d100e210b40578dc880e301fc6e180751a9e013403d8db7048e034409d8daf035a36fc0d38db1011a01c40d78dc91e32372c6e386270512033c0498184827704ec6e380ad00fe370c038804d00f636dc14480751a9e091c0098061029a0bac0c286c51f223de411682311b7200142bb808f285a40fc06d8dc51b820a9c1e48dca830b04ec6e3807f1b8601d46a7804d00f636dc12380b521ca370209dcdc700fe370c03880751a9e013403d8db7048e033c030813b1b7e45b46dc81850aee3ea47c886c5209d061609d8dbf01a2371c03f8dc300ea353c026807b1b6e06146d781af1b92149c0e641859b8e02b403f8dc300f636dc02680cf00ea353c2488dc907b614c415d8775086d04ee068807f1b8606b40d8820281a3371c056807f1b86013403d8db7051201d46a78247019e03446e0803f07ae3efc45880890aee0672068c07f1b860dec0688db9011e371c03f8dc300e20134030813b078245b406d83bf1b7e0a9c250413b80ea353c031804d019e01ec6db828900fe370c2138dc5048e10b46e491a10e5e371c2178cb91b9503466e380ad00fe370c026807b1b6e0a2403a8d4f048e033c031808703ee32648d68fb10aee1cac36480b51b820dec40d92411b8a45bc6e540b5807e0f5c3dd40ad9b8e1bdc6e4804d00f636dc14480cf00ea353c12380ad030a36fc03f8dc300e210642098dcb1b8a024478c40ad80fe370c0098061199e0534248833c80ff371c1d4804d00f636dc14480751a9e091c0678061149602b41e884151b9649442bb807f1b72023c15380db00da36bc06887f9016903460d6813b1b7d01fe03d8db700ea353c02682470512105406783d124a215dc5258dcb075202b40fb807f1b7e0ab4068813b1b5e42440468db103563724352939f057616cc39482568277004c0308cab034e06bc0d08db11b9236cc82d862d0d26061c09cc4cb0301034603d8db7010e105403a8d4f07a201341448247019e02d60318f9680ff01ec6db81f7010e105403a8d4f07a201341448247019e018c7cb841500ea353c1e8804d00f636dc1448247019e33240d68daf009a01ec6db8289019e0bac3e9407b809a033c03a8d4f00c601fc14282ab05460aa46e58db91b7e021c6e384190c4e02d46e183d100f636d40fc876901a215dc2fb85f50d2e16d46e48dc522c2186c4798dc081a301d46a7804d019e01fc14282ab1b960a8c6dc8dc7016a370c1e8807b1b6a1064043813b1b7902d66e3807f054636e41558dcb01b2013406780751a9e31342c88dc110360cfc6e2407b807a09240fa900b00f501fe03f8dc6815f03446de407f809a01d46a78061195601fc6e18415015e15dc2c5858f0b0a372c1468627016a04e41248db51b7a1da47ca92c505fe17dc2fa8dbf05ea36bc2d986970ca606b46e486bd1b8a10a42668ad88273033c03a8d4f08d2001c3e187650e6a0ada05ac627082a01d46a783d1019e1b14367875d0ef613da057c07f1b86013415780751a9e01848d58db5007a092423486cd0e6a32f411d84ff244501fe2c883e30b2201842179222809b01d46a78dbb015e01346db8591077101366e38dbb015e01c403080b5009a10642098dcb1b8a0a8404880da809b02d46de8dbb015e01c4030804d1b960a847f580db06c24dd2026cdbb063a01346dc828f1b8e01fc03a8d4f00c604e40438fb10e2e48bc17586e70f3202d40578071002601841028dc50122036c14f8dbf05da36bc0a6847b092214046e44205809a36e41478dc700fe01d46a780630272021c372872b22e104e605a804d1b7207dc6de8dbb015e01c418e80610172160414f836101b63fac16980911b9618946e285b5194d02d60268db903ee0a3c03a8d4f1b7a371c03f8dbb015e018c208842d084e10bc6e48dc51b9602d4068c24f035e36ba05ac0870dca1cac3f7404d80ea353c0268dbd048a36d46e3807f1b7602bc038806300c23e7c0a480d1250e10b4213842f0c4a) (ReplayFast.packedGroup 6 0x82a2c0d43b20da11ca2bfc9eb065d140e2a688ea8a03139496644ffa62e134a27ec22b1d2d13dea34849c87cb02841f244cd899a32042f88c84899b17ac2f68c7c8943320c64485e9190d0ad612180e30569125633f849c88471f1431442b989d211c2088c9fb092a298c16c811d10922134250873b0e6e3f3c3d58741022218942d285a315222a4c1088547045619b4126824b278215fc17982ef051603a421181ad057110e6154832c8223128439d87a30caa044421c821123ae2a54219894c879309a41054111952e128439d87ab092a298c54985ab27862a542ea81110caa1a4c237894d21e60f22250c49514c60b6408e82e90422253454885a509422a5c3a284390f562a4c9e18a950baa43cc85183c987922a3a250c49514c6047416c8a7705d208444a68439152608ac3368ae705dd12567b08a76889b15bc2d544098ce221621f1c20d15d90f261e4840907c6128c54691cb14ed10e62d08a908867175c77c4409881212c41f1442786360c061a0830086070c0c9ab44098a5e2aa21fbc51726ad0f8e54583c9895e14bc25a8aa909522a748e58a78878f01141ca943701290ee62a2863523ce172a1dbc0770c9a508a1d9c4eb03350ebe10e82210bbe3fb21c4d03920c10c7618e85430d4a0c740e2819702f63f1219fc4150f990cf60d081ca863b138427392a8861b315ca3981e28613162ca1043078cf2144430a86a686070db41b594010d510c0616d88d485ff427c1df42fb881e137c1fa840685f317ac9e542f7863646f215fc6790d550aee20e9178819302fc06481ee856f043c77742ab82160602151c10b03660602147c5fd2179095e2e783fb050109562eb8ed0849f18fc787423987de421a119c55d00ed08c62ec8263050108bea35869284531e7c39c92190ac9089e2fe86a8844b050c16d9328840b17ec40342038c0241c20fbc5e5050507d62718542839b23a4a4241af812210a48c741ab984613d4622419d837e4eea0c2d16907e904ee3248651062504ce162836a80f7151c3e4406f80de01ea08ac44f28e903462f48628819f178c2ba40c188922ba2057d11f1e6a4f7c61840ad838a14aa049c5d904c6173a03bc3ef211101d62eb85e5009501c62f291ea80c3193c3238310809b0ab48cb403782164002012c0ef2125003e20385e51e5e137c207400b8c32188421585ce8013175c8684005804a01d40b28005009a03f46548dba800b001417d83c71b85001600480051b6e002c2f980251b5e013406e80c500ea353c11f8f711b6a09246dd80fd0b22371c6d98dc31a7e1f32005c00b00c21b1439280251b5e069c6d88009000a36dc00780711b760ca46dc8ceb03ea33f2005c009000a36dc00780251b5e013406e80751a9e018c7cc8003007a1ae46da82eb006d0016005804d01ba024c6dd94470016013406e80751a9e01dc03080010009018602680251b5e06846d9806122f900160498dbb001600946d7804d01ba031c03a8d4f00c61e6c7d88f99121a1b1438b800508f601f411783af0aee0f146e14093801600240078071804a36bc02680fd1b6606846e380dd018e01d46a780630f363e643628003007e01f43708dc107a211ec038400b801200946d7804d01ba031c03a8d4f00c6091c6dd80fd1b8e36cc0d0800f0f363ec43628fad1aaa002c6e0800700061ae4370822b08f61f0c038d0e51b85003e0438085192d002e02680dd00ea437c6a74009804a36bc02680dd018e01d46a780631b7e06b40058dbb1b8e00246db82ed212a003c6da4009801636ec0048dbf00ea353c3e58db5007a01340128daf1b8e06b406e8063285e36e466986c91f0d002e00480751a9e002c124824700e236d40fc8db68017013406e80751a9e00946d78dbf035a002c9358db68017002403a8d4f001600f46da803783f20134009c0c50471002e0128daf1b7e06b403a8d4f00c6013406e8f99001236fc0128daf009a03140438001001636e40098db503f601c401b86c51f2201fc9628db680ff0bb41164071809a031403a8d4f048e08e46db4037809a037403a80771a9d004e00480251b5e36fc03a8d4f0492004c6db82ed105d004e7c180099b7e00dc6db807f012637046e38013010e36e410080891b8a013406092611b6a002417580251b5e06b406e80751a9e01c46dd81331f0a5102049c07f0012000417580251b5e06b402680dd00ea353c6e383d7236601e203fc0251b5e06b402680dd018a01d46a780630f363ec43628fad1b8e01c403f8dbb1b8202d41248db5247e46ac6e18577022901fe0128daf035a01d46a78063009a03743cd86c5018e030405f8013195601c46dd80ff1b7a0bd4180807b1b6a32d46268dc280f707e4661407180ea0be46a7403785d600946d78dbf035a013406e80c700ea353c031926b212a091c6da8dbb1b8e003e01b879b1f621ae436287170006003c6aa8079046637041e885770a4e370a01bc04d1b8e00946d780dd00ea353c04380091b7204cc9438f271b821b2c6aa4025804a051c03d802500ea353c01b8db7077219fc0384037809a01ec07e8db3004a01fc6e184911b9206946e384170a6e01d46a783db254200dc06e8063144a2bf445982290f3501fe01b875d009a01ec07e8dc7004a11ec06e80751a9e0f4420a91a7116e0edc6e58dc50aee51846dc828f0dba11340b64071806e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32749d586470e3652b264ec34726b64d5a64cc6a90c961ef2426d0c103020b8c7a1422f8a1208ba0eac4e703a91a7e426869f158225e2426c69f1711005e00b884c8f9b005c3e64425802e1092424c017109120fe00b883e8ea3005c3a8461b802e186a3cbc0170f2d1c9600b872485fb005c17e4c97802e4efa181c0170605166e00b859a8713005c1c441af802e06ba15bc017056d155e00b85569897005c6254c91802e3d32101c01704050c3600b830c991b005c68c4c89802e330a643c01724c1013600b804c955b005c5564a0b802e282a642c0171cd5280600b8a0098f3005c8834b2f802e2cba632c0172665315e00b9454989b005c9c14c45802e50320f1c01703c530c600b93ee83a3005c0e84acf802e2b3a612c017279d308e00b907a983f005c63c4c01802e4cba366c0170d991e8600b87a09703005c9b54b75802e4dda589c01724652bb600b919095d3005c8b64ae7802e369a56cc0171e012b0e00b90ea9527005c78c4a4b802e3d2a06dc01701b500d600b80349113005c772419d8bfa43f4131864f0c8e421c199819d0d4d1a7e54989791112005c34f92931496191431f86411f96213c3dc8507044e00b406d83291e891a7e00b850911961a7a549c979152616c4560c6550b8d2a4e2d88a9312f12a760bd92f495271954273843283ab005c0ea44339e1e10cc7e54a8b802e19f434f4a5f842238e21f2c01723b217742898f010c6617f41f281e294b717748dc4a598bfa177402386329497177451980a900e2011c77d91b921c5289627693d89443175ca3f4a158bca02a414049d7802e141c4eb4a11859603dc0cb49e78cf249fa4dec017284605fc89c83ef0ba60ca41c485cd1e32026c6a949a984c6279c0494477874a48ac23b482390463cd248ec91d0652508a48ec5d707de01dc2e6855520b5237689c864d11b923860bd833091bb137c1f780770652135a454c653114b005c81c484b8c16201a418c19d0b911f561ab86130d511dfe26f9008845f4d5c31f86491dc205fc0be84db09a62374117445f802e497488f825f08bd0dd600b808b196e00d477280d387320ae200bc77f002e0c843bf801711c2472c41884ef01a60d1c979406d8a962b02024c3750729005e3ea877f00da01240f5884b290e005c27386930bca3d02425c049114901b697c804980921dfc4258a111cc501ae893821c804735f492f8d74802f01b40358023002e22a2486c22b0c7523ce45d804a91df17642e548e18efe01b403581eb02d523562658c50918f137448e48bd882a0ec2459c0a903ed22a60978164914b229425984ad118d229645484a7114922c6339868a912707848f6488d84d20cca43ec5d9227a446a430c4511dcd2166275847890a70d74a39430d861a315c85e483d86aa089a36cc5b51d491096046930a81c7038c6f180f11bbd038e07180e51d4d07e620c8425083e3b5a0dec0511e0a06f4062858b235506f60288f05018a46ac0fc91d500a23c1406291ab00d607e400985850d021d8436c80c7018602fc16d883d0ca621247728ba10a822a9c1aa8838801b300400681bc8a6b06840d68e5c816314d4058484d9dca11da424d3a7269921062f48a5a839f4f140e7483f8e4a11d241ec65308bf117c22e803490731aa4296443d8832189c21e482f80a2088227bc5a309ed20569528ccb0ae9203e33b868a8ffb0d549648fdb0d511fe632f8d7e8fdf024c21590fc8fd7015c11047e783d203fa3f0c5d90aba09842e547d984c640ba0ddcce30b2200cc0dd80c504751f4e045827b10a501fe0d682ed251e01fa3e6c08f25a11f2623f81068163104c07780b120191f161e891148f87285463247c189e613c45df47bd868e0cb23a2c7451e291eee25984b1151d004e0098f048f570dbc4a547999e3e167217ed32f05f91e5e35494010d551e56794810689431334250477984c620a23bbc40b1fee1012004c3ef00111dbea3a864d11d51da6130855d041513de33a844f265a13dc7b5946907324fda3b2c67b06f61cb41e0476181f23e923a8d32f006a157490e474b811609ea3a4c031003e04ba3a2d39124e11cce399870a8e6b017c2b98fe08e671bcc083473185a609ea397cee9233513de33a84f71ed50a4614a82911d091cb628f917e8e57044c69c4725824604ac01a41cb833e072a2e3c4330b8d01fe14a807e82e703bc0b9471f8cce4cda38ec65910791c6e2e9931e8d670354359424f89ca093a38cc4150e3d037e06f943c8e2f0b14a12471388562232382c47d11dd00b62e98814804300b401047038bbe4bfa380c4dd22050a8e0c182a28dff19eca4c46fb8ba6516a37bc0831ba11ba61ab94048dcf01aca0846df85c24e02366c09115851b0e339931c8d7708049c346b9a71a2182359c34d275d008600c80208d63137c9b646a197622f2427a8bc08c6b3c7c205462d843a08840fd91e0833b13440ce461b80b63d7a0e5c0e10395041e0d381068c03038c7ba4139837e042c0c581388bf3134478e45f7854e171488445f58bea0f4c1e783cb1b3d17d62fa83d907aa368a2facecb07b636722f9c4e30a751746154823e8b9f177c85145c79466012a2e1c6510c924d5c2678f328b830d1c7ab459b8bca0cac612936a8b33079c88845958bbe0b141d792fe8b27137c825458f85b60cb48da811e8b1b4fc42d64587846e) (ReplayFast.packedGroup 6 0xdba6c0c05d074d35f652384af14691b660708f8c8b6b1b6412385b48db33a8436c8ea89acf0f641e98eb49aab0d944604d3f91820db23e5c7cb1ee20daa682c26d27312ece1df85f48d432ecc35087c117a92e1e90391d6950b4a745424b7d885a4392211c5eb08452bde936928495eb3afc1ed8d9495df193c1c64a8ba29646349694a85a6722faa51bd29b17cd1fb62868a8a802f005c51b453f87ca14fa00bcb37073e13a42f093e5081e015c00b87ed0156031c1fa8f3a8d7345742ab8c848d6f1adc35c8af494c310bc24c46b9950a1ae435b89631aaa29821d2cf5b07492a1635b86b915e6258c5308a850cba2bbc6828af695d7359ca0b46b98d6e2bc425a8aea8d6f1ae435b8a828efb411c14146b98d721adc4c346b98d6e198c5c38f5b16ca34fc0ef913f023a1a1c3ee877d0d722df422292109a7f1adc69f8b878d6e2dcc2558b8703be44fc09484a716c935be51b839f0fda359e10c80169a7f3d6c76a8b649a0b139485047b98bba1ee4677c08f01160a023dcc5dd0cf61bfc68287b915b2352406d4a858d0e1f743d8879f0d991ade69f894b1a7e359c35b8d6f09da077c8e186630d0e2a146778a889adf33cc69fc6b71a7e04546be8da51add35fe27687e49afb13b43f28d3e9aeb113c15c4d3f9ace5112366c5491b4234fc8eb46b988ae3cd436686b89adf2604258897a9acf35bc35b8d6712f612cc4bc4d6f8d6e359c2ee90a7130212d44bc4d679eb63dec5a7454b8a9617c49e04cef8fb63ba4677939c8b6f1a142d64293a1fe16dc8788293273516d66c88d970b6a36026aac5e323f1333e82390b705052fc65f88cce99a304a46aa4b7b82524f846b38724956b2cdc3f68cd128e91ade7e98edf16f635ba2b1c5490ac62ad435b4d6f9296179485348c7873e231a6b3c2e104be35961998bef055535560ef913e96f73b7c6d28b7a90b3178493743a589ce077c094819510b245341d2936927d12dee33186870fba1e343cf8edf1fa6139c0ef86a302521fec220819510b205bc1c7921516f633bc26146b18bc20e6c3584d4f882e433a6a5cf1d004d350695c94210c650496096812518f1034621a80d0972b45245ca4cad8a4232b269fc20d071e31d269ec3c3070a11c2679c04b12951d162a687449963177467945098bba32c222fd1f508bd10ce276843287cb14241f247d3811e1f4a699c0e525bd10f6078843c8ecb1d945664c7781de31da19fc0e7067d34c62878ba28e5b19ec3964bd98d3e2f62395c3050e550ad614482b48dd3035437446df80561b7a66ac0ed19a900960d280249a4f0a546934a01a6ea2802697c0e928e131de20a907495531eec5544a0ba6ea282a626d375189901b6335806c98eb285463b92808f774d243dd84b515412fd663a84b10956268a300c0830c012ebe5fa8bbf094e2eba5fac4ad09662fd2573c35906ae2b9a15fc35927be0afa695c3471975249649290ff122523060b588c11a713496912865298b7056c2a14c419882112462d4d2189be17942078405014e02841f38c23141534761a382be9a3307ac0b648c182da04240b547c391821f0a68ac521202134260be8d0909ae343632893de9a1305f426c4d07804e135a225d24d089534161ac9472835706ac2798e42838307140e0849899ff016c01a4ca7858a329a67ec04b129933de2f290a899eb1aa4426c1bf109933ce274840a99e31c948854cef89de4b825f8c4ad09662fc21a4d1b5069107b662281ec99db015c02d819a8297116c0a5435b86b6182491d4ceb85b64522674c04b12b10d261a4823a99cf012c0f74ce58cae153c9874349853a09f20a1c31b0692050c1874c7598ea269a0a5c6830295338e1d28c789957154c39247458aa21d12621c0c701ae07ba1aec67d06ba32aa3e1c7c3188533860f581f48a53030c0638528839b0b6c1a0804b0399337606193b699b30b6c1a081cd985a45144f581cc99af196422886528897112c5ff435186a2335a1a9c353065d335e1a980da99a713a4668847308e20e643924cd189d2114c4448725074211e23f5c27d0fd609fa667cbb5094e2e92666c0471f153326a338472998f1a442a14cc5a42610c495d4c1185b60d046088c2c809b07a4026457f89b6448218cc57f0631330e2188aac8c2f185c30a80da86070d2c1814cc188b2312a306c8070c1a183c611912301b532fe34f8b5897671a8427984fb176532f605484ed032d32e6306860f01b51e663cc90d0844f0d1c1139357193a3c4c0df91111e9d32d62fe83e525a520c62fe85d3051e089c816864b0c8e20c41974cb1859218ca479c5cf0cb213ac47943e58a220f924ccc67b0a2e1aaa34fccb1081232d4658869f1332267a181c67d06360c0a4ccc809068e253465c89990cf2212c181899b0636152449a89650cc6409a65dd4570d511ebe3ce87af279532e62a3865f204e24d265ac69f132d32ce348828299631a7c4bc4caf818a3c2a470c1751889074e0f081d31e261f34470469f8d3e13ac32c84328ffb19f43fe4cad8a3e036a3cbc3650f2d32ae28986aa99531aac9b986a883ab42940ea478f89d61e3a64bc27d050203dc169469f8d3e0d1c65493750642325a654c69f0b620d1c30185ac994f0d1c9ba934f194e0c3637f830c994f0d1c9ba836f269e329c0e988cb03c61aa2653c34726ea0dbc9a781d303c6)) (q (ReplayFast.packedGroup 6 0x1ad61a3884f0cde4d5c66186a88b73146c30a921e872302ec0ee839087c70a4c30d439181760e441f18f5e8b6723843ec43e3815213b40cb82c522220ca49014391872202ec025856107c6511229ed19522d209a401a4127824e0292223c3ef1e690f8e05d81dd0bae3cfc5a483e3068a111c063809f059203fc3d0815f1f81111e1a28b490bae308c101853c87c713b445d86450d5e0cbc16481750bae3cfc5a482030a7a32421c8cf5101750a4e019915284a740c4611422f8c224c9a0f6c1ed1861083e1068c70817702ec35b820f1296212c11783e3130908be2eb82630462029c050855b01162e046268bef15ce18441f485cc841f02ec35b820f045e263433186870fc61b044a5898904c6156c1298eeb0c560cdc15791130b360cc2129c94b0bce17b44038984845f02ec4b1420f81761adc3428561041e08142d6421384c6371a107c0bb129507b61348c4c817707b467b80ba83db02ec32c87b50b661c9c4b08f4f109a07b4330866314cd07b63da80bb0e4e258432c85b31e9e21342a486871b423bdc3ee838f05ca1f4448f89510892254a05dc7b503da02ec2a489670cc6409c49b40bb8a92483c33182d90d0e3bdc6d087dd0fb6084c10783910f621f443a090ff088a111ca1386b505261ca43b683df0176107c12985b883db231c1a3822f26ea07b44a788c78f6a1c9c4bb85490cc615843028ef683db093c9ab86e90a2614440f647b59ece17948548f67135a2ea42f2872709ca093c34987b50c8a198c34387dd13de1e349ab822f157e3ccc27789c9118e4f424d6c9d50e4e26b44d989db095e26824eac3471e3926b62f284e523ca1a4c32286411e99253e27290a120051ed658e8b448e4f3db44a787270fc63d7c2f282c50f6a179c4b9494f9ebe3d2c4a789d516c612c44d6494f8e4e25cc2f38d6b09de306a393c94f1eda1f8c36087dd0f621e7c7b3854923ae25742f593a528ca18a4078933f0e4d3d9e7a5895a9017431c4059208929f2d8c4a748dd87de024c4d4864d11b93d2e7a58f5f8ac251127a5c5d7215215847a5894e9e9b098c88987ef22ae308a7a5c5b70bf625ca7a2c263100e183c6e34f4380620602397d13b0e5e1e727a0c5e7100d3cc617083c89e4b17f479249d78cfa0d742fe908513ad32162aa8c84934b174c989942f1349371665693949b7b36f48f749e7868e279a3e2c6551b890f262ae83c88a7f139429f414b8062052a2c3c2470f8915662ac858698ab19649b8455b8ab63152069c45301a5275e2ef89d683ab139c0ea41d38862074a1bac05506e926f626d8542840f03bc103491d8096257246ec9bd123a23723e2c4150f89166e046859a9e53311413e41ed83da036a78ec26328c6314278cc7170e060d1c12d911128062b0c30389729e2b17643d482312646022c05188e118461fbc32788a502f2446a138d0a3068209c48a24f118cb23c42470c26313520cc4993842b11c13b5e1a08ed69e23176488c42a9847e0aa41b54f0b805e0602781c3f1004d31be5258c2306d5135e046809109ad2a9e55392a0973b3d6c4a54b998a1a3c942c48c6e972b2e645ca8b9c9e0335ec3e6483d8cfa20f211ac23506913bbe3428ee5a7e216ba405c5e710153b8633e82db06aa48ec96a8cba9957195c3298cab08e520fe227883e99d70d542c74b438fba1f6c3d88ee9130e26346758984906b20d45a18d72824b1934092945c9dab451461691b51da93b5e18d81329d4b3a9425584b5177d3a967528bd4900713ac401406186360182765d2ed102936f60f581471d9636f40b54ed593d60c3a2c3c2dd0b0d34be1458d2e9da3145c9094ecb83d6051c0b34ea5895a30ca750c5d5214539ae33c85ae9cd317548fc4e63970251ea6afc1eb1abd253e4a684b3129d20a62fe88289cbb0d1c418484d868e19ec9ca90bd0a2e21321fbc67b07ed36260eb81e71b11390e1f7809284af098c12b4c97a08e42dc13d4a758cfe31920dac1d903d2080a0b6c16d02d206d40a6425587de09543108776846b46d411a8c96936b26d453a4e39a36a4e8a6efd3db1fc537469b18361065928862aa8a208e63137c84040cb811e022c05f80cb0e6136264fe861097672ecc34f4d7b81864dba138c2711f912d0e41a8d7b048636224d2c5fd0cf21e662aa87988f5f1ebc8eb461387362162308c6130c22036a4d1c34d1685231e46389a3089226926c8cd910b6126d68ee92fd2785231e22284431369005e46380169b9727644d884a3138135961318d649b93501c30e4c3d987a304c2518c6a826f147409b4469807a11a241bc381106d0fce6e48b48871300d41f983889b9319349fc4dc7865a2fbc1af424181b2090226cd345264911760bd84e108ba0fcc26c4b6781b22d9a6e2c459268d2bbe3288aee8c43031406386209b83524ca489302835706ac6e04dc387864e44a0d4c4f9fb2313a62ac3ed211113569da84d4835706ac62a84f1187d37060d58c6c9b7f176c2ba4dbd809e3c1a6ddc3ed20c916d62da91fc9b7315cc2d64db79c5a3ac41768e929a4f03bc6934cc18aaa4cc466080349b6b206c92091409b6700c41d34db183723f126d7c4710d2215d26d3cf1f231a4502542d42f061220a21e8c3d11aed28de5428a369b47007c1e14d9da62620a42d643d19d1e0f44749400b8016172a6c8cf1f0b1245026c1cfd122ce) (q (ReplayFast.packedGroup 6 0x166634286128a9736941aa92f5259205e49c4854b04d2097c02544bd897a2fa4a228657248e26722a5c5e118f24e2c618453d8a9e4b8c32b88dd04c643f40498dbb189a2e04375911b1e9a2fbc7a28ee7190913f634586730b5512f632a8433133911ae2358f6116a911ae58184fd055e2d5416c84bd08d62fac8e5836b23de16840ec833717a22f7427a853d0ac913f654b84bd16062d542d08bdd08d613f43e58a2b0a9608ac2cc8e870c32127c2a787ee8b332c0c25e85a10b323a5a27ecb03097a11ac2d08bdd0a96095c30c8ea9257213f451542578bc6153c12b811a8b3308ac5ee45658cd20bbc3a18f5c8a97179c3bc8a368a7b08ac51544bd86422d52235c40916a9117e1ab8cba887316640994357a4b63c720ecca8d03b20d5c5da43c98d6e4ba43fc41e98faa084a0ecc1d90ac21a7c5df8bb70a8e07a45dc8a23042215943ce87a70a962bec16d866483d32d340f48bbb0ac222b454681ff8ba6098c16287170fd607fc1708f4c83d3158482c81d983b21954219899083b30f240f481d9177507a61e4869f177e2ed40f485e70bf62ee42d18bbd0cba30dc7758687066e1f743d893cb04a2450a1e4ca8d06af178c32b8ef9132107a60f48807151907a65118bb903d20f245da869f0a9208445df92fb06ad0f262cf81e886af168c5de41e9969a2eec5dc81e9055e0acc1588a8d06ae2bec16c83c9176a1a7c2a48211267e2efc3ce87a30bd619a44c88ee90f9e1a645c38441097a13bc88f8bb0879316845de83c9257e2efa1e4c6950bd63bac6b58337079222cc4c843c989de08644c88fc908be1a821abcb4d1156229c17592bb177e17ac1ab8bb50b422ef47b68eeb1ad61f8c0d886c11a9e18a21abc21126861eba0f4cb4d17722eec95f8bbf0bd64e943158bbd0f8e1e7c99f85a1176907665de86252889032643a81d90b4203242298455089e1144328864d03d20d5c1e48c230366060421c80d91b8e097c669443983a21b0c87c843887930f241ab80c90b4207640f48453089e1944326804b188632bc36188e91b8d0f261ab80c908aa1934a2983a10a790d5e06485a103b207a42d184510ca2192432c84e919a60d5c91893fd0c3e102c03a81ee86af183c60887d9043a162c1e441e98b46114c22784510ca2193432c81b71e1a2e6c0b0835715c630440f4861503a22ecc2358f0f12950c1e74083db079e35ca0f4c1b7173616fc969942f1ee235ec13d8a2119cd076606481d903d21b8c183861701b60d5c9d446e3889e114406484e308f217cc32481df08aa21d42d186510c9a196481a86e3195601bca17827b129503262d0880123be0322400c5a30f1e0064015822101962002741c0f9216916662cc83229b97086410b803497eb2fd46e5433597020cd215ac6531e42045c643422d83e6090c15a82890459390e08483810c350afe15f93fc9bff07cc15a82432945159e2b38a80989f127424c84570a5130de1c886b68f87313c3e18c369bf7122476d4df989da01aa6b7c3470b663c7212ac4df0bae390c12a4195842e178427481950e4a35ba6e4c645066536ce12282431b1e42dc75142138cae23742a7877904c64b8c2ad8c4d17020ab488d8bef04263b9c8c3448f891e12247904abd97e62af49104da18fba1f6c3c68ee910152fce20987e8890f1bbc3ae848708422fcc4694d57807e01e4a5080e71ca1313e3e18c4e836f06dc0dc92f299c7035406182d284bb09741404cc384ee0b32571c6730b122b8c17f47998c161e62655c0d9201d28e61158958915322a451c4c23a7d60cba60fc01b1b65304607e82d296930a7c7ab4b458ba250847ab4b1da29646343534aeb8baa26b226ac4e109a91b8e21886e295cf1714311455984be156255fca1109d604a45754a7d9b924b4a521c65707360e8c2b58c011091080610b82009423178c2a982170ae924663268919111127be8238406921f137c487466789ea199a4edc6551465275643082ab254526ce0258960935b153c00546678cce29f49779318873b114448f8cc9073a3004655412599c604924c4cbd909e62f0a4a8cfcd061d238676a86811821231e2f587ae91531294521484d814203fa397cdfb1aae37fc70085871bf119962f8872f228e1eba1f6d13b0bda3ee4332879d0f3e0a5477487c7268218a431584f91eed0e662aa83bb07da0e641c6466b8cd6485c8999318825b034c60f83a1025a11e2093c1dd024d034606893a100d9048633e81209063493c23847d585b60d54889474789d2101221fc43f1d0504ee0a392bb06961d1c980813b226e51b23dac08f011609fa3d0d047081d1da612f938685bb4adc95242018ab20b7410087688e971914847440d81aa035c311419589d2156c1cc83ed04e61032090c3552585027e047874a805b0e4435b80bb09da3d7c01680a90fb2011c941402d9ebe0e4435b80bb0ac2027c2b08685072202ec35b8f5f005a00842d68555262617ec37d812121f20fa40e8402d8bae13b452d9079225220c43209099005a1f541948a10824313b40ca409fa5c2077c3c791d90bae13b48478121024e1e8432286410a7a027c3da47d180a60e9a052c3a71b0202923dad3df04051e862eb84ed1e2e103c86483ed1b011db61f68034888f175c2769317088d0656093853d024305e40908194820b175c1f481048e53222445447278c8a) (ReplayFast.packedGroup 6 0x14dc07b8e8700c6009421d80dd018602fc691853d1d1e10540568e97051a189c21e817319461dc47138001007600f466a879b255a38147338e8b033e04241858e3f0702186c2678036815b3a4c29e8e8f082a11a46ed81911aee03d472680f71d0e009421d80b71462000416880ad1d150b4603181a319aa135205bce9308d2376c07a8e4d0a6e009406e86cb0e1a02b405b8e8a815b031c35282d1137a02b229ec0b91d1a031c87240b9832235dc2348ddb01ea393474985370876355c36586cf0e1a1dec37180b925cd11a60c88616850f104c748421f9a461a4a0c8c0f31bb63a4c0c88e8d01f2393429b843b01ba42bc36b86db0e1a1dec21b80b9286906460c88e8f004a031c691837b1bf60efa0c8ce93082a03e472680f31bb610ec63b87750ee63eb436981911c0a02d400383b1040f12040a88e26816b03cc6ed80dd012902c67438e6708d23f7c939409987f63a42012ce931d2a14c474a80251bb63a4c20b86e30ee61b4c06e8098804b14f474780691d2a10ec74980f701ea3a1c72680251d2202240588e97051a189c10340b19d220de407a8e4d01ee3a1c0798d7700d23a4c74a843b0bce02c405a8e8c8163105c01f8bf3248a1dd43b980b104921d643b58287072e1ebc69640b59d22022407a8e4d034a03dc74380f31aee01a4749843b018e031405a8e85050e1af410385770c4a188430e90650d3d02d602c80f51c9a03dc0798e93016a11a4139821e88d335dc3f984691ccd02d60d280dd2025009601286cf0ef602d2012ce93082e10ec06e8025086d15160038a30816b10ec74984170d85009607a8e4d01e635dc749843b01ba009407b8e87050e3a141468e9701e635dc05a8e928a7b3a4c74a84170b3614f474885451bb603cc07b8d771d0e0a3414386e31d2e3a143ba86c9016b02841fd85f71d1a1fcc05a45459d2a3a4c20b85450db61dec37145459d2a166c29e8e91070602fc2a28d7701f603e47438e4d051a0a1c74b8e850b8a3cbc939819109be399c702945f03f633fa2a2ce93082e10ec06e905f0876037a29ece93082e10ec37187750ee61b243b585451d0e03dc07d853d1bb51516749828b051a0a1c7458e971d0a183c91084bf0a89166e7498e95082e166c6ed80f301ea1b8c6bb8e4d1d2610ec06e80248dc710ec74986c381ba10da012c0630eea1dc43648025000201e22cdc59b1c9a18ae07c86179aee00e421d80dd2119183e0598e8c8bff3c7c748459b9d2a06940418e93082e10ec06e8eff038e10ec2a088ae88773a4c0638d2307b60f541e78d771d1a3a3c07d80f301f20dec0598e871bb639341df8e970c4e14dc146843b1d2a166c0d28edb0bfe12340328e2688773a4c1ed8d7701f63a1c1e78e8f07aa3a340598e97051a106407c8e4d0a6e03cc6ed80830c4e03748588e2700ca068421d459b9d260f5474683db1aee014c1e78e8f06f6166a2ffce93082e020c06e843a8b934064a09459b817e2e022c6c0b31d1d156e4358e3e8a8b0ca471f453d81be35da26ac70701d2415225cc0a9120512860bd887c893f111c025442b95d21f3441c4389a4b614f211dc45109ba034c6648a0a80e32e5c4f4858d00e227a2117d11304c64c9c4d494630ab6192c19891570856315c24f859a80e307741c48add00e20af41b740718712320456e8bdf00e2035c0ba832f09720cc43258c6b04c610d430e86a915ba0e240ba833104c608ec77184b918d60cbc3288b3d1906128474f8ec905da38ec0e1911f1db213cc629407187122b74117807118fa176488982630c9e002a038c22f00e22b742e48c830712320456e892118d6483462984e1164205ec328889309aa447c28a80da845f0e2456e8921155a031c1178cbb0c7e28ca038cadd07ba01c2266c66909e63ce21c4cc8115ba08ec59e833706860d1c6418669071231ec1f18c7d099a44043fa86c113d2195c56e85e3211e31ac5f18bde87c7178c13189ac87130d1c6418343066e2b7411d8b3d124215841c485d904c6002c326864f0c82191c2ae833302de15142f385cd13d2423c78a817b02f231ac64383e318a651745038c128a8b15141a38c8304762cf433483370d361fc43cf92c114ad0e266408347190608ec59e8669066e31f488087f10f3e17fa0bfc17f07110c3618685fd0a1117fe99f8a5684770c6c11d4187809644440c39282847745141a091b512a2489c1a091f704761a0c0ee88e10ff630f211dd14515ba097c12d82db06820c6c11d83108b9302a42e48ee518f517262b0890903ca139c3818ced0b2912e67e484b9058a2b7225ccadd09ce1f942d441b5836a3e721f8c47d07961c143b1878709710fa636b8190863b2a4c045831c83c311ec0e7c4bb0a4506ce2eb877680c330b48a282670c2e174c03085c5036618cc1648425244d06ce0d9806106820fc430741b3a28a018430b826705b64f84616834102ea0fa464881e101b501861a082f7228a09a416d86170df6073c1a08061228a0b6c30b85d304ce4f8461683410b9217fc309817d14960dbc5618d52835f0c6c30b91270a9e4514133826905b64f84a538c2d06820dac1b682c90366061c1018c6f231606bc78188e08c2f451413394a706360d0430b461f98e62b5230bc36b059e079c91346138682183e18d88e08b7f02ec63941999a1e325468581990e5d14a66a98f170a51)))) (q (q (ReplayFast.packedGroup 6 0xf6401f8ba108f6348c55492db1422178c6ed926f0116015413a82b71d0e03a403c86c50eba16bc2bb867f01720ed430d83bb1d1d00f60128e8d00023c3401e91b71d260d8c29184bb1aee5284362875324423a4421481db268a14aa01ece95236e00f202ec3631aed00f67868685004a3a3402e803d1c9901760ad814f1aee389c1ec847f03b100f60128e8d0a660fc47478f1f1d220ddc20e803d1aee00fc1ec80e700f21a8436284bb0ea60f7a01ec0251d1a05447138e9308fe0f540ec40258002017405b8e8f007a02b474a847d004902b6031803d174202dc7478e93079e076410384811c4e053c40784d8807b11ec08980b71d1e018c0b98d7707a604847938e93082a060c726803d0ece1b3c06f818f1bb500f608980b71d1e017403188b707623a441b983f9184a36042a980ad0079060e20a83d318ee1dd47d686c90a8a0ec20b9c05d00023c12089c0b71d1e04240858e271c7e044c23d81070df23c9c3bd81211aee056c7268c771d25048692b8e928227042471380b71d1e01740008481004b07641e98024817304340318d23024102de02e80631a463f8405c8e3f016e332c080810d0212389c08981218a9a4cc497686731741044e0d3837b10360f0c9c88e9108f63a5408384bf1fdd02e6031805d1fc21784046810b18f2205405bc06300ba3f842f08d231df102b608581831029018e74980b100c604a44ca409988f611fc1df842d1d29018e0318e8f01320dec237846d1d2602d46bb80eb015a389c0588d230a623a542169391077e3cac23d80b71c7e041c79386cb01be513c6ed8e670116123c67840b780ba02340858b12813302d46bb8e9300c63a3c0568e270162118c746891f29421b1437780b90a6e0264726847b016d02e6a5086cf0ef61b2c3c384b717e611ec2ff40b580020d8a058c00107aa0f6c7468d7700ba3c12056ce93015a0f6c0a88d76815b3a4c0318e8f016a3a54298812902a202c46bb80ad1e3d02d6858891f1e5902c67488e950e022f044f5924a815b3a4c1ed80631d1e118c23d84911d2a14c425b814f0f0a393438581a525cd018e74980b1016a02b4227847b1d260f3c1d48e270932127427786830cf6018c6bb815b1c9a14dc0b98bd515fa0ce416c856480c7495c0318f271c9a02de08382a31c7d02d6056847b1d260f3c20a83a90002474c05a8e270932146428a80db050a05cc726815b1aee03ac36e8e6f035a38fc7458183068649f205ace93016302c429b814f1c9902c6056847b1d260f3c23184b702a21e1c92b8d76815b3a4c1e780011a46076423e84811d2a389c09581230252053c0e1906d1c9a14dc45a80ad09ba114416d86b9179a02c42958bd5085210c474b85f1179e23740d940b189ba1a7c33e839c815b048429140998a6e14c47268e95085a3c4a01ece3f029e041c7134039880e40dc56d40259e0a35da001c1071c7d000601280030876000401c8e4d015a00f474680991aee00fc4624099807a3a340018001007239340568e9301ba03cc6ed90af0dae1c340e4403d807a35dc0018001007239340568e93286a1c3c3bd80b101320dec63b8e8e81633a4c01c8e4d0006000405694350e121b4c01e80b51aed02b60d181a11d161cac713409981e6376c001864b0ca202fc69180430082399c702810d0dcd00f601c8073007a05aa031c481067d00f600180010186044c16d814c8073030c06280c7158618ac6ed40019d2611ec0008e8d007235dca5086c50d961d7437787530e1a1c6474784911c4e018c0838e8b1c7e4f1c0d68e05007a393415184bb09a24884748403d8a6e4b9a01cc0011d1a3a4c06e80f301f200e46ed8e4d1d1e12447138537007a1b5c386833c807b42bc749403980023a340798ddb008a3a4c23d87190ebe1b4c05a40019d26000420c84150b1a3a5a000c0010006192c32880bf00a600e424e837b170100e60798ddb00a611ec001843b1d2602fc2488e8f02a23814020883b1d220df45c04001800211ec0018e931aee00e472680991c4e124474792570e1a50d40cf803c81333a4c01c8e4d03423404031c47b00c6000a01cc47b000610ec06380c3018a2b0c6ed80df0d8a1d7437780391c4e018e083803d864e38fa01cc47b0006193c21d8e93018e0c142488e8f03ce22f445b8b911ff60dcc7488325254e0612000c47b0006193c325865108763a4c06380c5017e348c74580011bb600f472680f915da35dc743828b007206a40d68e3f1c4e124474780df0d8a1d7445b8e91056a02c201ccd770072020c001843b01ba3efc3f981fd22c100f674581c7007a35dc07d8369007a35dc07d8e870516068c0008ddb08763a4c29b8083110a1b6201ec1a30002376c041800308763a4c06e8063007214dc51886c50d961e6c386829103960cac71f400188763a4c06e80f301ee03d46bb8e871c9a068c01e800105a100f629b88b880073a4c2348ddb01723a3400184130131000e2348ddb032235dc07a8e4d1d2614dc21d80dd0006417c5184003815a11ec05c8e8d08d2376c07a8e4d032235dc0128e93017e348c01d803d1c0a399c0018e97016e3a3c19f8e270926122c72140b78172183a001c003000e0004056847b08d2376c07a8e4d1d2614dc07b8e87004a10ec146843d10b61dd47138fad09220ec474740ad81723a340c88d7708d2376c07a8e4d1d26) (ReplayFast.packedGroup 6 0x3be2ef817b09c24a0c97a8645008e30745908ffb0c6503b627685e5097101b698692ef00d903ae13f8329032d03a61a3835681cf096c1a1833081cb17848c140df88ae456a05cc31b1b7902d62a487fc816301841c840ab881e02ac5bf8746813308ac000407d9c06382c1228d5c80f318c482540038006295202ed1b71e0a006c0278d3902cd01565b1863c807700ec32a8aa11466269a01dc05517fe301c01d839116bd01565508d7f134d00ee5af8c071542529c5508c0300760d0461689a7030e195ca588bff194e152497d8c088077300c17588c9119a301401d8c091eda4e942f587e31ad63bac36081b1051618a420b80f1219d00ee55088cf25760d2c662867d134e0b6c3378d2b057e2ab201bc4e10941004611f86792471001e2f18280800717b42f58a52800302c46bb80371d1a0f640038003006e38147468467016205a40a0817700fa3a440008e95083a0ddc6bb803b002239341ca87550eb61d4c36783df0576037c25d8e3f1cda376a000c00701620004001805c800f3a4c03e8e91006e3a341bb80031c0a02c46bb803b01d60f5ca50800712361b14363852f0ac21d4c04c869f24421f0474a4037816235dc000837b00aa11ec1df8e93082210b474a83db0a6200da02ac055016235dc74980eb00fa3a4400080b31d2e107c0018e0500760f6c03c86cf0ef610dc2988e9500bb12440b440559d2602c46bb83db03b1000602e80011d1e0044726807d1d22000c7028e9302aa35dc1e8803b01d6015202ece931d1e00040088e4d00ba05546bb83d30006381401d80eb00f21b1c369847d1d2a11ec05a8e8d1a4602e48b98dda8173000c6998e0480bb3a3c0088e4d000201f4748841b0a5e3a4c1e7805d006f000c702803b01d600da000ce8f1c4e120400040b79dea0602000ce8f00fa3a447138001116e0f3c749400180063814081807d1d220de420d80010ebe1d8c3b58f2707c2234c08393c71d2a38fc745808d15260ca48fe40b5802239340dc807d1d22106ca5080eb0d8a1b3c48087530ef634b4910941f0bd212ec9d68e96802301f474880031c0a3a4c00880ef0a6e376c0588d770076001c1ed8a311d1a1b3c3bd80b8816300448238dda81331d5c3b59221072e12ec2b0869f0a45022e25d83f480fb00446ed83ff07fa087a02ec1551aed015680d8078809313f42d840118022000c70280411d2601540248d7680ab0f6c3eb40119d263a341ea8e931d1a000c70290af0daa1bb40728467208200441e34049800242d201fd4131e4e0fa201ec0ed039100de82f8078800f52847fc8bf28007009405b80031c4e0424749800702a235dc03e803c800f138c0a7854280073a4c01f8d77006e042c71f80071d1e000c7468d230226528420c86c51d2e1bbc2cb847b020d00fe01b80071d1e009400180b702b61504216810b021a00c400d8029005e348c9c883bf1982441479784e5007100de0018e8d000200dc1ec805c806f04c405b8025006e3e046bb804f03ea04ba01bc0031d1a02dc01280011a4600dc74a81b90a723a4c0ad8d7700fa044c6ed8419221e3a5c13c87cd031e20c41ba4037806e38fc012852f08fe1f2437c8f270f121b2c25b846300aa02dc06f803d996e376a01bc0031d1a00dc74a803d02b635dc7498417022500f60988001007900de09880b7000206fc43582ab1d2212ec01b803d86c605aa01bc0031d1a0094297815b1d262af46bb400780063a3405b80250a5e0f2c003846309c611c408780371c4e1204a1f87830eba1bbc24388b7020e3a542ad8e90806f001c00184631d1a0f2c0a78e4d02a235dc01f80e700f21b1c3ab8048800f02dc0038ddb006e02d4713403780063a341e5848103b2120409880071bb60ea40018e8d004a1264282850f006e38fc01e8e92800f001c74940638e66072a003c0031d1a0f2c012852f082a039408984371aee1dd40a88fad11c6389a001c02509ca3a4c0018e8f082a0f3c03187750ee21b240038e9107f6376c06f8d7702a2056c7138e4d09020684045406380063a3c1e78415004a14bc04c80631aed026662d802480c703ac21b4007879e02dc012852f1f5a1b2445b847d0902081c74a8e271aee053c06f8e4d00c6376a001c0b7004a14bc1bd80e9000e35dc0ad8ccb02a2118c71380991d26150405884b703b21e0c69885050dde0aac00140079d26001c6ed807d87b64b6a003c0b70002443c1fd8e931d22104c0b98d7701d60f6c0c187750ee61b243b5944f00f201f473380071f6a09cc1f080b30b6903a61bd8001020204240858e271c7e069c0908ddb013204d437c877b01d2060e74980250a5e03ac1ed80b882430dec0848e27021638fc0d38101004a14bc04c81350de63c9c38586cb039639340ad8d7701be0f6c7494113804a14bca508ff90fd103a685a8d7681730fec1438436816f009455881df004902d60848cb6815b10c406d408b8eba1bbc1d880110269018e07780010116443c1fd8e910112104c21b87750ee61b243b58a31289e001c73383e11f6a09cc8fe8e8715260b44745405582b635da01ec7950e31009601e80550b62018c01e8b89004a3a3405a8d7707b20154031803d1b822e841808d23072228b4108907905ba399a02ac0251d1a02d46bb83d900c600f402a8b89155221b40ee898f2622267a02ac063004a00f405a8e8d1aee)) (q (ReplayFast.packedGroup 6 0x3d740d584e113750afe19b9112820f08ec3458649116246dc62f8c0b0d46277203ec91f1e350096012823b116233a45128958804b08ec4588f0d236e3d8432a817305a233dc03e8107121e28cc29181ab19964adc0128a47146a128c51f4107847604744588f0d236e243c15f407d99ee0b447b088b102e608ec08e8f0d236e15cc08382dd121e148c0d5807c85bb243c29181ab004b009473c82451b290afe29181ab1c1d026e32a9283013621b211dc68b11623d44127895880bb3d848db81eb0a0213642a18f0d236e3d8402e411d857e0474458823b05ba274c17ac4e503d6150a16ec2f5094622c415f82dd023a26ac11dd1ff04750bd68db88b1057e0b944dd42d1a16e3a0c1b842bf91623d840b982e505a20afc345811d0c9200041159057126d0b4616882bf1e1a05dc172894682ef08ac4588f6102ed0b46168811d1e1a46dc7b081eb1a32150c02ec4db06da0dc4553805c85a30b448db81d9095e26dc172d1b71ec20b92168c2d1057e110c25284bd0392169452f81a485cb07745638d3f06e203ec02e42d18c4a0afc08e88b11ec208ec251893d045618ec000833725720daa15fd1b71ec20afc168896905ca128c4b642e59ec20afc345824f12910b4615f82dd1ec2259a15fc2d1057d0b763458649023a415a168c11d05a21a2c324905685a33d8416891ff12cd0b468db8f6123fe25a42528964857f047411dd1b71ec22b1c0ee88c106e2059c14f80fb229a32f416742098b6216b42fd8d9c81a7034c11d8ce103ab08ec06986b7041215fc33e835d05b64bd433789d502520752104c2090476034c3c784ad12f1082611d80d309c62ddc32e8f6d0fba1f6c3cf8b7304122dbc2b182e523ad08ee15f823b094e12b45a542bf84122fc406981eb244e30da11dcfd301a63d4410480d3047607ac9138c37137108ee4bd84b303b108266d280d381a6064e3428ba081a708ec61b82d10956034c104823b186e0b4425589d101a70b44255823b1dba0b6425686610d6e1dbc10686870fba1ce4174811d132a012c3518193057d02ae27480d3002e0e7c2f0812b123e02aa168c23b186e0b4461488e5155e26dc15f86a285a312d40ec42bf88aa114c6e5876e84773b7c11d914506820afc025880304de481215fc7fb0c2508ee76f831b228a0d0411d88e912a108ee76f80d306820b6c11d8b7a857719f497a8355259231840df8f010d510ade9f18f16856b078c06d86a9053e18ca155c58920ba4b4a150c2a116910aa671585791c6d0a8e3968d2885232b044b6428d84224802143cab718cd0a16017802919a6307a13ec6ff10a60d6c06d42798f4e06220c8c38901d2064213ac54f1b4e1f146da426589d213da0e5c9430396171c92d8655149e29740169393143909760e18165216a343423a403d834600f211cd0850619023e0478b808467176412e4223889e0e62096c4eb0259087e0309228840f15fc65a42039b2216ba0e9c1e503a507a617a8e3883b7018466c41cd80c207320e5ca1d1286072c52e8655146628120e5c94303ca139c50287e5149e489c1c841c98352195421989348367496c0d241a9945a284c4fd81a90d3e069451783910cba3db43ee879f0f6224d43668061145106a64fd8d7f1269069e0d2925b12c9069654881a517ae06a44cb41a583662d442ef8bd91eda265c8518ba5034e19140e484ef034a4b1c5e541c98fb63ba45ec8f6310ca0cdc5908bc2834b06945ec41b3932e51145eb81a98caa069e5198a90834b13d40ec84ef21f626220cfc57308021c0a0ccc1330ba200020cbc6ff0bfa345456c8a5a832335fc0f4418fa1821eb20c3ce7b1d523acc6978d96830b153c03b81fb04463fa4905400394aa000c420418385e61d043ce417f845605de0008173a5720aa20b4c01b1a95055630381e30a3a315a0a8d42f1ee209f20a7c57315de372a09ac2db0631044e2a88574821739c473c409b8a72306a035c34506dd009e04d8a9e8037006c26f806b004d041e6be8a26804f137c89384df0bba041c089810b07d6009c2fc8c58826329ac4fb410d94122b5a085c01b0bba041c089810b09be102c3bb80f501ee0434932894a821b177426f840b080a041c00d811302161ddc07b8633021a162c2bb80b315b61a4c8b18d1b192a343c68b85871a15048634986450659044e2ee84df07de0fcc1db8233047242242e6817f02fa193410184d3013614a2086c5dd08164d743bb410b82f63724a074107820e0fbc26f85dd0216009c00d86930c8a2fec9ef826514e604347a7894a821b2d8c26f85dd020e0fbc00d810b0d2619145fd8265004e4f7c53983e7221a0fac32293df065e2ba40868509129504363228bfb003a00bc09788e90c4a18bc7ce85770b120e9c54f8adb129630b40cc85bf12ad042e2688026820f177426f86930bba354c3218f3521ce006c19484df0bba1ddc07b80f50f55006e2ee84df020e006c6848693008e042c141827d01421f34319410b8036177426f8693224e041c08582731aa5042e023864516b6177413f832d01422a4c31941018d6e262a00dc1070bba137c26883e700361a4c322804727be0cbc1998ae90142040200dc10707d60f9c26880910bba00bc00d82e314024f7c1998ae915b2028414184df224e4ada083c4df09ae237401384df0bba13fa080c5dd04fe0a0c54f825f190d) (q (ReplayFast.packedGroup 6 0xeec341844f0cb23c848e392b7191220fa0b6d13528de10b432c9255078100a60a3844f0bca35d482b83a1005104f616285b0805333bc16d8683089e127409e837b2722113c32c80290d71056e16d921d028e1d120a8c691044233ba048c0910ed900a6017802900621c9422d82df183e456c0a541318aa24fb208ec2451cf90446586859f0bb609f408880f70c660b6c1aa811f0d764a32088d25b107a1bfc33e865705b6318400d8bf7080e4bd4964856b031d042e3b4804a815b06e405641079b563a741238eae815f07f40fd8c211e6d026e299843e80fb3c7c203407984be0cb2001c321000501b61d3805903ed017622b8ee680ab116c692404f866e2432006c22b05b219b42a3821125821e743d287410f4e1c8c17782f30afa062412581ad053217bc159800c804b3cf44b94003804a22c47b08003009e01b417a805500063d840278b11236e2c7c2518b2c80ab015434586490571013e2d280251e1a46dc02e804f034a01f403c8a51147a02bc522407d8b4a013c34582e50c8e192c4588f0d23d2042c4ab40798b4a013c02e8025236e3d840bb81a5163212a4593404f8d16015402e82e50b4a009408e86470c9622c478691b71ec201e48f4810b043a01f404d804f14c612a4533404f8422013c0888dfc813729a40278a8e80fb026c49e40798d16192402a8025023a192c4588f0d236e3d8403c807d020e0ae4454410780fa3d8478688b10d16192c08e802500ba192402a807905ca46dc04d8a3b149219ac15c803a8137041c49c407d9ec23c34458868b0c960474012805d0c92015403c82e5236e013c04d807d1645026e1488131095e026a098c66712d1026e5378cf7161d013e10882d904560004126804f1acd01e60e48079160208ac0cc8a9480f308448eb87a50e7e31c43328b0680ab00944588f0d236e3d8402a80790b4a0b4456681a500ba0b94142816d199611bc532821d013618c42e98173060e1fcc285810d147a02be3338a4c813701e48db8f6105a21694142816d05ca332c237904a80f301540018f6100f22cd423582d103fd01e6001802511623d84036c17f039501560018f6100da0154538800300da3d8402a887f1e1a2d1c2b080250d16191c32588b1039608440858665168101560368561236e3d841688079013604cc16285df02a202bc3f9829300a902be5068107141d01e67b091b700da0b444588acd0ac20874098830714c501b608e838f05b200942a3856100061a2c32d864b0c923c348db8f7f10de1e743d28ee90e821cfc638820d042201b419b82f100f202bc504860509da2992057c9f318823d440574079866e0094345865b0c8e192c4588f0d236e1a6c34e85f1090601e43e989ff0216290203cd1b71ec242dc6aa406d8006072c1b5813300f213b44974003800646dc7b0815b00da08a40c38561034e25a4254896c830f000c114815b035600947b08931051a25ba0adc025035617b400188b11ec2056c2b982d1041e08ac4868001066e0c2495c8186841f083c0e441ffa36e22c40ff4229a36e3d840ee82d11a7d06ae0d582d1000506ae78681ab03ba2684107d1b71162000c0ffcacd15ed06ae8db8f611a7d01b68db8f610a0207ac16884d880071a2c3248f0d236e3d84001806d164606ac59884a3162a11c4275897683573d444bb407d895212945989117162901b60018f6102b615840d381ab00da12a403e41ab82b6000c3458649236e3d840d582b9161106ae2b081a714ce093c2578b1682b7189427e407d92923d44534406d9ec21a2c00184a900fa056c32380cf004a12a4312868b0c9622c47868f6103560cdc1a1806d07c62cac7a8897083570dac136832c82b72c9c7a8896e80fb189432a85611e11000e7b088b1004a18940bf80030b55013e1e183c500660902001c025023a1a2c32388b11e1a46dc0ad807d207a03ec067811b1e0a40a4001804f1c2101f68db8f0d116200940ad81c9023a01f43b0837082b707246ac918d1b4e000c75c83d51d8101f608d83710006186475c8e1107b2056c6cb40258d16191c4588f0d236e3d8411d802500fa16940d5820f03fe03e407d8370841f2f346158d5922960f0c1e2918d1b4e00c406b8287029a2bd423f8e3083ff3e940678aca835746dc458807d0b4a06ac11484a9187506ae7b091b71e1a22c408e823b004a01f42d281ab0d16191c325864915fe07640ff8fc709461fc45d38739041e36ba114d1b71e1a22c411d802500fa16940d5868b0cb6191c3258435095207fc2118c3904ea046c6ac9047207a1f6455941ff866e0cb41b5836d053603f41678149019d06ae61f8c6d09522f8203ec07d116208ec52391b7147e041e25481c880fb08ec345865b0c8e192c4588f0d236e3d8403e887916362cfc5998b2914da13d4108810b1672475c9ea879d16763ba487b813280fb08ec08e868b0c8e192c4588f0d020e0844638873b0f46475c03e89051596319c085c1ff0fde43f4821911280fb041c108811d18e21cec3d191d704521fc4012868b0c9619244588f0d0356128c03e8adf18fe30543518475123e359203ec1070422047411487f118e21cec3d191d70356128c012823b11621a2c7e3871f066e0afc10e8aa500fa042a15fc21123ae1a2c45882bf19ee303a15fc64b222506ae11d868b0c9622c478691b7187e2acc61c92d7057e) (ReplayFast.packedGroup 6 0xe8444441b98a2210aa041cb9f224e020c15d418d858a3b5c21c818d036f078c4b941afa90201c20d6c6710caa0a8c54540a1831e276c0d680a10bbe19c406282b481432b6406d884d014207dc02883ae835b2b642ef8caf1586296c5b18283052618f417d418f8ce2141c29f83e5040e02048ec81b7280e036a0c6d40324c906165cf8cf2810f0d1c043884b045d060e5e4818318ba12cc2568bfd184e3d6c4e7418380062e0a0bdc5c5080d04de0bf882e8243048431f925882430484069863f0efd03465728ae115a22ae40688a98824319c4465895e81d719c473540e9934616e406d40e5a27608ac0c140dfa6ae4f7c64e408993e227b42f589f4810f0d1c6b7826318a24c9c04e8331037e1842042c2630c1902062ef80a1056d015e12f8918806f015c040868700ae197c2d3865d0cc2198c31b80df006e0214044808701ca21cc43888831a3a0d1c27790bd0992179c30593b110f5039601b842700ae018406940df806e015c06f80e50cc6198432e887107ee220a06fc057010200dc07580e9259e06bc16d85a701be034a075c057006e02c402b80811eda00dc0758ed101a503ae422892904220792072c08101c903a602b80811eda00dc07289170cc23b4447340e58d0e015a040c0370fba1ec404080e501d2006c3ee87b10f1a015c042808901d643fc05888f921de2d8c46b40eb810a022447a90ef16c62342074c057122602c449240e581ca4fc400d8b630fba1e34042808910222032072c85f1afe207a040c7dd006e015c075839101ca04dc0bd80810fca03a43c6812109be23e2090c085011243bc67b88d681034b2c0408911068e35bc1318f1d06620634090417b8fba039409b805707221f6c774808102f621dc48889170cc6098c40c8185066e02a42d941858d364c342f394830b4d05ee07287dd026e35fc40e86250102064209bc05707221ec404480870b7616f49bc912b0c72169c2f392bf122e178c32b878d010a022426388ff24c620aa072c05707221f743d88089010e03942dd93792256169c2f38137257e245a09bd25b0ffd039642e808500ae0e443ee878d0112215c2a7813711d6214487787ff01ca215209bc7dd0f1a0214044818510aa43bc8c4885081d71f743d8803701d643fc3c68085011204dc0bd8061295e23e487788d704e23d6c476890682f700dc3ee80eb0f6243fc030881c826f015c058885c81d71f740bd80eb0fba05ec32b878d031e018496581ad120e455409b41ad80c21e34042808922623e8c47c418f8cae189404082db228a30b41a0806112524aec33e92130cde515c2a6885d0d6a063a075c7b10f1a015c04080850112021c3fc80eb2256169c2f392bb10ce0b6c8a2834104be456c48c88df21de20ac93b88fe82f71ec4030891101d644ac95e8916806f211c01b880481d7015c044808717b500de01b817b113e015c0448087035a1f743ed87b11dd206e445185bb113a507419b8eeb261a03aa0dcc1ad0fba1ec43c6803702f6227c02b8081010a022416d87d525922a7444e83c904be224487f85a721de2264445891922b506b602b80371eda1a1c4518661111e2b1401488950962222a01bc847006e06e444c403780ae21a433186b7010a022405d86870fba1e3401b889121de131c44584491eb6223a0bdc05702f62e7c44c802d02f620142738081035a174c423889b0e961904023871b0fb2444c04e8350835b05ec5cf88990a5e201402b80850112227487f88470f661edc2e787df0f26222c7b690ef035905ee0e981b902f622620e9c1d3113a079444c88051afe012a0f2d1d711ee43fa0e9c895100a015c0dc8899005a211c16d883d006e444c4518891066e4bda0dcd25b100905ee1088832826f021404488f921de131446b84ef0be5020e97a84cb18c1015e0418057100903ae7a085a681cf2964519408380ae22840418ac080af000c02b4083905a43ca02bc82500ae0204041886301ce249c85d86410fde1764131825281cf218c041833700ae139c0f28089010e0d1c1a0892d110219a498a892b0bbe0b14075809d225a0c74319408380ae139c0f28087010624b443191110fca24ac42189150422039c463892681cf42ec32291128107015c2738081105a218c8948727211d015e04080830006039c46d8057104a0774932886305860af42518dc511e1015e044808500ae020c00188fb01ce236c87787930fee24b409b817b11e2109c44086690d32179c9ff8337104a077443193272222249c16a892a82f7020c00180e70946236a09bc0570106000c47d84ef09e213cc47893951259039e001882d21462092041c0031215015e02b882d0b25015e02b8927104a138409b892d010a0224025817b295e039c44988810cd2020c49592831a0e191467c93df08522cba041c17b125a02140448083010e18942f59315066e02a441183310e26375202bc825010211740bd886304c63c5488d86f700ae2e0209bc409068e170c1fb882502f63cd4465911f026e0cc435487cd03a61714a0541ad9122228c2bf889483572d742d8413b863604ea0ccc5791bfd05462ee8632803300640a841898cf64e541a385170a42147c9ba86e9188a32b40f39264830f31347a1833082ff3fb41414177931605ce05d898282a300ac4fe815082db398c01a415ba7c202bc01a40298052056c16d816d28de))))) (q (q (q (ReplayFast.packedGroup 6 0x3a44258a850d0a0c8c4b18985013224ca068c0d10cf219c42d640e9811e1ada068cda501a1034e0569364804f040401340d18cf619c45d040ad8812034c047834728064dd40f581e7015a2664074807101d64d5c35487cd03c60cc43de85a902121f9406840eb868e02b44cc8120815b0d1c9ba81e703ba07aca0180d3015a192c3de8f330d660604017826b036e03aa056c34726ea4d5c35486e90159034e4f380d281bf0aa471d40d3881216b40698d890b81034e11b85ae811f034c0a087e509ca05040698025011e19e4892408f821e05040698025068e04649ab8ca9193a037c6bd836f037e193c19892e3011e05242cc410f868e4dd4069867b28e6052c62286af0311034e087814124b6034c32b8119068e4d5c67a8f4e821f050401389e72249034e0a080d30baa009c33e867b0d0a043a069c67b01a5052e9ac86aa80db18f403641418b6e51141a3860282333e8c1a3937506060e4408c857f093e255a08cc3f71f460d1c9ba812126ae147428d86a9188a0dbc0f3815501d216aa087ca850b5e19e43cc4109864e0cac46a4101820204242b985e3021e09b4139817b0c65043e08081090ada195c47790650c5e3d241fe902e8203040408780291afe167c01280831685043e01285a51afe262a080cd7f004a04044fe8212820316940128d7f020104262f1859f021228441a482570b4a00945cf810f0d6e0c8c038876f26be026457c410f821236fc2f18cef04ae15440b4859f080e029c63c8f3b0b4a2e7c08c41098bc604c46778d7f0b4a00945cf86570ad60e6c1cf83a3199e2e040c381410296205408792f102120cbc0c682fd02d50636191816a830f2e7c1cf85a50f722e820a5cb9f004a35fc2f1813119de0e8c1cd8b810282333c00d814b13d605920a5cb9f004a35fc2f1813119de0e8c1cd8b810282333c2d28333065e05b412d933b265505066578c43084a07bc1a98c2282630b1c6a4411982962e82012ced712e6449c0cf85e3058a0464012859f029e27bc0988119004a167c15385f5085e098c3114133a08e1c0a098c5e7004a167c8da85a5023215840e481a7026204cc0008337045601c47758be0826316940988b9f156a2e82098c5a50bc60b1408c80250b3e053c1538fa3239a2e7c32b8187255206347ce842f0d26097c0cf8131080e029c13980350aea050422d8e9a831b098c0124187a39a444421c8db103ae06320a7c2a71df62b9a012c71702324fc42cf85e3058a09fc10c8fa30cae455c349863307fa41942068025191a061a012cfa30232178c162865704fe18cc2cf869307fa419420693f1004a060438b91cd029e0cca012c5e3058a195c13f8633173e04647d1859f0d260ff4832840d1f8a2ad49f885a500620094171833313d64df20c6c15714c2036a08cd1cd0b4a0d1c0c6411196e2000c0888c35156635fc4dd411180e200b401487dd0f3e28fc10891d700c230e2078c1930a9a0b6c585865701724b8c42440e581e2105c0d8811881ab29e406a811116c1035606a80e516d200a43ee879f14f225ec05481d5071e15a490a820d04622d920eacebd14f10616078841703f5046686681fa822335fc4bd40d581ca2da406a802d16c1039653c8655146625ea006c2d90cda08ac0068211267a3edc072879d090a09e2041c1110105035692d897a81431bfc32a8731014100de01b8027030900de01b85a50ad6167c6dc88ea806f176c32b8e2f0bb62e7c01380d517f2046430380370f7a192c1134119804e176c5cf80d517f20d1c64c4027973e397408c839f023220a42a78dbf1fce13a413380270596296a08cc5a50a9e08e46df8df90232075211cd419071620a42a789fd0cae075433d83a304d2319211bcb9f1cb907562d28b9f174104662fe88290a9e176c32b867b051e044435382a50472296c19183251ea631545d580111df9035606a80d9069a18249d5406f8d0a01bc08c4193842e156209dc573157d02e62f090a91b4a064a014c0b90052034c343866103aa51e409d41d5817200a406986870cbe19843ea8ab282771f5453d40b99eda00a45d780291eda1a1c3308abb01a63c447524029817204ec8f880291eda3d6c4b0413b817200a47b6813b15a604ec05c80291eda12d454d413b827602e40148b9c8173075405c8b4e83ab08dc5cc81d4846f33ac0ea4229896a00ea0eac0b91eda2dac2598b58817302e47b68685027631220e1c83d03a902de2f093e6806f19ec9ca8f4f068e0fdc02586e90a4206049a580b68023195c76540078812001c78c85ae800f178c67783030bc6268c677864b0c8a19440088037000e0c949ab81c306de079c05641c38c9e178c06782e30c964d5c32886451346004401b8615199e33bc3498797058631140e184ed045211bc12e422999960592003c5e30c9e033c32286930802001a01bccef0c9e192c354859d0d4e0c941a7842d1e51005601b8014841f00dc1f64207806e3e82101c0370dc102f601b80bc83ff00dc7d841fb806e1b920deceb70ae639da08cc681043e0b6c18883372612456c2a681191dda2a2208cc48d0406034a037c1fb00de2c2c2d881ff10b20e8c2c2859905b61a0435f86530b1608dc01a8119046e0b6c5fd85e11a864502037c5910d7e1a0416d90e923a206f40378d5883ff1a0410f8a8683f71a0410f8a7683cb16b45cf85ae83a7) (ReplayFast.packedGroup 6 0x2a45798cd1013105062fe86a6827b02a400684b316c102a61c880a912ae011c83c9444815302a409ac4b5001902a605d80a907222742093c0471eb102a634280a9024e16542d84121808e41e208fc4a500190426257800c820b0cec3a7818481df011c84740ed8bce17b40d740a3808e10cc05140db808e4a4a060c393001902ee0238ef0816b27f4672854f089e13a423b8750814b1f8404840a392fe028c00189cc8147028c4bf881312a6023c05d89c5020202941c489c8814b254c05180bb138a04044e5897f011e060c4b586630bd61a1c3f186c1001a2f8c6d289c2814725fc0308f6113922734052808f0146060a052c9c512fe023c0588183139219742a490271275028e4a980290fb63ba43ee87b105b6452407889c680ef1574017826905c2039c03b8c2081330bac0b94081808e1794519869309ca274202bc04705b619f496480570ca5011e04080470d1a18cc35f40818102011c34680a30efa0262051d4b9010102660409047010202640af80a501461a3c0cd865512bd029604c81610101028e04c808102c21a3c32c800d0a86043a04ccd3b0146026469b40a3816634d404ec3d50019026669d8095879e0032040c095001a02640404095801a020435f80470d1a18cc05994a48103003435f80470d1a18cc65283cf07aa32840598c9e80e716242d64047810201cc32b86550cb216c4023821d012a3254801861e810301cc04e868f0cae195434685b1008e020431a409d801a026604283db1a8d02161e9800c8103195c32a85b10c5e16b4039868f0d1a020c69d808101ee003432b86410c7e19646a3859d079a0a746a28fe323523fdc1b082f7014a00cc6c1408387b60032040cf1f182e1012039c083028e01cc0418085010218fc322831506c25212039c083028e020c0428073012a0c6c64d40958d1e195c32a90b70b62411c54f40738c8a021404180990cae195403980950636058c688813d1f8502661b383652239025604085911d5a13bc04180850b164aec32b86450caa04f430f810d1bee4e5a041c6bf010a02042bb847b0cae190432a8659008e0b04164821d291218bc006809506c20d9ca5a809916f20ef406d8145010633ec68d8cdb1a26347c68584191a4d026604283610c8a50bc1964095801a021432b8047043a195432c8d110c3e0e442598aa2810b021404a80470d7d025632a83230cae08742b38d10810b02146668ce2810b1914042829f053a047a042c2eb08f6195c35f804727ae3f8c10e8f5305964f7466f80dd028e02146458c951926323c02181a118320252042c6bf008e003432b821d181a00347a994b50cae195432c8083821e187a040c6570caa16b2006c08100060032040c00d0caa10cc4bc400d801a020c04085d30baa5112040c00d0132020401487db1dd21f743cf80c1016a1a5404280830042098c92d81a50102507404e833704620ee48fd4081810a496c040800c813b0274051941d05b60d4488d87ef02f22292060c085010629dc00680b1034a39a454784ab0f763d6c0ec40b5810a026492d8cbe81330214041800d016206ca042c00d010625e44a688090162069408081908107020c04c899b001a020c04c894d010a30dc4bc914504a200a43ee87b105f23b5c25e4083801a021461b80290fba1e7c2b0869f17ce020c8eb4099801a021461b80290fba1ec43cf80990a9248548eb838f041a31d47e54099801a021461b802916a652bc16d8bc50182109c0ec4085834a021467e80991afe266a04cc00d013225e404789a1034a00340428cfd013225e401284bd011e178c9d285eb055e3bac6b587b5066e264c3588d210746282a04cc08519fa35fc0d240859b4a0692006cb57133e026425e8f5124b61a7c0d28bed001a2f94076804a801b496c34f8bed034a026425e8f5117a6230c45f8061160a2a641318f150bb240c4106808500e20034107409981322d5c1a082f7133d026654c85df01322eb4851899e813302d434f8bed01322f1c0778bd309e6072454c8b57058a2c1416c8669034a111452f8071040a2f942a491bb066e1abc4cf40ef816a06940e48211160a0b6454c85df0d3e2fb43348099178e429c5d6844514be01c41028be50a9231a205ac10127e2253204cca99003616c46bf899e810708440d44081805a0692013c099004e02042b080e900521f743d8808f016902060848081011e009c67980d1004e020c074810506aa0b6c337845e8107020c07440278132023c34280ef0d0a009c08285ae8233023c4a541058132023c08c81050c161de44a541058232020404780e901e233ca077c0ef02ed02d64c380b5130503be3ea894a81cf0b8444640998102026434285b10cae171a04cc09901d2039c047802d01d2009c540409981de20f404c40ef8d0a16c404c92c9010243e42ea8657259209a497a817905b6213c58680d10a9632240828a1701b502660778119013203c4770411981021a7c087c4b30451042604086851b8103be04c808f010203bc1aa82bb0c06163a04cc08f19e60206040894f01321a1427387e50b6102660848685013203a2084cb0d0102023c3f681c28103023c040894a81333c944d281e4810302643ea8081013215fc06883550dd21aa4a2b858b026902065cf8b5b01320d6c068850713ae0d742bf808101b5026604c80bb01d7023c4c14099811e)) (q (ReplayFast.packedGroup 6 0x2477740178052005c004810e805300b40548057005a01844c14027a08e40f409b40179296015c0138061002d009e4ae811912c218940048057005a255c6d2854f12b2255412a80e51cfd0026037802d01520b6c02b855501021a040c380290fba1e340378685011e002466b80b50b62028c22087910df50026047808100ae15543408187088200a43ee878d00de00b401380990bf61bec00483dd014a028a047c05701021a040478555030e01bc34280b90b6213942eb85550bf600248ca815100c211846ef8c1f153d02e65b1809980de5112047c0570132023a052c7c30981023e02b8b25010215543408187088200a43ee878d00de1a14047845519ae13a405180a5040a074c05a80a70f22430a05ac06f00ae00b434284ef0f8605042d840a584c20822047c02d0895020602b808f0aaa069438e8681030e110402b85550bae028c01380290fb63ba43ee878d00de00b40d489e51016020204cc5550d023bcc0c3408f80ae175c2aa806f0e3a00b40d28681030e1104047809901de255a04cc02d1591023e02b85d70aaa028c013802900de00b46d08ad680df015c04780b919ca155403792e3013216241008ce513fa00d4521809127d90266052914080df015c04780b90132009c2cf806f011e0c6c92d894a8133175411180b4811f003409d815480af026404780cb017a03ac09d809900ae00ec259800c80af015c04c8ba9188e3db43f186c1020a015c0478099017a03a406580f1188e052410b854d25c600940068d7f135e208425289bf03ca11641dd8573071a0f741f58f55014504162f5810481e30264078804b12b503c604c804b01e204947b687e30d82003448e85eb17c62552092c057013226ca065c08f0196043e0809124820b2f8c00640cb81d2026402b80cb009603c4674895b12ba15ec4da40f1802e03a604c80bd011e03a489280eb85b6153405c80f1034a0732074c08f27e2023c02b80bd004a00a43ed8ee90132006c2cf80a312b625844aa8ed312b102f605e8099011e040467940bd80ae023c05e80e91afe1adc078898d130e15ec4c240e9811e02f402b86b700521f6c77487dd0f6203c416d8b9481cb13cc05140bd99e602666d2808f8132023c01689568133026402b808f005a279204cc08f013200b44ef4099811e00b407489e101ca3db43ed8ee90fc61b0432e808f01964d549d2935122020acc1588417036202f419d8d5f013102f6016874d102e02f2074c0e509ca0652072c02d0152023c072802d1dae260a072cf6d0fb63ba43f186c10cba023c01680cb01ca04f417580e926aa4e949a8910109f20ac440b810481d3023c01689e081cb023c01689d0811f023c9c9813c811f015c0168b930cba048435b80290fb63ba43f186c105d600b40658b8d112e2e3c9d2935122024d5415880e480af023c0168057004e03a407585cf150103ae02b944481d303ac02bc02719ee0464074802705b60d54586832f02f2049402b878f009503ae01680ea821b2d8c2d840cb826a032c016810d148a3d4449f410da4b6369449e40cb8196496c49940cb943600b6006802d1ebe036c087402d99ee00b2058d1c7019500b6086802d03ae256a016c0b100590436016839100521f743cf808f0ac2475c08681b7005a0e4401487dd0f3e475c3ed8ee90f620b6c8a481d703b6280a0dbc01b005a0e4418d81b6824f049c05141b78ac200b41c886850b521a0410f41ab89a6028a016c94b1f9600b44a584e70ac21a140db402d8356009c544894b14f200b453f8cf300520b6c8568447014506ae4a585610d0a06aa0dbc1b70b6108661a383308427278c56a80bb18c614bc0c2417b82f6028a0fec5e305b6085c12f9367228a08d20dcc46d1b01013602680030371077e92d801083733dec4a5418f8006252a0adca39129101360c7815b0372471c0ad818f03720a4c0ef92d3085e1504338804d0d55077e286905c8373168460d850d1515056e0dc8211031e017c2b99409031e15fc11081fd256e0a4c0ef815a842317d400641b99e1a0584a04418f8372063c07e9408831f06e4150857f0006063c16941b98ce2084413d8cb32142084c29d857f0a2606e2109c211196623643f3821189ca42842bf86710a76144c2888211018a10ac50a857f0ce214ec28985110dd208465618542841f25f427681d514f5011e023821a840b011c3944055808e01520fdc04721b507ae0238dfa83cf011c44d41e5808e29d20eec047106d07660238f2283af011c21941d5808e3c3a0e4c04705fd070e0238c4a836f011c45d41b3808e11920d7c047289906a60238a32834f011c83341a5808e486a0cfc04725d9065602392828323011c589418d808e46020c3c0470ca5061602385c68307392c71e84bf1c8d05ee023925882e7007400f855e827704ec0a4813d073e05cca298b37032a01dc3df4173827604f4055cab5015504ee09e8ea1027a05240b986b703ba0c5c09d4173827a0e94025416b89da058e0238692829304f40b185030291058e006813d02ab36940874149802e449201bc4df0145005e09e8017001a2e7c0874017827a005c2cf81490a9e23ac7b78db50ae6176c00684e90f4217d200bc13d02924fc401b84e9002e443c05b40378d6e04f40a480370b3e23f42844149820204f601680a98152003409e84b5170904f60548a81027a) (q (ReplayFast.packedGroup 6 0x36439a8e01008e09241228e0d1c1232ac68185a516d9011e0018007001e0dec02293911c3e00c43b2801f1ab602f40598e2101461a5c70a831f16cd01160038003001e007c6ad837b0b4616447048045016213a408b90e516fa0aac6558e1f0a76383412380a309f613cc51d4045800e164470485a10aee003c00f8d5b016638841bd83a70c7a016470086d10009007e003837b216a031c29390e50b4202c43e8400f800e386408280f11ab6386c823800f0b46206c203400f800e00c470c80f11c3604146ad81bb1c1201147068289208e00140338689003e058478281591bea03140638def0342003c1c383850706387404b8e210b1218742d58093008e046a04bc41f2195003e0038e19020a356c78280c701e2386c0dd8e09008a38348238005078215dc2d08dff1c02087431681e7001d007e0228e0d1c3204146ad9047000a03c470d81bb1c12007c0288f3d1c0238841218dff039615dc2f683c107861cb40514045800e000c70c8031020a356c8238005008a03c470d81bb1c12019c07d903d02c23c1c0ac8feb1bea007c6f78e210342038414b80970b460b341698233001d025e002881b272207e404b40bd820a021470c85271c3502e600180d4815307b408540a78006248a052c00313f100c600388b1000e02940188d93020a3adc8db8acc8063001c00180a51e1a06ec00080a91cee029c17580b5078a0f0c06b8b67006205346db40b5a36e001a054c007014a46dc1e280c71f49029e8238de3014e03ec1168ea6814f001c0528f05003e46dc1e140a59d7602146c99047000e000c0428d9301e23adc85b8ea71e1a038c05285a5236e1a2c14290b51d0619dc06280c3018e3964a048b91047e14ac0a68eb11d7e38b46db828b084211fc10340a59d6e378c85a80031d6e42dc75380c50c4216ac76081bd0ae6066400091b5192e2bac5448715150501e65c080788147000c50f409b80062e2a04cc4e901622b3469e4091812a20d2047c56b002102262d180068007000c00340818c62058a039c1371ad101be76684bf1c8101ae2d0800680c316845b6405782222c5c6178c33121a28ea016c11f1475009e02e8922804b063c00340198136060a003c00709d2075405e40098052036a003c0bd011e029c00380250bb2075c0408263019601cc03780610cd202640548057014a009c2aa809307ba3534051400781220b9c0eb8073017a029c068801921ea0d1c0c4817b26ae00b42f38089037e500c9ef821900d609440038008812301cc05e81d7014e02440c48bf4812301cc05e806f03ae018405380990152023c012808104c6176406580b505860294013880719720d140488331050205bc074820d27a61cdc63840b5817a023c05380250bb2075c0408263019601cc03780610cd240bc3d48091041a0cdc8d740a7817602f2047c073021a075c0474073817202d200cc5d900e600640b140899ac2052c0e7406f80de1a040eb817b068230b416d831b044a0c4c09f944880df0c6c1a0914503ae30b48da8143061e04fca24817a804b045401281a90102022408080a7084e01ba080c1a9013200b40d4808102020182004c7af0011040608084cd02f5029e08a8c2d02de2aac0bd409184c60cb417082e31352029c0484115835202d2086c025017902c608a810d21ba09942278133016204c424a40b18006045409281330162048c095844f0cea0eec098849b027604e40c8932c8277000c08a8125026602c41dd8123025605b209bcda9097e36aa09ac0831b1d04ce08a85aa8263054c8db412580062e7205ec1d7017904862448210817306a405c406b868a06fc0358d05066100e601c8210823316040b240db81b606aa08bc02901b611ca006c3ad0019043e1d5800c820b0f640064101886a0032078c3cb001903be254800c81db12ec29640eb89761182051c3ef014503a60be80a281cb138405140db89ba028a069c4db014502de22b80a2815b06340f5409b838e026a050c0e10b91021e0c981fc80e7006c0434071803629f2032c37f0371017e27480b6809f0134560401580ca0052013c62500e2013c117401b8242006c4a5801b01b639741a38f4f01a602b4932862f0c62058c35486ad0996192c0df8f0b1ba1006e00d908501b6065c0ce401b8202006c33e8671004a05da00dc0e9032a04042ef807301b6006c5b180eb0d521a9c1ac802701ca18cc02f80ed068e0282076c359163a14949bd80ed066609bc2038c1f034e05cc0ee40ed864a03b414080a7159d03ae07481950bbe01cc317805f0f7207dc0988401014e0ff40758b1d159d03b620094a9050103ae07593df03c503ae35386ab06b2078a072c1811dce045c07240e982022d6a072cf47030d02be28b80a280e7180c1a380730b46009a039c5a30171009e0d4802680bf04045ad801b256e0a4c0578169006a029c02f840680db18cc2178210804f02d4012c5df00da009c01282c500e501b65b182c5004a01b400f859508020652013c0250bbe009c09940738c6601cc10840098012084a065c00901d90226004808880e3002403840bd8012257a05cc009150d02d6004898a8153002441340a58012251204cc00913b1023e00489f0810300244fa406f80122702030c00912e9015e00489b0805b00240eb89ec805311440514017a85e08f42e893868013002434285ad002e) (ReplayFast.packedGroup 6 0x2c2f283f9002e415c0cd8861043a458c00c8954802f00240af804880170024005815f001203cc00783b301f605fc012400b818e00cc00484e901e6102c045800f00160ecc03b400b802211b4086801d005600bc0638033001213a4079840b011622940628b8104d2016c0d9800a80230024274847108f219240af8046801300242eb90a9002d002600b80b1018e00cc00780c3005e007401c80110036502447981690a560024a248b74802300e400b84e9001e00442a1810a802300440558016802300442d54039802200e42d58039002e004403680e3010e0192036c0b1018e030c049800700e23a249a94065803a00ac0178c79002e13a405880c701860d5406d802901da14ec02580aa80b700bc015801d114a09a42e54017802e031c0198011078205045b682108073006c08880e2802f00442d58011005e00ac00e8c790072016c00b857480b700e4508857102d6009201cc56f0072003c0fd80fe8073031c0198011078203dc108803916da05042b9856f110e016201cc4e9010213a4063803300220f04108844d02c5009e019801d00562e0406180c5005e029c092944904d2012a008c0110202009c015802f003a155c04b800f00662e045ba81870d22031c0618cc701fe01d41ff805d08060efc01c40278022179402d802701c50046008805b803e00b603580890091004600780110066031c01683bf091a02c4017801d02ca05ac097402d802201ac00780c304222db403280b109d20462013c007030a0092008c033003a00ac0178557012e2e040c3400f818e00cc00783c100d60efc058801101ea2db4015802f003a101c2eb808b016e2e040e14011818e00cc00783c101ea03f407c859100d60efc0588b6d02fe15dc10e80a5002202740418d711aa2361c6ff8d788023004405c846700dd003e07c821101fa031c062802b00b601b45b6857300e6003c013823f0046074449b81090059009e1088b6d0ade0074015802f18f200cc0598c01030e03ac093400f80e6016c01380f9042201b45b685730146313c0a380f901fa031c062802b047e055c3f981d1001d01ce07c821100da36945b6406d81f2084403685730edd01b602d8b630b55016e07c821101ea00cc017802b003a025c0358b6d00b60642013c0f501f20434013806b006e08445b684e900b60574239405b80ca032201bc0c7006600ac00e83bf1e7a03845c080ac80470244011402781f2031c01983c10422006c2d5857301ea03f4062802b03a251dc0124023906a02140114011806200340ae940900f600442f280d4802300c40068011017a42a40c2805a802301ec018800d02be00dc0a98211004e004400d806d007601cc09f81230b560b5ca0d8dc308f602bc08984ef088a083417487370e7a1e2c3c084c31b0a05c408e40738062057c108806d007602f403585890b22038404781af013201ba036c0b109d201cc2384027801a00c40af8211006e1a4400b80890b22030404d80b108e201b401340c19b3e3a64037824702723aaa04dc07b0076005c03580998182046a03dc10900f602e2047c42d0ca204840e4407b81de02c403d4073813201b6229813a80b71d240478d80806f00dc0078f7b022a013608480b8806f0034094800e802f17742f085aa802300c4006801f004e00440a08016804f00c405e815f042202c4274812908e23c7c32880290392073c06b8861004e04140394017806200340af8153003e084400880891a82005c1e083c505261d2423d806f023a04140b18171031635a200bc031003e02246a0815f02ba0844066842d085e04ac03680e9009a01bc0828d6d1b3636b46d586970a66026a008c031001a057c02d8211006e01ac05e8153002200c40af82111036005c0b1818b01ca041c08e8171020a35a208ec1051ac5041e23d83c5229604dc083810508fe358a072c16301ca062c71a802703c20472008c74900221d141e1411d82e2058c0c58e40806f0034018815f017a016c10885ab0b06067c2c4816b0e9232dc03e840f080e0ef401b808b100e0092037cd9f023a3a6202dc00d00b636040b5874880b7003401880bd0ad6077a026c05b05264adc13b92a502da062c0b1402780de3b3a001c003004d001e026800682831694003413f835a001a09ec00314f504ee1558006809f013c00340c9800e000c06441398006330a09bc003195501c6038800682672d140034131901e001a095c00316cd04960018dc682472a2c003411b80062e1208ac0031431044643a8006821b3c34003410180064112010c003004103a600193d681c7000c5c840e1a5a6001a06dc721000d03560018a7e81a3000c4c040cb800625ea05ec689000d02ce33b8006814719d400340978ce6001a049c671000d01ee001820e80d3000c0f7406780060b4a030c00306bd016600182cc808f1a2c003404380062bc200fc31f000d003e0018932801b00c4007801f1c3602146ad8e83208e42d40ac8df5000a030c0638def0902003405884e9022e11cc0fa83b308aa3584a248e1f1be614cc031400d800e00c400f8e1b010a356c00781591bde3a0c6fa81a1216a03748238005063e42dc7068069071e004c7048289008a38040218243033207cc6ff800d03fe1804388807b042901162b994a88027001c85a80c500a6004c030823e803f000c003800f003e356c02280bd0132)))) (q (q (ReplayFast.packedGroup 5 0x1f4400b8b81000e005401e80448033002400e8005011203ec008815f00360444071803301e6003c061802f0056045c1d9944919621774319814f066900460028089001203ec0628111047e006c0a080f3008e192c323801109d232c42ee8633029e082c0ca821c8023003c01780c3022202d40a6801102cd00160888004801b00ec09e400b812a395a002c00b001203ec00781f10066001400c8027001a399472a80f11cc21f442b980130ac2392402d8e50801b0064004800b0022001400680270082007406280c3001e017c017803300562e0400380c7007600a401c81a10206504c05086f10212418a014c033003a00ac5c0802f0fa215cc0098c7900d6496c798820b007e187412f80df1c56056c4a040198012002c0088005001a030c00780f300be00bc019801d00562e0400380c71bb2373c01d94130de21bf481d8dd300320f041df81d9006e010c02e401980120014079800f1bb2002c008800d005e030c019801d00562e04003803b00be373ca0986f10dfa40ec6e98deb01e237a43e88573002631e410580290652379a002c0c3001e0024079800b0022017c0178033003a00ac5c08007004e00640028049012a00ec6e681a11a02504a013c0c3001e00bc019801d00562e0400380c707820efc79e80ad03b2038405b80e300f2009a02fc02f029a028c0ac8046802300bc061800f001200cc00e802b1702001c09780110087038c0264019805e030c0078009006600740158b81000e002c02180490a6e00ec04a809d01e6017c3e8857318f201ac009820b24b60064a188e2880330684031803f00320ca46f8405f9c66385c0d080a08093002c00480f301f6003c024405b84863d92024c1f10066027404a8e5f1ca6375c3e885730ac239140098f650486393a021c02f003a0cdc061800f006600ac5c08007009a01e4012403d813a025429b803c800f001c2a1946b014d00f60d18337005e007401d804d025e0124021803d0026385a026c0330056007405440438346012401e8e0705da010a01ec1a301424f1c6f08fd7007901266e68d8b1bd9011604e80950076397c7298e231c9e01fc02282431c89005600480f3001e03740f8800d005238947288dd91cca00ec29a8103052a0104101810f002900a600480f3005237746e782ed0172042402140298052003201dc11f01de00ea01cce3701e238d2014c1a3009a362a00cc019005200e404a8e5a807314dc6c54029812a384a00cc0951bc9005e00b8ec701e23b1200bc09d012a3b0a005c0090016045c274815f005211c41cf80488023057c086400b801203cc02f80c70012003c2748543018602c46b080f30022) (ReplayFast.packedGroup 4 0x31c07c8cdd000a0254872800b19a614dc01d800329521bd473a400d805a00c4004c009012a2b3409a4009813a020c6c640038006014c03590b5017e031c293856b0012028c02a849706fe00d2004c14100d615cc60d800d089a333a003c0f9008e3a0c7d2912e800700cc00e802b17020444003803300d60f0406c93912482038406b80610786028c002801d1e0a154c0178187245a000c026812f00d20592001c0d70a76139c0014007802205040038059003a001478282110ae6008c052400780220024002801d1e0a08442a98033005e00ac0a08dcb00d6001c600820b04b2019c019802f0056372c0074011801201ac00380b3008e002403581e9000d0026086806b003e0022007d47708021f92004c007000a007478282110ae604cc2a9803300562e0492d820b04be0092003c00916da001c05c811f0212001400e8f05001e1744095802b005e31e40a085730dbe07040e28ba300ad001e19b80b90212047c0048b6d006600ac00e8079027a007492d8033014602d49a9800721822dd2003c02f003a00cc0158079170212649f98145000e2552007c00f010602546cc400f9b3602147634009800a00747828210800b07c4019802f0056007406280c3018e003c00480fb01e6001400d814101120f0408880e3047e00440af81590032)) (q (ReplayFast.packedGroup 3 0xc0188007001200047d291d11ede43a4028800500690006018800b016a025404e80011d6a452c60d40018062002409880b5159a3a0c6d981f500260002005c0b5012a027473a8acd1ce5001e01680b5021a0034823800b001e000c2d585e3000e150c0698cb31f4a030c06380ed1835003e81e90b7008e191c06785aa801702d4018800f01f642dc04a809d0015003e0a08011016a0434007800280233e9402880050441003e2ef8633183610c4823809f196609ec0da8542801b00b40188009816a0022005cf051b463ad2001c00d208e000c03e800b012a00c2005c00d00063ad404e80308007043485a8031017e) (q (ReplayFast.packedGroup 1 0x354012852f009e0004025802101ce334a000c001011a14bc351804f0c9a007c025817500060134096400380c20ca41569168800300b400380a5016a) (ReplayFast.packedGroup 0 0xeb80010006032c08480d0800702ec012400199ee00043c780248003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33757 : (runProg 6 (evenMask 217) (s33757,get4 s33757 0) p33757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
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
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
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
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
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
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h44 h64 h76 h84 h90 h93 h100 h102 h104 h116 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2242 44)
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
  have good : Claims4 f s33757 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4056 u14 14) u22 22),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R Z5066 u22 22) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1968 102),Z5769,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2855,(R Z7090 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z194,Z4363,Z194,Z194⟩,⟨(R Z1127 u94 94),(R (R Z5241 u22 22) u32 32),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u44 Z2198 44),Z5866,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u121 Z3059 121),(R Z7547 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z387,Z4654,Z387,Z387⟩,⟨Z1376,(R Z5450 u100 100),Z1376,Z1376⟩,⟨Z2426,Z6306,Z2426,Z2426⟩,Z3446⟩,⟨⟨Z647,(R (R Z4984 u14 14) u32 32),Z647,Z647⟩,⟨(R u65 Z1695 65),(R Z5630 u32 32),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2640 116),(R Z6819 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4112 u14 14),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5128 u84 84) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),Z5790,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2876,(R Z7166 u104 104),Z2876,Z2876⟩⟩,⟨⟨(R u102 Z289 102),(R Z4463 u32 32),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1165 71),(R Z5270 u22 22),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2241,Z6002,Z2241,Z2241⟩,⟨Z3255,(R Z7633 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u76 Z467 76),Z4704,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u76 Z1439 76),Z5479,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2446,Z6402,Z2446,Z2446⟩,Z3512⟩,⟨⟨(R u7 Z710 7),(R (R Z5001 u14 14) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u102 Z1756 102),(R Z5663 u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u116 Z2694 116),Z6863,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4176 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R Z5161 u84 84),Z969,Z969⟩,⟨Z2083,Z5815,Z2083,Z2083⟩,⟨(R u121 Z2951 121),(R Z7372 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4506 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1217,(R Z5288 u22 22),Z1217,Z1217⟩,⟨(R (R Z2316 u46 46) u61 61),Z6090,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3335,(R (R Z7762 u28 28) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4916 u14 14) u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u93 Z1580 93),Z5503,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z6582 u104 104),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3572⟩,⟨⟨(R u71 Z748 71),(R Z5027 u14 14),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1814 u100 100),(R Z5680 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2757,Z6893,Z2757,Z2757⟩,Z3824⟩⟩,⟨⟨⟨Z88,(R Z4246 u22 22),Z88,Z88⟩,⟨Z1056,(R (R Z5209 u22 22) u32 32),Z1056,Z1056⟩,⟨Z2131,Z5840,Z2131,Z2131⟩,⟨(R u57 Z3021 57),(R Z7463 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4590,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5308 u22 22),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 Z2384 126),(R Z6194 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3385⟩,⟨⟨(R u76 Z589 76),(R (R Z4936 u14 14) u22 22),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1637,(R Z5611 u32 32),Z1637,Z1637⟩,⟨Z2560,Z6757,Z2560,Z2560⟩,Z3645⟩,⟨⟨Z798,(R Z5044 u14 14),Z798,Z798⟩,⟨(R Z1894 u38 38),(R Z5701 u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6985,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4076 u14 14) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R (R Z5072 u22 22) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5773,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2860,(R Z7102 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4424 u32 32) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5246 u22 22) u32 32),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2226,Z5872,Z2226,Z2226⟩,⟨(R u116 Z3106 116),Z7581,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4666,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,Z5464,Z1384,Z1384⟩,⟨Z2430,Z6338,Z2430,Z2430⟩,Z3470⟩,⟨⟨Z683,(R (R Z4988 u14 14) u32 32),Z683,Z683⟩,⟨(R u65 Z1703 65),(R Z5636 u32 32),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2645 116),Z6832,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4118 u14 14),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,(R (R Z5134 u84 84) u100 100),Z922,Z922⟩,⟨(R u71 Z2018 71),Z5796,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7220,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4478 u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1172 71),(R Z5275 u22 22),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2247 44),Z6026,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7696 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z479 76),Z4719,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u93 Z1487 93),Z5489,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2451,Z6446,Z2451,Z2451⟩,Z3521⟩,⟨⟨(R u7 Z719 7),(R Z5015 u14 14),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,(R Z5668 u100 100),Z1765,Z1765⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6869 u104 104),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4205 u22 22) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z982,(R Z5174 u84 84),Z982,Z982⟩,⟨(R u57 Z2095 57),Z5820,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),(R Z7406 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4561,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1228,(R Z5292 u22 22),Z1228,Z1228⟩,⟨(R Z2321 u61 61),Z6110,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3353,(R Z7790 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z531,(R (R Z4922 u14 14) u22 22),Z531,Z531⟩,⟨Z1585,Z5508,Z1585,Z1585⟩,⟨(R u57 Z2512 57),(R Z6678 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3606⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u32 32),(R Z5032 u14 14),(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z779 u12 12) u14 14) u32 32)⟩,⟨Z1819,(R Z5686 u100 100),Z1819,Z1819⟩,⟨(R Z2766 u125 125),Z6898,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4319 u32 32),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1067 93),(R Z5215 u22 22),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5844,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),Z7494,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4602,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5312 u22 22),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6230,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3412⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4957 u14 14),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R Z1653 u94 94),(R Z5615 u32 32),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6774 u104 104),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3661⟩,⟨⟨(R u76 Z802 76),(R Z5049 u14 14),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u102 Z1900 102),(R Z5705 u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2826,(R Z7011 u104 104),Z2826,Z2826⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4091 u14 14),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z879 26),(R Z5100 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1977,Z5780,Z1977,Z1977⟩,⟨Z2865,(R Z7136 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4439 u32 32),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5252 u22 22) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2233,Z5966,Z2233,Z2233⟩,⟨(R u126 Z3207 126),(R Z7591 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4679,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,Z5470,Z1389,Z1389⟩,⟨Z2435,(R Z6362 u28 28),Z2435,Z2435⟩,Z3491⟩,⟨⟨Z693,(R (R Z4993 u14 14) u100 100),Z693,Z693⟩,⟨Z1720,(R Z5641 u32 32),Z1720,Z1720⟩,⟨(R u116 Z2649 116),(R Z6842 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4138 u32 32) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,(R Z5148 u84 84),Z942,Z942⟩,⟨(R u71 Z2023 71),Z5800,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z2917 116),(R Z7256 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4486 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1189,(R Z5279 u22 22),Z1189,Z1189⟩,⟨(R u44 Z2254 44),Z6042,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3317,(R (R Z7736 u28 28) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z493,(R (R Z4906 u14 14) u84 84),Z493,Z493⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5493,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u44 Z2459 44),Z6498,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3546⟩,⟨⟨(R u7 Z725 7),(R Z5019 u14 14),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1787,(R Z5672 u100 100),Z1787,Z1787⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6885,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4215 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R Z5182 u84 84),Z1023,Z1023⟩,⟨(R u121 Z2115 121),Z5828,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2963 121),(R Z7418 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4567,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1232,(R Z5296 u22 22),Z1232,Z1232⟩,⟨Z2336,(R Z6130 u28 28),Z2336,Z2336⟩,⟨Z3372,(R Z7824 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4928 u14 14) u22 22),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u93 Z1590 93),(R (R Z5592 u32 32) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2541 121),Z6723,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3613⟩,⟨⟨(R u76 Z785 76),(R Z5036 u14 14),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1825,(R Z5690 u100 100),Z1825,Z1825⟩,⟨(R Z2771 u125 125),Z6920,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4335,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1106,(R Z5219 u22 22),Z1106,Z1106⟩,⟨(R Z2183 u108 108),Z5848,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u121 Z3045 121),(R Z7522 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4615,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1364 u28 28),(R Z5436 u32 32),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2402,Z6246,Z2402,Z2402⟩,Z3424⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4962 u14 14),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5620 u32 32),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2599 116),Z6798,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3689⟩,⟨⟨Z811,(R Z5054 u14 14),Z811,Z811⟩,⟨Z1911,Z5755,Z1911,Z1911⟩,⟨Z2836,Z7061,Z2836,Z2836⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4099 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z909,(R (R Z5120 u32 32) u84 84),Z909,Z909⟩,⟨(R u7 Z1987 7),Z5784,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2872,(R Z7147 u104 104),Z2872,Z2872⟩⟩,⟨⟨(R (R (R Z271 u14 14) u22 22) u38 38),(R Z4447 u32 32),(R (R (R Z271 u14 14) u22 22) u38 38),(R (R (R Z271 u14 14) u22 22) u38 38)⟩,⟨(R u7 Z1149 7),(R (R Z5256 u22 22) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2237 u108 108),Z5982,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7607 u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4695,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,Z5475,Z1393,Z1393⟩,⟨Z2440,Z6378,Z2440,Z2440⟩,Z3503⟩,⟨⟨(R Z703 u94 94),(R (R Z4997 u14 14) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u102 Z1743 102),(R Z5647 u32 32),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2658,Z6849,Z2658,Z2658⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4154 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R Z5156 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2053 u38 38),Z5807,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z2945 57),(R Z7284 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4494 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5283 u22 22),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z6062 u28 28),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3324,(R Z7747 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4912 u14 14) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1571,Z5499,Z1571,Z1571⟩,⟨Z2484,(R Z6546 u28 28),Z2484,Z2484⟩,Z3564⟩,⟨⟨(R u71 Z740 71),(R Z5023 u14 14),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1791,(R Z5676 u100 100),Z1791,Z1791⟩,⟨(R (R Z2741 u54 54) u61 61),Z6889,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4235 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1050,(R Z5187 u84 84),Z1050,Z1050⟩,⟨(R u121 Z2123 121),Z5835,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7448 u28 28) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4582,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5303 u22 22),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2346 u125 125),Z6174,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3378,(R Z7847 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4932 u14 14) u22 22),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u93 Z1595 93),(R (R Z5597 u32 32) u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2548 121),Z6741,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3635⟩,⟨⟨(R u76 Z791 76),(R Z5040 u14 14),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u44 Z1833 44),(R Z5697 u100 100),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u126 Z2807 126),(R Z6941 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3854⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4352,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1121,(R (R Z5237 u22 22) u32 32),Z1121,Z1121⟩,⟨(R Z2188 u108 108),Z5852,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u121 Z3055 121),(R Z7528 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4635,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1372,(R Z5444 u100 100),Z1372,Z1372⟩,⟨Z2411,Z6270,Z2411,Z2411⟩,Z3430⟩,⟨⟨(R u93 Z631 93),(R (R (R Z4979 u14 14) u32 32) u100 100),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u1 Z1672 1),(R Z5625 u32 32),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z6810,Z2632,Z2632⟩,Z3694⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5060 u22 22) u32 32) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1956 102),Z5765,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2851,Z7082,Z2851,Z2851⟩,(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4070 u14 14) u32 32),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R (R Z5068 u22 22) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1969 102),Z5770,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2856,Z7092,Z2856,Z2856⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4367,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u94 94),(R (R Z5243 u22 22) u32 32),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2202,Z5868,Z2202,Z2202⟩,⟨(R u121 Z3060 121),(R Z7558 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4655,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1377,(R Z5451 u100 100),Z1377,Z1377⟩,⟨Z2427,(R Z6310 u28 28),Z2427,Z2427⟩,Z3447⟩,⟨⟨Z679,(R (R Z4985 u14 14) u32 32),Z679,Z679⟩,⟨(R u65 Z1698 65),(R Z5631 u32 32),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2642 116),Z6822,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4114 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z915 u90 90),(R (R Z5129 u84 84) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1996 7),Z5791,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2877,Z7195,Z2877,Z2877⟩⟩,⟨⟨Z290,(R Z4467 u32 32),Z290,Z290⟩,⟨(R u71 Z1167 71),(R Z5271 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2243 44),Z6006,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3256,(R Z7690 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u76 Z470 76),Z4707,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5480,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2448,(R Z6410 u28 28),Z2448,Z2448⟩,Z3515⟩,⟨⟨(R u7 Z713 7),(R Z5012 u14 14),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u102 Z1757 102),(R Z5665 u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 Z2697 116),(R Z6864 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4183 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,(R Z5164 u84 84),Z971,Z971⟩,⟨(R u57 Z2086 57),Z5817,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2952 121),Z7403,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4508 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,(R Z5289 u22 22),Z1222,Z1222⟩,⟨(R (R Z2318 u46 46) u61 61),Z6098,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3339,Z7769,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4918 u14 14) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u93 Z1581 93),Z5504,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z6602,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,Z3575⟩,⟨⟨(R u71 Z749 71),(R Z5029 u14 14),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1815 u100 100),(R Z5681 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2758,Z6894,Z2758,Z2758⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4247 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1058 93),(R (R Z5210 u22 22) u100 100),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2136,Z5841,Z2136,Z2136⟩,⟨(R u57 Z3022 57),Z7465,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4594,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5309 u22 22),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u126 Z2386 126),Z6198,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3386⟩,⟨⟨(R u76 Z593 76),(R (R Z4953 u14 14) u32 32),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1638,(R Z5612 u32 32),Z1638,Z1638⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6759 u104 104),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3647⟩,⟨⟨Z799,(R Z5045 u14 14),Z799,Z799⟩,⟨Z1897,(R Z5702 u100 100),Z1897,Z1897⟩,⟨(R u126 Z2816 126),(R (R Z6996 u28 28) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4082 u14 14),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R Z5092 u84 84),Z859,Z859⟩,⟨(R (R u102 Z1974 102) u104 104),Z5774,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2862,Z7104,Z2862,Z2862⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4431 u32 32),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5248 u22 22) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2228,Z5954,Z2228,Z2228⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7588 u28 28),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4667,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,Z5466,Z1386,Z1386⟩,⟨Z2432,Z6350,Z2432,Z2432⟩,Z3471⟩,⟨⟨Z685,(R (R Z4989 u14 14) u32 32),Z685,Z685⟩,⟨(R u65 Z1704 65),(R Z5637 u32 32),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2646 116),(R Z6834 u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4119 u14 14),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,(R (R Z5135 u84 84) u100 100),Z926,Z926⟩,⟨(R u71 Z2019 71),Z5797,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7222 u104 104),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z294,(R Z4479 u100 100),Z294,Z294⟩,⟨(R u71 Z1174 71),(R Z5276 u22 22),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2248 44),Z6030,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7707 u104 104),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z481 76),Z4723,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u93 Z1490 93),Z5490,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2452,(R Z6454 u28 28),Z2452,Z2452⟩,Z3524⟩,⟨⟨(R u7 Z720 7),(R Z5016 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1766,(R Z5669 u100 100),Z1766,Z1766⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z6875 u104 104),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4206 u22 22) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5176 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2100 57),Z5821,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2957 121),Z7408,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4562,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),(R Z5293 u22 22),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2325,Z6114,Z2325,Z2325⟩,⟨Z3355,(R Z7798 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z535,(R (R (R Z4924 u14 14) u22 22) u32 32),Z535,Z535⟩,⟨Z1586,(R (R Z5588 u32 32) u100 100),Z1586,Z1586⟩,⟨(R u57 Z2518 57),(R Z6686 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3609⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z5033 u14 14),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u44 Z1820 44),(R Z5687 u100 100),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2767 u125 125),Z6900,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4322 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1072,(R Z5216 u22 22),Z1072,Z1072⟩,⟨Z2167,Z5845,Z2167,Z2167⟩,⟨(R u57 Z3032 57),(R Z7512 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4603,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,(R (R Z5431 u32 32) u100 100),Z1341,Z1341⟩,⟨(R u126 Z2393 126),Z6234,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3413⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z4958 u14 14),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5616 u32 32),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2589 116),Z6786,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3663⟩,⟨⟨(R u76 Z803 76),(R Z5050 u14 14),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u102 Z1902 102),(R Z5706 u100 100),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2827,(R Z7017 u104 104),Z2827,Z2827⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4092 u14 14),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 Z884 26),(R (R (R Z5115 u32 32) u84 84) u100 100),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u7 Z1981 7),Z5781,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2866,Z7138,Z2866,Z2866⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4442 u32 32),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u7 Z1145 7),(R (R Z5253 u22 22) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2234,Z5970,Z2234,Z2234⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z7592 u28 28) u104 104),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4683,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,Z5471,Z1390,Z1390⟩,⟨Z2437,Z6366,Z2437,Z2437⟩,Z3495⟩,⟨⟨(R Z699 u94 94),(R (R Z4994 u14 14) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1726,(R Z5642 u32 32),Z1726,Z1726⟩,⟨Z2651,(R (R Z6843 u28 28) u104 104),Z2651,Z2651⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4139 u32 32) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,(R Z5150 u84 84),Z943,Z943⟩,⟨(R Z2024 u104 104),Z5801,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2928 u104 104) u128 128),Z7265,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4487 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1201,(R Z5280 u22 22),Z1201,Z1201⟩,⟨(R u44 Z2256 44),Z6046,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3318,(R Z7740 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4908 u14 14) u32 32) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5494,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u44 Z2461 44),(R Z6534 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3547⟩,⟨⟨(R u71 Z733 71),(R Z5020 u14 14),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,(R Z5673 u100 100),Z1788,Z1788⟩,⟨Z2719,Z6886,Z2719,Z2719⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4220 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5183 u84 84),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u121 Z2117 121),Z5830,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7437,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4570,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1233 u84 84),(R Z5297 u22 22),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2342 u125 125),Z6134,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3373,(R Z7826 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4929 u14 14) u22 22),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u93 Z1591 93),(R (R Z5594 u32 32) u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2542 121),Z6724,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩,⟨⟨Z787,(R Z5037 u14 14),Z787,Z787⟩,⟨(R u44 Z1827 44),(R Z5691 u100 100),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u126 Z2800 126),(R Z6927 u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3837⟩⟩,⟨⟨⟨Z141,Z4339,Z141,Z141⟩,⟨Z1108,(R Z5220 u22 22),Z1108,Z1108⟩,⟨(R Z2185 u108 108),Z5849,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u121 Z3046 121),(R Z7523 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4618,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1365 u28 28),(R Z5437 u32 32),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2404,(R Z6254 u28 28),Z2404,Z2404⟩,Z3425⟩,⟨⟨(R Z625 u29 29),(R Z4963 u14 14),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1659,(R Z5621 u32 32),Z1659,Z1659⟩,⟨(R u116 Z2602 116),Z6799,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3690⟩,⟨⟨(R u1 Z814 1),(R Z5055 u14 14),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1914,Z5759,Z1914,Z1914⟩,⟨Z2847,(R Z7063 u104 104),Z2847,Z2847⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4103 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5121 u32 32) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z5785,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2873,(R Z7153 u104 104),Z2873,Z2873⟩⟩,⟨⟨(R u102 Z286 102),(R Z4451 u32 32),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u71 Z1158 71),(R (R Z5257 u22 22) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2238 u108 108),(R Z5990 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7613 u104 104),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z436,Z4698,Z436,Z436⟩,⟨(R u76 Z1426 76),Z5476,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2441,(R Z6382 u104 104),Z2441,Z2441⟩,Z3505⟩,⟨⟨(R Z704 u94 94),(R (R Z4998 u14 14) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u102 Z1744 102),(R Z5648 u32 32),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2659,(R Z6851 u104 104),Z2659,Z2659⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4162 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z5158 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2054 u38 38),Z5808,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u57 Z2946 57),(R Z7286 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4495 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1207 u32 32),(R Z5284 u22 22),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2295,Z6070,Z2295,Z2295⟩,⟨Z3326,(R (R Z7749 u28 28) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z519,(R (R Z4913 u14 14) u84 84),Z519,Z519⟩,⟨(R (R Z1574 u29 29) u32 32),Z5500,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R Z6550 u28 28) u104 104),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3568⟩,⟨⟨(R u71 Z742 71),(R Z5024 u14 14),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1805,(R Z5677 u100 100),Z1805,Z1805⟩,⟨(R (R Z2743 u54 54) u61 61),Z6890,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4238 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1051 93),(R Z5189 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2125 121),Z5836,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3018,Z7454,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z333 71),Z4583,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5304 u22 22),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u126 Z2377 126),Z6178,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3380⟩,⟨⟨(R u76 Z583 76),(R (R Z4933 u14 14) u22 22),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1597,(R Z5608 u32 32),Z1597,Z1597⟩,⟨(R u121 Z2550 121),(R Z6743 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3641⟩,⟨⟨(R u76 Z795 76),(R Z5041 u14 14),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u44 Z1836 44),(R Z5698 u100 100),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u126 Z2809 126),(R Z6961 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3858⟩⟩,⟨⟨⟨Z164,Z4355,Z164,Z164⟩,⟨(R Z1123 u94 94),(R (R Z5238 u22 22) u32 32),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2189,Z5855,Z2189,Z2189⟩,⟨(R u121 Z3056 121),(R Z7530 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4643,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1373,(R Z5445 u100 100),Z1373,Z1373⟩,⟨Z2413,Z6294,Z2413,Z2413⟩,Z3441⟩,⟨⟨(R u93 Z635 93),(R (R Z4981 u14 14) u32 32),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1689 65),(R Z5626 u32 32),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2634 u52 52),Z6811,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3696⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5061 u22 22) u84 84) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1957 102),Z5766,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2852,Z7084,Z2852,Z2852⟩,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4071 u14 14) u32 32),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R (R Z5070 u22 22) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5771,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2858,(R Z7097 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4421 u32 32) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R (R Z5244 u22 22) u32 32),Z1129,Z1129⟩,⟨Z2204,Z5869,Z2204,Z2204⟩,⟨Z3071,(R Z7568 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),Z4656,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,(R Z5452 u100 100),Z1379,Z1379⟩,⟨Z2428,Z6314,Z2428,Z2428⟩,Z3449⟩,⟨⟨Z680,(R (R Z4986 u14 14) u32 32),Z680,Z680⟩,⟨(R u65 Z1700 65),(R Z5632 u32 32),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2643 116),(R Z6829 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4115 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5131 u84 84) u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),Z5792,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2878,(R Z7197 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u102 Z291 102),(R Z4474 u100 100),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u71 Z1169 71),(R Z5272 u22 22),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2244 44),(R Z6010 u104 104),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3257,(R Z7691 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z473,Z4711,Z473,Z473⟩,⟨(R u93 Z1484 93),Z5486,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2449,Z6422,Z2449,Z2449⟩,Z3517⟩,⟨⟨(R u7 Z714 7),(R Z5013 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1758,(R Z5666 u100 100),Z1758,Z1758⟩,⟨(R u116 Z2703 116),Z6866,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4187 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z973,(R Z5172 u84 84),Z973,Z973⟩,⟨(R u57 Z2089 57),Z5818,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2953 121),Z7404,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4510 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1223,(R Z5290 u22 22),Z1223,Z1223⟩,⟨(R (R Z2319 u46 46) u61 61),Z6102,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3351,(R Z7771 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4919 u14 14) u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u93 Z1582 93),Z5505,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2507,(R Z6610 u104 104),Z2507,Z2507⟩,Z3577⟩,⟨⟨(R u71 Z751 71),(R Z5030 u14 14),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1816 u100 100),(R Z5683 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2761,Z6895,Z2761,Z2761⟩,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4248 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1060 93),(R Z5212 u22 22),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u44 Z2140 44),Z5842,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u57 Z3029 57),(R Z7469 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4596,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5310 u22 22),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6202,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3388⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R Z4954 u14 14) u100 100),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1640,(R Z5613 u32 32),Z1640,Z1640⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6761,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3649⟩,⟨⟨Z800,(R Z5046 u14 14),Z800,Z800⟩,⟨(R u102 Z1898 102),(R Z5703 u100 100),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7002,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4083 u14 14),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R Z5093 u84 84),Z864,Z864⟩,⟨(R u102 Z1975 102),Z5777,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2863,(R Z7123 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4434 u32 32),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5249 u22 22) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2230,Z5958,Z2230,Z2230⟩,⟨(R u126 Z3204 126),(R Z7589 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4670,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1387,Z5467,Z1387,Z1387⟩,⟨Z2433,Z6354,Z2433,Z2433⟩,Z3472⟩,⟨⟨Z687,(R (R Z4990 u14 14) u32 32),Z687,Z687⟩,⟨Z1706,(R Z5639 u32 32),Z1706,Z1706⟩,⟨(R u116 Z2647 116),(R Z6840 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4123 u22 22) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,(R (R Z5136 u84 84) u100 100),Z938,Z938⟩,⟨(R u71 Z2021 71),Z5798,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z2905 116),(R (R Z7252 u28 28) u104 104),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4480 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1175 71),(R Z5277 u22 22),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2250 44),Z6034,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7713 u104 104),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z484,Z4731,Z484,Z484⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5491,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2453,(R Z6474 u104 104),Z2453,Z2453⟩,Z3525⟩,⟨⟨(R u7 Z722 7),(R Z5017 u14 14),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1771,(R Z5670 u100 100),Z1771,Z1771⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z6877 u104 104),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4207 u22 22) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5179 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u57 Z2102 57),Z5822,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2961 121),(R Z7413 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4563,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1230 u84 84),(R Z5294 u22 22),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2332,Z6118,Z2332,Z2332⟩,⟨Z3357,(R Z7803 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z545,(R (R (R Z4925 u14 14) u22 22) u100 100),Z545,Z545⟩,⟨Z1588,(R (R Z5589 u32 32) u100 100),Z1588,Z1588⟩,⟨(R u121 Z2535 121),Z6706,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3610⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5034 u14 14),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1822,(R Z5688 u100 100),Z1822,Z1822⟩,⟨(R Z2769 u125 125),Z6910,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4330,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R Z5217 u22 22),Z1103,Z1103⟩,⟨Z2171,Z5846,Z2171,Z2171⟩,⟨(R u57 Z3033 57),Z7515,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4607,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,(R Z5433 u32 32),Z1358,Z1358⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6238,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3415⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z4959 u14 14),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5618 u32 32),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2590 116),(R Z6788 u104 104),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3665⟩,⟨⟨Z804,(R Z5052 u14 14),Z804,Z804⟩,⟨(R u102 Z1903 102),(R Z5707 u100 100),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2830,Z7046,Z2830,Z2830⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4094 u14 14),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z887 u22 22),(R (R Z5117 u32 32) u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u7 Z1984 7),Z5782,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2868,(R Z7140 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4443 u32 32),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1146 7),(R (R Z5254 u22 22) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2235,Z5974,Z2235,Z2235⟩,⟨Z3211,(R Z7594 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z428 65),Z4687,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,Z5472,Z1391,Z1391⟩,⟨Z2438,Z6370,Z2438,Z2438⟩,Z3498⟩,⟨⟨(R Z701 u94 94),(R (R Z4995 u14 14) u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1734 u38 38),(R Z5644 u32 32),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2655,(R Z6845 u28 28),Z2655,Z2655⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4142 u84 84) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z954,(R Z5152 u84 84),Z954,Z954⟩,⟨Z2047,Z5802,Z2047,Z2047⟩,⟨(R u57 Z2939 57),(R Z7267 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4488 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5281 u22 22),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u44 Z2259 44),Z6050,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3321,(R Z7741 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4909 u14 14) u84 84) u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5496,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2463,(R Z6538 u28 28),Z2463,Z2463⟩,Z3550⟩,⟨⟨(R u71 Z736 71),(R Z5021 u14 14),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1789,(R Z5674 u100 100),Z1789,Z1789⟩,⟨Z2735,Z6887,Z2735,Z2735⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4223 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1047 u22 22) u29 29),(R Z5184 u84 84),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨(R u121 Z2119 121),Z5831,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7439 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4571,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1234 u84 84),(R Z5301 u22 22),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2344 u125 125),(R Z6150 u104 104),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3375,Z7831,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4930 u14 14) u22 22),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u93 Z1592 93),(R (R Z5595 u32 32) u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 Z2544 121),Z6730,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3632⟩,⟨⟨Z788,(R Z5038 u14 14),Z788,Z788⟩,⟨(R u44 Z1829 44),(R Z5692 u100 100),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u126 Z2803 126),Z6931,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3839⟩⟩,⟨⟨⟨Z160,Z4342,Z160,Z160⟩,⟨Z1114,(R Z5221 u22 22),Z1114,Z1114⟩,⟨(R Z2186 u108 108),Z5850,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u121 Z3047 121),(R Z7524 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4627,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1369,(R Z5439 u32 32),Z1369,Z1369⟩,⟨Z2407,Z6258,Z2407,Z2407⟩,Z3427⟩,⟨⟨(R u93 Z628 93),(R Z4964 u14 14),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u1 Z1663 1),(R Z5623 u32 32),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,(R Z6801 u104 104),Z2611,Z2611⟩,Z3691⟩,⟨⟨(R u1 Z817 1),(R Z5056 u14 14),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1923,Z5760,Z1923,Z1923⟩,⟨Z2848,(R Z7077 u104 104),Z2848,Z2848⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4107 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5124 u32 32) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z5786,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2874,(R Z7158 u104 104),Z2874,Z2874⟩⟩,⟨⟨Z287,(R Z4455 u32 32),Z287,Z287⟩,⟨(R u71 Z1161 71),(R Z5268 u22 22),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2239 u108 108),Z5994,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7624 u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z440,Z4699,Z440,Z440⟩,⟨Z1427,Z5477,Z1427,Z1427⟩,⟨Z2443,Z6390,Z2443,Z2443⟩,Z3506⟩,⟨⟨Z705,(R (R Z4999 u14 14) u100 100),Z705,Z705⟩,⟨Z1746,(R Z5651 u32 32),Z1746,Z1746⟩,⟨Z2665,Z6856,Z2665,Z2665⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4170 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R Z5159 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2055,Z5809,Z2055,Z2055⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7293,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4500 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1210,(R Z5285 u22 22),Z1210,Z1210⟩,⟨Z2306,Z6074,Z2306,Z2306⟩,⟨Z3328,(R Z7751 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4914 u14 14) u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1577 u29 29) u32 32),Z5501,(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6558 u28 28),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3569⟩,⟨⟨(R u71 Z745 71),(R Z5025 u14 14),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1808,(R Z5678 u100 100),Z1808,Z1808⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6891 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4239 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1053,(R Z5190 u84 84),Z1053,Z1053⟩,⟨(R u121 Z2126 121),Z5837,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3019 57),(R Z7456 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z334,Z4586,Z334,Z334⟩,⟨(R u121 Z1276 121),(R Z5305 u22 22),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2380 126),Z6182,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3382⟩,⟨⟨(R u76 Z584 76),(R (R Z4934 u14 14) u22 22),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1598,(R Z5609 u32 32),Z1598,Z1598⟩,⟨(R u121 Z2551 121),Z6745,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3642⟩,⟨⟨(R u76 Z796 76),(R Z5042 u14 14),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1871,(R Z5699 u100 100),Z1871,Z1871⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6966 u104 104),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3859⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4358,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1124 u94 94),(R (R Z5239 u22 22) u32 32),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u44 Z2194 44),Z5864,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u121 Z3057 121),(R Z7541 u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4646,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1374,(R Z5447 u100 100),Z1374,Z1374⟩,⟨Z2417,Z6298,Z2417,Z2417⟩,Z3443⟩,⟨⟨(R u93 Z641 93),(R (R Z4982 u14 14) u32 32),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1692 65),(R Z5628 u32 32),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u52 52),(R Z6813 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3708⟩,⟨⟨(R u65 Z845 65),(R (R Z5063 u22 22) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1959 102),Z5767,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2853,(R Z7085 u28 28),Z2853,Z2853⟩,(R (R Z4050 u14 14) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4074 u14 14) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R Z5071 u22 22) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5772,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2859,Z7100,Z2859,Z2859⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4422 u32 32) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5245 u22 22) u32 32),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,Z5871,Z2207,Z2207⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7578 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4659,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,(R Z5453 u100 100),Z1381,Z1381⟩,⟨Z2429,(R Z6330 u104 104),Z2429,Z2429⟩,Z3469⟩,⟨⟨Z682,(R (R Z4987 u14 14) u32 32),Z682,Z682⟩,⟨(R u65 Z1701 65),(R Z5634 u32 32),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2644 116),Z6831,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4116 u14 14),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R (R Z5133 u84 84) u100 100),Z917,Z917⟩,⟨(R u71 Z2016 71),Z5795,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2888,(R Z7217 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u102 Z292 102),(R Z4477 u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1171 71),(R Z5273 u22 22),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2245 44),Z6018,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7692 u28 28) u104 104),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z477 76),Z4715,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u93 Z1485 93),Z5488,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2450,(R Z6430 u104 104),Z2450,Z2450⟩,Z3519⟩,⟨⟨(R u7 Z716 7),(R Z5014 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1762 u100 100),(R Z5667 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6868,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4203 u22 22) u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z976,(R Z5173 u84 84),Z976,Z976⟩,⟨(R u57 Z2093 57),Z5819,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2955 121),Z7405,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4554,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1224,(R Z5291 u22 22),Z1224,Z1224⟩,⟨(R (R Z2320 u46 46) u61 61),Z6106,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3352,(R Z7777 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4920 u14 14) u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u93 Z1583 93),Z5507,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u57 Z2509 57),(R Z6634 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3579⟩,⟨⟨Z758,(R Z5031 u14 14),Z758,Z758⟩,⟨Z1817,(R Z5685 u100 100),Z1817,Z1817⟩,⟨Z2764,(R Z6896 u104 104),Z2764,Z2764⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4251 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1064 93),(R Z5213 u22 22),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u44 Z2151 44),Z5843,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u57 Z3030 57),(R Z7491 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4599,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5311 u22 22),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R u126 Z2390 126),(R Z6214 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3390⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4956 u14 14),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1649,(R Z5614 u32 32),Z1649,Z1649⟩,⟨(R (R Z2585 u54 54) u58 58),Z6772,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3651⟩,⟨⟨(R u76 Z801 76),(R Z5048 u14 14),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u102 Z1899 102),(R Z5704 u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2825,(R Z7004 u104 104),Z2825,Z2825⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4086 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z873 26),(R Z5095 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5779,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2864,(R Z7134 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4435 u32 32),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5251 u22 22) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2232,Z5962,Z2232,Z2232⟩,⟨(R u126 Z3205 126),(R Z7590 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4675,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,Z5469,Z1388,Z1388⟩,⟨Z2434,Z6358,Z2434,Z2434⟩,Z3475⟩,⟨⟨Z689,(R (R Z4992 u14 14) u100 100),Z689,Z689⟩,⟨Z1712,(R Z5640 u32 32),Z1712,Z1712⟩,⟨(R u116 Z2648 116),(R Z6841 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4131 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R (R Z5137 u84 84) u100 100),Z940,Z940⟩,⟨(R u71 Z2022 71),Z5799,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z2911 116),(R Z7254 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4485 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,(R Z5278 u22 22),Z1182,Z1182⟩,⟨(R u44 Z2253 44),Z6038,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3263 u125 125),(R Z7724 u104 104),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4904 u14 14) u22 22) u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5492,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2454,Z6490,Z2454,Z2454⟩,Z3545⟩,⟨⟨(R u7 Z723 7),(R Z5018 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1773,(R Z5671 u100 100),Z1773,Z1773⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6884,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4213 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5180 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2112 121),Z5827,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2962 121),Z7416,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4564,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1231 u84 84),(R Z5295 u22 22),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2334,Z6122,Z2334,Z2334⟩,⟨Z3359,(R Z7809 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4927 u14 14) u22 22),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1589,(R (R Z5591 u32 32) u100 100),Z1589,Z1589⟩,⟨(R u121 Z2538 121),Z6713,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3611⟩,⟨⟨(R (R (R Z784 u12 12) u14 14) u32 32),(R Z5035 u14 14),(R (R (R Z784 u12 12) u14 14) u32 32),(R (R (R Z784 u12 12) u14 14) u32 32)⟩,⟨(R u44 Z1823 44),(R Z5689 u100 100),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2770 u125 125),(R Z6912 u104 104),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4334,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R Z5218 u22 22),Z1105,Z1105⟩,⟨Z2180,Z5847,Z2180,Z2180⟩,⟨(R u57 Z3034 57),(R Z7517 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4614,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1363 u28 28),(R Z5434 u32 32),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,Z6242,Z2401,Z2401⟩,Z3422⟩,⟨⟨Z599,(R Z4960 u14 14),Z599,Z599⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5619 u32 32),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2598 116),(R Z6796 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3670⟩,⟨⟨Z808,(R Z5053 u14 14),Z808,Z808⟩,⟨(R u102 Z1905 102),Z5754,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2831,(R Z7048 u104 104),Z2831,Z2831⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4097 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z897,(R (R Z5119 u32 32) u84 84),Z897,Z897⟩,⟨(R u7 Z1986 7),Z5783,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2869,Z7145,Z2869,Z2869⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4445 u32 32),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u7 Z1148 7),(R (R Z5255 u22 22) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2236 u108 108),Z5978,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3231,(R Z7596 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z430 65),Z4691,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,Z5474,Z1392,Z1392⟩,⟨Z2439,Z6374,Z2439,Z2439⟩,Z3501⟩,⟨⟨(R Z702 u94 94),(R (R Z4996 u14 14) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1735 u38 38),(R Z5645 u32 32),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2656,(R Z6847 u28 28),Z2656,Z2656⟩,Z3756⟩⟩,⟨⟨⟨Z35,(R Z4150 u84 84),Z35,Z35⟩,⟨Z958,(R Z5155 u84 84),Z958,Z958⟩,⟨(R Z2052 u38 38),Z5806,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2940 57),(R Z7273 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4490 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1205 u22 22),(R Z5282 u22 22),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6054,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3323,(R (R Z7743 u28 28) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4911 u14 14) u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1553,Z5497,Z1553,Z1553⟩,⟨(R u44 Z2472 44),(R Z6542 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3563⟩,⟨⟨(R u71 Z739 71),(R Z5022 u14 14),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1790,(R Z5675 u100 100),Z1790,Z1790⟩,⟨(R (R Z2740 u54 54) u61 61),Z6888,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4231 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1049 u29 29),(R Z5185 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2121 121),Z5832,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7446 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4575,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R Z5302 u22 22),Z1235,Z1235⟩,⟨(R Z2345 u125 125),Z6166,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3376,(R Z7834 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4931 u14 14) u22 22),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u93 Z1594 93),(R (R Z5596 u32 32) u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2547 121),Z6734,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3633⟩,⟨⟨(R u76 Z790 76),(R Z5039 u14 14),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1831,(R Z5696 u100 100),Z1831,Z1831⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6939,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3840⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4347,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1115,(R (R (R Z5235 u22 22) u32 32) u100 100),Z1115,Z1115⟩,⟨Z2187,Z5851,Z2187,Z2187⟩,⟨(R u121 Z3048 121),(R (R Z7526 u28 28) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4631,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1370,(R Z5442 u32 32),Z1370,Z1370⟩,⟨Z2408,Z6262,Z2408,Z2408⟩,Z3428⟩,⟨⟨Z629,(R Z4965 u14 14),Z629,Z629⟩,⟨(R u1 Z1666 1),(R Z5624 u32 32),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R Z6808 u28 28),Z2613,Z2613⟩,Z3692⟩,⟨⟨(R u1 Z823 1),(R (R Z5058 u22 22) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1955 102),Z5764,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2850,Z7079,Z2850,Z2850⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4111 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R (R Z5126 u32 32) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1993 7),Z5788,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2875,(R Z7164 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R u102 Z288 102),(R Z4459 u32 32),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u71 Z1163 71),(R Z5269 u22 22),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2240 u108 108),Z5998,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7626 u104 104),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4703,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u76 Z1430 76),Z5478,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2444,Z6398,Z2444,Z2444⟩,Z3509⟩,⟨⟨(R u7 Z707 7),(R (R Z5000 u14 14) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u102 Z1755 102),(R Z5652 u32 32),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u116 Z2693 116),(R Z6858 u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4172 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),(R Z5160 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2056 u38 38),Z5810,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u121 Z2949 121),(R Z7322 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4505 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1212,(R Z5286 u22 22),Z1212,Z1212⟩,⟨Z2310,(R Z6082 u104 104),Z2310,Z2310⟩,⟨Z3333,(R (R Z7760 u28 28) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4915 u14 14) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1578 u32 32),Z5502,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6566 u28 28),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3570⟩,⟨⟨(R u71 Z746 71),(R Z5026 u14 14),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1813 u100 100),(R Z5679 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2745 u61 61),Z6892,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4243 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1054 93),(R Z5191 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2128 121),Z5838,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),Z7461,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4587,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),(R Z5306 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6186,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3384⟩,⟨⟨(R u76 Z586 76),(R (R Z4935 u14 14) u22 22),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1604,(R Z5610 u32 32),Z1604,Z1604⟩,⟨Z2556,Z6747,Z2556,Z2556⟩,Z3644⟩,⟨⟨(R u76 Z797 76),(R Z5043 u14 14),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1893 u38 38),(R Z5700 u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 Z2813 126),(R Z6982 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4360,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1126 u94 94),(R (R Z5240 u22 22) u32 32),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u44 Z2196 44),Z5865,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u121 Z3058 121),Z7543,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z386 u104 104),Z4647,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1375,(R Z5449 u100 100),Z1375,Z1375⟩,⟨Z2423,Z6302,Z2423,Z2423⟩,Z3445⟩,⟨⟨(R u93 Z644 93),(R (R Z4983 u14 14) u32 32),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1694 65),(R Z5629 u32 32),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2637 u52 52),Z6817,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3710⟩,⟨⟨(R u65 Z847 65),(R (R Z5064 u22 22) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1960 102),Z5768,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2854,Z7088,Z2854,Z2854⟩,(R (R Z4055 u14 14) u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33757 ok33757)
