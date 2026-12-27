import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s29188 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105561572507659) (lf 90117) (lf 90117)) (node (lf 99517413499013) (lf 8486529189186280128556) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455598217) (lf 1035947769519194202) (lf 114912455598217) (lf 114912455598217)) (node (lf 1720444884563640382) (lf 8191246185913173721150) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10537246853) (lf 8412526029114077249560) (lf 10537246853) (lf 10537246853)) (node (lf 1450033) (lf 963870381587251254) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 936823495189987336) (lf 52232641372183) (lf 52232641372183)) (lf 3211559)) (node (node (lf 118209782145171) (lf 1035911485635477528) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622839) (lf 1026930672914726970) (lf 16711622839) (lf 16711622839)) (node (lf 123710025113761) (lf 828752501456273430) (lf 123710025113761) (lf 123710025113761)) (lf 3490135)) (node (node (lf 1319063) (lf 8486484144393913319452) (lf 1319063) (lf 1319063)) (node (lf 15235342531) (lf 1035933475868033088) (lf 15235342531) (lf 15235342531)) (node (lf 69826572574799) (lf 1071944679627096096) (lf 69826572574799) (lf 69826572574799)) (lf 963856087935844363))) (node (node (node (lf 1597587) (lf 1035947767908483083) (lf 1597587) (lf 1597587)) (node (lf 11208532105) (lf 981883680853540916) (lf 11208532105) (lf 11208532105)) (node (lf 13960298692) (lf 1035953267077333092) (lf 13960298692) (lf 13960298692)) (node (lf 3318163) (lf 8781650087062056714310) (lf 3318163) (lf 3318163))) (node (node (lf 5436088337) (lf 900803493190123544) (lf 5436088337) (lf 5436088337)) (node (lf 3557187619) (lf 7896107283534492270646) (lf 3557187619) (lf 3557187619)) (node (lf 66526426882073) (lf 8781370831999322030092) (lf 66526426882073) (lf 66526426882073)) (lf 3211569)) (node (node (lf 10330573015638421438472) (lf 8855247889082935050268) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1414162721943142426) (lf 119855223881786) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859747) (lf 8191237156723686408214) (lf 1859747) (lf 1859747)) (lf 3539297)) (node (node (lf 53330676293657) (lf 9150666010240467468316) (lf 53330676293657) (lf 53330676293657)) (node (lf 13490495621) (lf 981894678385999944) (lf 13490495621) (lf 13490495621)) (node (lf 140753663541456) (lf 936849888703545382) (lf 140753663541456) (lf 140753663541456)) (lf 1035922479140667403))) (node (node (node (lf 13221568645) (lf 1117019159478976523) (lf 13221568645) (lf 13221568645)) (node (lf 10994466657705893576714) (lf 8486403092794760036404) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12396644407632502259728) (lf 6051207670890045292552) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3162383)) (node (node (lf 29139004465171) (lf 864774699795087384) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740181) (lf 8412697182392592056374) (lf 101716973740181) (lf 101716973740181)) (node (lf 122060489244874) (lf 909828289194442764) (lf 122060489244874) (lf 122060489244874)) (lf 3473723)) (node (node (lf 10404369013426299748362) (lf 963856087936090140) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 11732417495893935570990) (lf 7896107289032050409536) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 131407143526567) (lf 792718202718519322) (lf 131407143526567) (lf 131407143526567)) (lf 3375481)) (node (node (lf 123708011454617) (lf 900814488306401324) (lf 123708011454617) (lf 123708011454617)) (node (lf 127008023060679) (lf 8265123247394833252438) (lf 127008023060679) (lf 127008023060679)) (node (lf 1728691) (lf 855777393594843178) (lf 1728691) (lf 1728691)) (lf 98964502642699))) (node (node (node (lf 79791760533807327459983364) (lf 7084324427007554584600) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390243469) (lf 981883683269722164) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 792708307113869320) (lf 14698602707) (lf 14698602707)) (lf 3408153)) (node (node (lf 99516339626117) (lf 8265123213309972791320) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437512780695877238806) (lf 1035927978309894198) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025195735) (lf 693635712381304852) (lf 123710025195735) (lf 123710025195735)) (lf 3227973)) (node (node (lf 10477894764999764770828) (lf 7896107269240841109532) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 141300197630113) (lf 8412697187890150195264) (lf 141300197630113) (lf 141300197630113)) (node (lf 7584145481) (lf 7674638256163890004000) (lf 7584145481) (lf 7584145481)) (lf 819738698689216523)) (node (node (lf 1351717) (lf 8855337969871575646252) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 9150621006130030886998) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781975) (lf 891820490707484740) (lf 16577781975) (lf 16577781975)) (lf 123151745237003)))) (node (node (node (node (lf 155655) (lf 1035937872303685643) (lf 155655) (lf 155655)) (node (lf 56628540137507) (lf 8855473077860397006892) (lf 56628540137507) (lf 56628540137507)) (node (lf 110514207752328) (lf 8486529217773582450784) (lf 110514207752328) (lf 110514207752328)) (node (lf 17249018081) (lf 8191291221909447508030) (lf 17249018081) (lf 17249018081))) (node (node (lf 139275) (lf 810731504266543128) (lf 139275) (lf 139275)) (node (lf 62126769446957) (lf 1035927976698921014) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976533143) (lf 828744804203675660) (lf 122609976533143) (lf 122609976533143)) (lf 3326247)) (node (node (lf 18143619768341) (lf 7379472334386467536924) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416622745) (lf 109959619084346) (lf 12416622745) (lf 12416622745)) (node (lf 140752589668512) (lf 7305658333195195957270) (lf 140752589668512) (lf 140752589668512)) (lf 3342681)) (node (node (lf 1564827) (lf 8412724189696705167388) (lf 1564827) (lf 1564827)) (node (lf 1459221259681833026) (lf 8043744296414825070664) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 13503521126143398363182) (lf 765702102512386084) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1080949679992307723))) (node (node (node (lf 872488965) (lf 1026943867054456839) (lf 872488965) (lf 872488965)) (node (lf 11879620745) (lf 1080962874132086836) (lf 11879620745) (lf 11879620745)) (node (lf 5436465227) (lf 9150666050922397696102) (lf 5436465227) (lf 5436465227)) (node (lf 3547567) (lf 8781650092559614853200) (lf 3547567) (lf 3547567))) (node (node (lf 1812111379) (lf 1026904284635545624) (lf 1812111379) (lf 1812111379)) (node (lf 3691405331) (lf 8486403093894271664182) (lf 3691405331) (lf 3691405331)) (node (lf 66526426767385) (lf 7305658327697637818380) (lf 66526426767385) (lf 66526426767385)) (lf 3391797)) (node (node (lf 88520954912905) (lf 7084369465202851627036) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953559197) (lf 1117015860944044090) (lf 12953559197) (lf 12953559197)) (node (lf 1603336999258325028) (lf 1071939182068957206) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3228009)) (node (node (lf 10625756967207516209176) (lf 8043591158634331406380) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1876165) (lf 9150593976835685220424) (lf 1876165) (lf 1876165)) (node (lf 140753663295664) (lf 7305766428382346068006) (lf 140753663295664) (lf 140753663295664)) (lf 819754091852234763))) (node (node (node (lf 11074183301) (lf 6346382606463792283672) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 8043744285419708792884) (lf 1417261) (lf 1417261)) (node (lf 16174948553) (lf 8191029983444245594120) (lf 16174948553) (lf 16174948553)) (lf 3293455)) (node (node (lf 86321931657363) (lf 8412616101106624823320) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973625493) (lf 981884782781349942) (lf 101716973625493) (lf 101716973625493)) (node (lf 794715) (lf 7674701295563557027852) (lf 794715) (lf 794715)) (lf 3211583)) (node (node (lf 14698111123) (lf 1035913683047759900) (lf 14698111123) (lf 14698111123)) (node (lf 12886466742) (lf 8486403099391829803072) (lf 12886466742) (lf 12886466742)) (node (lf 131407143297191) (lf 936849887898239002) (lf 131407143297191) (lf 131407143297191)) (lf 3506553)) (node (node (lf 2885984291) (lf 1035922479140782124) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575462789314) (lf 9150566962934502342742) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8121147495) (lf 936849889374634032) (lf 8121147495) (lf 8121147495)) (lf 981884780365135883))) (node (node (node (lf 13490004101) (lf 8412490000317058220056) (lf 13490004101) (lf 13490004101)) (node (lf 846771849111306380) (lf 9150593965840568942644) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569875) (lf 936849886690279432) (lf 14698569875) (lf 14698569875)) (lf 3244315)) (node (node (lf 6641530511650192507012) (lf 981868290106933272) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925142) (lf 900825483422728250) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269373654) (lf 7010501419716539875348) (lf 123160269373654) (lf 123160269373654)) (lf 3211591)) (node (node (lf 103914386186389) (lf 8486403079600620503068) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933595480224) (lf 981890280339488832) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121000009) (lf 891813892027105312) (lf 8121000009) (lf 8121000009)) (lf 900803493189845003)) (node (node (lf 10773348923200854310916) (lf 8486466138791496826924) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 1117010363788755030) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147481) (lf 108863999901766) (lf 8121147481) (lf 8121147481)) (lf 126450682773515)))) (node (node (node (node (lf 286739) (lf 1026938369496236043) (lf 286739) (lf 286739)) (node (lf 10847144912193109417990) (lf 1116987274044571692) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1486230763019452426) (lf 8855473106447699329120) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 17248821441) (lf 891820484265033796) (lf 17248821441) (lf 17248821441))) (node (node (lf 1140957193) (lf 8043600154838469885976) (lf 1140957193) (lf 1140957193)) (node (lf 12953460909) (lf 7896071254737473241142) (lf 12953460909) (lf 12953460909)) (node (lf 1108003719927611542) (lf 6493947545257412608012) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260715)) (node (node (lf 48930482233367) (lf 810733698726395932) (lf 48930482233367) (lf 48930482233367)) (node (lf 16711688377) (lf 1080981565829988410) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 909828289865531414) (lf 15504023779) (lf 15504023779)) (lf 3211615)) (node (node (lf 1827007) (lf 1008892086894460956) (lf 1827007) (lf 1827007)) (node (lf 13490495683) (lf 8855401035659521736776) (lf 13490495683) (lf 13490495683)) (node (lf 7584211025) (lf 855785095276511268) (lf 7584211025) (lf 7584211025)) (lf 810742494416699403))) (node (node (node (lf 1409392645) (lf 1117015860944044039) (lf 1409392645) (lf 1409392645)) (node (lf 101166882275492) (lf 8265006135112823734324) (lf 101166882275492) (lf 101166882275492)) (node (lf 5302214727) (lf 5534689829625983565832) (lf 5302214727) (lf 5302214727)) (lf 3227913)) (node (node (lf 10403094675) (lf 83571339903000) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 8043744286519220420662) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 7305676342096147333132) (lf 1794139) (lf 1794139)) (lf 3359031)) (node (node (lf 828750302635278484) (lf 8264961085922410414108) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 864795044384964764) (lf 1117018059967332410) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 125909249589412) (lf 828753601236353050) (lf 125909249589412) (lf 125909249589412)) (lf 3309935)) (node (node (lf 10805813401) (lf 7084369473998944649260) (lf 10805813401) (lf 10805813401)) (node (lf 1630279) (lf 9150611991234194735176) (lf 1630279) (lf 1630279)) (node (lf 811059) (lf 8781650069469870669862) (lf 811059) (lf 811059)) (lf 963869282075574283))) (node (node (node (lf 73735) (lf 8043483061248158040088) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 8855401024664405458996) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 7674566185375712411656) (lf 1728595) (lf 1728595)) (lf 3277077)) (node (node (lf 10537312403) (lf 900803496814116888) (lf 10537312403) (lf 10537312403)) (node (lf 828761849185206420) (lf 9150593966940080570422) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332690034775) (lf 891789697939456012) (lf 53332690034775) (lf 53332690034775)) (lf 3375425)) (node (node (lf 18143888236557) (lf 7379562406379015110684) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028256) (lf 8043744292016778559552) (lf 175926223028256) (lf 175926223028256)) (node (lf 1071983720075411622) (lf 8781559990880253329434) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3416479)) (node (node (lf 12013838499) (lf 8043645201829859950636) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 8855446079352376918102) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523800663) (lf 8191291214212866113584) (lf 8523800663) (lf 8523800663)) (lf 1035927976698888203))) (node (node (node (lf 221195) (lf 774702707247513624) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 9150611980239078457396) (lf 4228259887) (lf 4228259887)) (node (lf 14094467220) (lf 7674701293364533772296) (lf 14094467220) (lf 14094467220)) (lf 3440925)) (node (node (lf 10256777027746147745798) (lf 9150593950447406153752) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 106115288719541) (lf 1026926274868150330) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338081) (lf 7453340371076686266388) (lf 6510338081) (lf 6510338081)) (lf 3457353)) (node (node (lf 103914654638221) (lf 8043744272225569259548) (lf 103914654638221) (lf 103914654638221)) (node (lf 5033730115) (lf 9150593972437638709312) (lf 5033730115) (lf 5033730115)) (node (lf 15235375275) (lf 1071957877122252832) (lf 15235375275) (lf 15235375275)) (lf 1035911484024225803)) (node (node (lf 99517413499043) (lf 8265123224305089069100) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973352521) (lf 9150593986731289870426) (lf 5973352521) (lf 5973352521)) (node (lf 140754200477880) (lf 114361558040656) (lf 140754200477880) (lf 140754200477880)) (lf 900825483422728203)))) (node (node (node (node (lf 1204357) (lf 117656200593419) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 8412535051706494795828) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027415749) (lf 1080987064327864416) (lf 14027415749) (lf 14027415749)) (node (lf 3219847) (lf 936857580050448454) (lf 3219847) (lf 3219847))) (node (node (lf 2214731785) (lf 8855256894083166552088) (lf 2214731785) (lf 2214731785)) (node (lf 131954281685164) (lf 8486367065097252634678) (lf 131954281685164) (lf 131954281685164)) (node (lf 66526963769431) (lf 693631314334793740) (lf 66526963769431) (lf 66526963769431)) (lf 3391789)) (node (node (lf 48929945329673) (lf 8043591149838238384156) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638576050203) (lf 1026940568519524410) (lf 34638576050203) (lf 34638576050203)) (node (lf 1892579) (lf 1071957876451164182) (lf 1892579) (lf 1892579)) (lf 3375457)) (node (node (lf 53328528777241) (lf 1026906485403975708) (lf 53328528777241) (lf 53328528777241)) (node (lf 15369543875) (lf 8412697192288196706376) (lf 15369543875) (lf 15369543875)) (node (lf 141303419363537) (lf 855785095410728998) (lf 141303419363537) (lf 141303419363537)) (lf 963864884028997643))) (node (node (node (lf 4630683653) (lf 1080989262411497479) (lf 4630683653) (lf 4630683653)) (node (lf 101166882259080) (lf 7896107282434980642868) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449731143) (lf 7453151213295266594824) (lf 7449731143) (lf 7449731143)) (lf 3195149)) (node (node (lf 14161207443) (lf 8412580072309605793816) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856932) (lf 8855401025763917086774) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232909905947) (lf 7674638245168773726220) (lf 52232909905947) (lf 52232909905947)) (lf 3522871)) (node (node (lf 1269787) (lf 9150404801462079504412) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 126452293746746) (lf 69823350956087) (lf 69823350956087)) (node (lf 7449927719) (lf 7010528444612839030810) (lf 7449927719) (lf 7449927719)) (lf 3391859)) (node (node (lf 15101075617) (lf 8412535047308448284716) (lf 15101075617) (lf 15101075617)) (node (lf 98530627489893313900199942) (lf 1035937873914544200) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023635) (lf 936849888971980842) (lf 2023635) (lf 2023635)) (lf 1026919677798285323))) (node (node (node (lf 1122313) (lf 8855139800492854706200) (lf 1122313) (lf 1122313)) (node (lf 1351106279510409228) (lf 8412697181293080428596) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1761491) (lf 738665111585325064) (lf 1761491) (lf 1761491)) (lf 3227927)) (node (node (lf 10537345173) (lf 8486466127796380549144) (lf 10537345173) (lf 10537345173)) (node (lf 34638307581975) (lf 9150611981338590085174) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451415) (lf 8781650055176219508748) (lf 69825364451415) (lf 69825364451415)) (lf 3522881)) (node (node (lf 18143888187405) (lf 8486367050803601473564) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171377) (lf 8855401031261475225664) (lf 106115557171377) (lf 106115557171377)) (node (lf 7584145509) (lf 738678305724858400) (lf 7584145509) (lf 7584145509)) (lf 3441023)) (node (node (lf 15235080355) (lf 8043681230626878980140) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852103) (lf 8855464093750886432854) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986667575) (lf 936853188446388286) (lf 7986667575) (lf 7986667575)) (lf 109955995090955))) (node (node (node (lf 80999653353768227677749252) (lf 7379508360984463310872) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 1035926878798266420) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 882780299661443080) (lf 52232775721031) (lf 52232775721031)) (lf 3277089)) (node (node (lf 118207768879251) (lf 9150611964845915668504) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526455) (lf 105561572507706) (lf 12953526455) (lf 12953526455)) (node (lf 6510288929) (lf 828750302432985110) (lf 6510288929) (lf 6510288929)) (lf 3244369)) (node (node (lf 846764701413228684) (lf 8855401011470265925660) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14161584323) (lf 9150611986836148224064) (lf 14161584323) (lf 14161584323)) (node (lf 15168258218) (lf 8191210140623480274976) (lf 15168258218) (lf 15168258218)) (lf 774704900767711243)) (node (node (lf 15369347237) (lf 981879285223211052) (lf 15369347237) (lf 15369347237)) (node (lf 99135164195684672269221896) (lf 9150612001129799385178) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2105533) (lf 130854232637528) (lf 2105533) (lf 2105533)) (lf 1026926274868150283))))) (node (node (node (node (node (lf 155653) (lf 963880277192015879) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 8855464070661142249516) (lf 125905692565637) (lf 125905692565637)) (node (lf 114362699792580) (lf 9150666044325327929434) (lf 114362699792580) (lf 114362699792580)) (node (lf 1720444884563509310) (lf 8781541996272953114686) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 11610988677) (lf 8486313005409049673752) (lf 11610988677) (lf 11610988677)) (node (lf 35737416622125) (lf 981884780365168694) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038939215151174) (lf 8191291192222633558024) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227943)) (node (node (lf 14429905047) (lf 9150666008041444212760) (lf 14429905047) (lf 14429905047)) (node (lf 136901614297241) (lf 1035937872303685690) (lf 136901614297241) (lf 136901614297241)) (node (lf 141302345375905) (lf 738672808166719510) (lf 141302345375905) (lf 141302345375905)) (lf 3178841)) (node (node (lf 1564833) (lf 8855419025868775440412) (lf 1564833) (lf 1564833)) (node (lf 15235375299) (lf 9150666030031676768320) (lf 15235375299) (lf 15235375299)) (node (lf 69826572574767) (lf 828753601907441700) (lf 69826572574767) (lf 69826572574767)) (lf 981870486713761803))) (node (node (node (lf 1597603) (lf 1080983764853276683) (lf 1597603) (lf 1597603)) (node (lf 12416589991) (lf 1008905279020417076) (lf 12416589991) (lf 12416589991)) (node (lf 13960298636) (lf 9150666049822886068324) (lf 13960298636) (lf 13960298636)) (node (lf 3326211) (lf 8191291228506517274698) (lf 3326211) (lf 3326211))) (node (node (lf 5436219409) (lf 963853888912834584) (lf 5436219409) (lf 5436219409)) (node (lf 3557187603) (lf 8043681236124437119030) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769417) (lf 828752500785184780) (lf 66526963769417) (lf 66526963769417)) (lf 3244337)) (node (node (lf 88520954929301) (lf 9150395794262824747036) (lf 88520954929301) (lf 88520954929301)) (node (lf 11584834533905444192282) (lf 1026943867054456890) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1876069) (lf 891795195497594902) (lf 1876069) (lf 1876069)) (lf 3391845)) (node (node (lf 53330676293649) (lf 1080949680932519964) (lf 53330676293649) (lf 53330676293649)) (node (lf 15369576645) (lf 8412724213885960978504) (lf 15369576645) (lf 15369576645)) (node (lf 140753663541424) (lf 101166210547750) (lf 140753663541424) (lf 140753663541424)) (lf 1080958476085461003))) (node (node (node (lf 10000375941) (lf 126452293746699) (lf 10000375941) (lf 10000375941)) (node (lf 10994520702000933650442) (lf 8855337974269622157364) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12396716465226540187664) (lf 6493929528659879837704) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3211535)) (node (node (lf 29139004497941) (lf 7896107267041817853976) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996995733) (lf 8486484158687564480566) (lf 103915996995733) (lf 103915996995733)) (node (lf 122060489244826) (lf 936849886958714892) (lf 122060489244826) (lf 122060489244826)) (lf 3506491)) (node (node (lf 10537361555) (lf 981870486714007580) (lf 10537361555) (lf 10537361555)) (node (lf 11732696719620923899950) (lf 8043681241621995257920) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 127008828350631) (lf 8191147086930162090010) (lf 127008828350631) (lf 127008828350631)) (lf 3408249)) (node (node (lf 1008911880453062808) (lf 981879282807029804) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 127008023044291) (lf 8412697199984778100822) (lf 127008023044291) (lf 127008023044291)) (node (lf 135255098540210) (lf 8191210146121038413866) (lf 135255098540210) (lf 135255098540210)) (lf 100059450884107))) (node (node (node (lf 9740205138888510980100) (lf 7379472332187444281368) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915728511117) (lf 8412724202890844700724) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134467) (lf 855785093397463048) (lf 14430134467) (lf 14430134467)) (lf 3490073)) (node (node (lf 10537312389) (lf 8412697165899917639704) (lf 10537312389) (lf 10537312389)) (node (lf 11437512784544503480342) (lf 9150666024534118629430) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101321435) (lf 7010483405318030360596) (lf 15101321435) (lf 15101321435)) (lf 3260741)) (node (node (lf 88521223397525) (lf 8043681221830785957916) (lf 88521223397525) (lf 88521223397525)) (node (lf 7121298999747529801888) (lf 8486484164185122619456) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121016393) (lf 792721501253402656) (lf 8121016393) (lf 8121016393)) (lf 83566776221707)) (node (node (lf 55528894275619) (lf 9150485875051465343020) (lf 55528894275619) (lf 55528894275619)) (node (lf 4899528713) (lf 1035945570495938646) (lf 4899528713) (lf 4899528713)) (node (lf 16577781943) (lf 936856486981271620) (lf 16577781943) (lf 16577781943)) (lf 125351036928007)))) (node (node (node (node (lf 155659) (lf 1080973869248479239) (lf 155659) (lf 155659)) (node (lf 10846928735012479320070) (lf 9150620983040286703660) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114362699792520) (lf 8855464099248444571744) (lf 114362699792520) (lf 114362699792520)) (node (lf 17249018049) (lf 999903577189843006) (lf 17249018049) (lf 17249018049))) (node (node (lf 385035) (lf 819738698957897752) (lf 385035) (lf 385035)) (node (lf 11215908654132681342992) (lf 1080963973643714614) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108007568553951430) (lf 7453160222693544607756) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3162411)) (node (node (lf 13745439023113) (lf 8412490002516081475612) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622837) (lf 1008923970718318650) (lf 16711622837) (lf 16711622837)) (node (lf 1153045214564843680) (lf 792716003695263766) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3391835)) (node (node (lf 1826971) (lf 8486511165991677591580) (lf 1826971) (lf 1826971)) (node (lf 1459205866317692932) (lf 8265105225299742343240) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16175194343) (lf 828759099465662500) (lf 16175194343) (lf 16175194343)) (lf 1116978477548142599))) (node (node (node (lf 1409359877) (lf 1026943867054456843) (lf 1409359877) (lf 1409359877)) (node (lf 12416491657) (lf 98964502691892) (lf 12416491657) (lf 12416491657)) (node (lf 5436465223) (lf 1080990362862747750) (lf 5436465223) (lf 5436465223)) (lf 3383707)) (node (node (lf 1812127763) (lf 1035911484024504344) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 8855337975369133785142) (lf 12282405043) (lf 12282405043)) (node (lf 12691792317210438467608) (lf 7453232280287582666764) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3424565)) (node (node (lf 101715094446217) (lf 7379517370382741323804) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 123153758814266) (lf 12685058221) (lf 12685058221)) (node (lf 15369781444) (lf 7010483408616565243930) (lf 15369781444) (lf 15369781444)) (lf 3342697)) (node (node (lf 10625756967207516209168) (lf 8264952087519248678956) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1613957) (lf 1008916276150272072) (lf 1613957) (lf 1613957)) (node (lf 974947) (lf 8781505954281794551846) (lf 974947) (lf 974947)) (lf 98959939239947))) (node (node (node (lf 13221666949) (lf 6641530511643681980440) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 8265105214304626065460) (lf 26941055131685) (lf 26941055131685)) (node (lf 16175079633) (lf 6051252706886319079432) (lf 16175079633) (lf 16175079633)) (lf 3326223)) (node (node (lf 99516071190675) (lf 8486403077401597247512) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 8412724203990356328502) (lf 103915996881045) (lf 103915996881045)) (node (lf 745501) (lf 855760900920426508) (lf 745501) (lf 745501)) (lf 3277119)) (node (node (lf 119857237680274) (lf 1080949679992553500) (lf 119857237680274) (lf 119857237680274)) (node (lf 1581121) (lf 8855337980866691924032) (lf 1581121) (lf 1581121)) (node (lf 135805189808295) (lf 101165405241370) (lf 135805189808295) (lf 135805189808295)) (lf 3539321)) (node (node (lf 2886000675) (lf 1116987273641410604) (lf 2886000675) (lf 2886000675)) (node (lf 126458200129735) (lf 981902374967394390) (lf 126458200129735) (lf 126458200129735)) (node (lf 8121147479) (lf 101166881636400) (lf 8121147479) (lf 8121147479)) (lf 1008906378532012039))) (node (node (node (lf 13490135177) (lf 8486276976612030644248) (lf 13490135177) (lf 13490135177)) (node (lf 846773498580074636) (lf 1008905281033994292) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14161584277) (lf 101164197281800) (lf 14161584277) (lf 14161584277)) (lf 3277083)) (node (node (lf 1237015) (lf 8412724187497681911832) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 963875879145439290) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 828753600833699860) (lf 1843297) (lf 1843297)) (lf 3227975)) (node (node (lf 103914386186381) (lf 8855337961075482624028) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933327044768) (lf 8412724209487914467392) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121098313) (lf 936849888300892192) (lf 8121098313) (lf 8121098313)) (lf 981868287690473483)) (node (node (lf 11611185315) (lf 8855401020266358947884) (lf 11611185315) (lf 11611185315)) (node (lf 5973286981) (lf 8412724223781565628506) (lf 5973286981) (lf 5973286981)) (node (lf 206716307161176) (lf 999907981276201030) (lf 206716307161176) (lf 206716307161176)) (lf 131948912001035)))) (node (node (node (node (lf 548883) (lf 1035945568885194763) (lf 548883) (lf 548883)) (node (lf 12282290339) (lf 7379517383576880857140) (lf 12282290339) (lf 12282290339)) (node (lf 14698504387) (lf 9150621011627589025888) (lf 14698504387) (lf 14698504387)) (node (lf 1157561459784024256) (lf 936856480538820676) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 2214731789) (lf 8264961083723387158552) (lf 2214731789) (lf 2214731789)) (node (lf 16174686381) (lf 8043645207327418089526) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568553853078) (lf 7010456379322219577356) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3309867)) (node (node (lf 48929945346057) (lf 7084360458003596869660) (lf 48929945346057) (lf 48929945346057)) (node (lf 136902151184537) (lf 1117010363385823290) (lf 136902151184537) (lf 136902151184537)) (node (lf 1876195) (lf 936849887629803542) (lf 1876195) (lf 1876195)) (lf 3244383)) (node (node (lf 999903581619568790) (lf 8486529180390187106332) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 13490495683) (lf 9150548940839411433544) (lf 13490495683) (lf 13490495683)) (node (lf 7584210993) (lf 936849888569327652) (lf 7584210993) (lf 7584210993)) (lf 819749693805658123))) (node (node (node (lf 2483134469) (lf 1117015860944044043) (lf 2483134469) (lf 2483134469)) (node (lf 96768164659336) (lf 8412580087702768582708) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375989323) (lf 5682263782215928414216) (lf 6375989323) (lf 6375989323)) (lf 3260681)) (node (node (lf 12013707411) (lf 7379562404179991855128) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 8265105215404137693238) (lf 12282388627) (lf 12282388627)) (node (lf 6376087635) (lf 765688908372852748) (lf 6376087635) (lf 6376087635)) (lf 3408183)) (node (node (lf 828746454143238280) (lf 8412535038512355262492) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564735) (lf 125352782102586) (lf 1564735) (lf 1564735)) (node (lf 15369535652) (lf 7305658335394219212826) (lf 15369535652) (lf 15369535652)) (lf 3342703)) (node (node (lf 12953329821) (lf 7379517379178834346028) (lf 12953329821) (lf 12953329821)) (node (lf 47833655337027) (lf 1026930674659786824) (lf 47833655337027) (lf 47833655337027)) (node (lf 679987) (lf 828759099868315690) (lf 679987) (lf 679987)) (lf 981883680853491723))) (node (node (node (lf 188423) (lf 8264843990133075312664) (lf 188423) (lf 188423)) (node (lf 1351106279510458404) (lf 9150548929844295155764) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6107619411) (lf 720650713075810312) (lf 6107619411) (lf 6107619411)) (lf 3326229)) (node (node (lf 12147925139) (lf 8043744270026546003992) (lf 12147925139) (lf 12147925139)) (node (lf 846776247694688404) (lf 1008906380545622070) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332690034767) (lf 8191264172823892541452) (lf 53332690034767) (lf 53332690034767)) (lf 3408193)) (node (node (lf 2214830107) (lf 8043645193033766928412) (lf 2214830107) (lf 2214830107)) (node (lf 1441187619047604256) (lf 8265105220901695832128) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1108012517094375590) (lf 936833390794637338) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359103)) (node (node (lf 15235063971) (lf 9150449846254446313516) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 9150593984532266614870) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523800631) (lf 1071953475720118320) (lf 8523800631) (lf 8523800631)) (lf 1080963973643681803))) (node (node (node (lf 352267) (lf 6715425574329711493144) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 1026919679543509044) (lf 7449485359) (lf 7449485359)) (node (lf 14094467220) (lf 855758701897170952) (lf 14094467220) (lf 14094467220)) (lf 3178785)) (node (node (lf 10256777044238889312262) (lf 1008889887871205400) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12416639157) (lf 1035933474257109050) (lf 12416639157) (lf 12416639157)) (node (lf 53332690018385) (lf 891794095985967124) (lf 53332690018385) (lf 53332690018385)) (lf 3195211)) (node (node (lf 103914386137229) (lf 8265105201110486532124) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033746499) (lf 1008911878103760960) (lf 5033746499) (lf 5033746499)) (node (lf 15973761226) (lf 7453340377673756033056) (lf 15973761226) (lf 15973761226)) (lf 1080947480969019403)) (node (node (lf 125905692565667) (lf 8412697176895033917484) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852041) (lf 1008926171754922074) (lf 48933703852041) (lf 48933703852041)) (node (lf 140754200477880) (lf 999913478834339920) (lf 140754200477880) (lf 140754200477880)) (lf 963875879145439243)))) (node (node (node (node (lf 1335429) (lf 1008926169741606919) (lf 1335429) (lf 1335429)) (node (lf 126456052375714) (lf 8486322028001467220020) (lf 126456052375714) (lf 126456052375714)) (node (lf 14027415693) (lf 1117015861346893920) (lf 14027415693) (lf 14027415693)) (node (lf 3227907) (lf 8191291226307494019142) (lf 3227907) (lf 3227907))) (node (node (lf 3288473609) (lf 9150404799263056248856) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 8855301946572114755638) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 8191048000041778364428) (lf 53332287348761) (lf 53332287348761)) (lf 3440941)) (node (node (lf 48930482233353) (lf 8264952078723155656732) (lf 48930482233353) (lf 48930482233353)) (node (lf 1414164371814629418) (lf 1035947767908483130) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007363) (lf 7305766419586253045782) (lf 15504007363) (lf 15504007363)) (lf 3408225)) (node (node (lf 35736342732817) (lf 8855473069064303984668) (lf 35736342732817) (lf 35736342732817)) (node (lf 15369543875) (lf 8486484168583169130568) (lf 15369543875) (lf 15369543875)) (node (lf 141303419363505) (lf 882806693175001126) (lf 141303419363505) (lf 141303419363505)) (lf 981879282806915083))) (node (node (node (lf 9463472261) (lf 1080989262411497483) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 8043681235024925491252) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 666607517547266056) (lf 7449862223) (lf 7449862223)) (lf 3244301)) (node (node (lf 7748434236364146507923) (lf 8486367048604578218008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347856916) (lf 9150548930943806783542) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232909840411) (lf 792710506137124876) (lf 52232909840411) (lf 52232909840411)) (lf 3359035)) (node (node (lf 50031738724379) (lf 819740902544556060) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956079) (lf 1117024657037197370) (lf 69823350956079) (lf 69823350956079)) (node (lf 6912794663) (lf 7674611231267590848538) (lf 6912794663) (lf 6912794663)) (lf 3424627)) (node (node (lf 106113677893785) (lf 8855256905078282829868) (lf 106113677893785) (lf 106113677893785)) (node (lf 98531217785703672605851654) (lf 9150666034429723279432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023603) (lf 101166478983210) (lf 2023603) (lf 2023603)) (lf 1035926877187244043))) (node (node (node (lf 40133852209157) (lf 9150287705672744402968) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390292645) (lf 8486484157588052852788) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794259) (lf 828753600028393480) (lf 1794259) (lf 1794259)) (lf 3277079)) (node (node (lf 99516071190661) (lf 8855401009271242670104) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437260579116744491030) (lf 1026920779055136822) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825364451407) (lf 5903633724897170210836) (lf 69825364451407) (lf 69825364451407)) (lf 3547567)) (node (node (lf 2214830101) (lf 8855301932278463594524) (lf 2214830101) (lf 2214830101)) (node (lf 106115557105825) (lf 9150548936441364922432) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121016421) (lf 828753601639006240) (lf 8121016421) (lf 8121016421)) (lf 3506559)) (node (node (lf 12013887651) (lf 8265042159511796252716) (lf 12013887651) (lf 12013887651)) (node (lf 5436416071) (lf 9150611998930776129622) (lf 5436416071) (lf 5436416071)) (node (lf 16712130791) (lf 104465953390654) (lf 16712130791) (lf 16712130791)) (lf 117653516009483))) (node (node (node (lf 9887580933094851559428) (lf 7896017195049270280216) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228243495) (lf 9150666023434607001652) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 7674737322161552801800) (lf 52232775720983) (lf 52232775720983)) (lf 3326241)) (node (node (lf 12282175639) (lf 1026904286380720152) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719513) (lf 963880277192015930) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287299617) (lf 7674566193072293806102) (lf 53332287299617) (lf 53332287299617)) (lf 3342673)) (node (node (lf 846763051944411276) (lf 9150548916650155622428) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235326147) (lf 1026926276613275712) (lf 15235326147) (lf 15235326147)) (node (lf 130857051963562) (lf 7674737335355692335136) (lf 130857051963562) (lf 130857051963562)) (lf 810733698323546123)) (node (node (lf 12148056197) (lf 8486511174787770613804) (lf 12148056197) (lf 12148056197)) (node (lf 114912455614661) (lf 1026940570264436826) (lf 114912455614661) (lf 114912455614661)) (node (lf 2097340) (lf 1071978769453793374) (lf 2097340) (lf 2097340)) (lf 1035933474257109003))))) (node (node (node (node (node (lf 286725) (lf 963880277192015883) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 9150611975841031946284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 936859236700815496) (lf 1080983765792981082) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1720444884026638398) (lf 8191264200311683235902) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 11611119757) (lf 8855247886883911794712) (lf 11611119757) (lf 11611119757)) (node (lf 62126769446959) (lf 1008906378532044854) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215151126) (lf 999873890375893000) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260711)) (node (node (lf 963870386017198226) (lf 1080947481909264408) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12953526453) (lf 1080973869248479290) (lf 12953526453) (lf 12953526453)) (node (lf 140752589668560) (lf 8191093041535610290198) (lf 140752589668560) (lf 140752589668560)) (lf 3227993)) (node (node (lf 1826977) (lf 9150566931048665137180) (lf 1826977) (lf 1826977)) (node (lf 8338874188302428700867) (lf 1080969472141819968) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826438291535) (lf 828755800930730020) (lf 69826438291535) (lf 69826438291535)) (lf 1008892084880637963))) (node (node (node (lf 106663500726404) (lf 1117012562409111563) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879637129) (lf 1026919677798334516) (lf 11879637129) (lf 11879637129)) (node (lf 13557596300) (lf 1080989263351119972) (lf 13557596300) (lf 13557596300)) (node (lf 3449251) (lf 999913472794493008) (lf 3449251) (lf 3449251))) (node (node (lf 1204243) (lf 981868287690752024) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 8265042165009354391606) (lf 3959873587) (lf 3959873587)) (node (lf 53332287234073) (lf 738667310608580620) (lf 53332287234073) (lf 53332287234073)) (lf 3309873)) (node (node (lf 84122774184073) (lf 810733703289798684) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 1035951066443415610) (lf 12953559221) (lf 12953559221)) (node (lf 6778806309) (lf 8781541974282720559126) (lf 6778806309) (lf 6778806309)) (lf 3424613)) (node (node (lf 10625612834976674545680) (lf 1116978477951549468) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 13490495621) (lf 8486511190180933402696) (lf 13490495621) (lf 13490495621)) (node (lf 132507124760752) (lf 999900283486847014) (lf 132507124760752) (lf 132507124760752)) (lf 1116987273641295883))) (node (node (node (lf 11074117765) (lf 131949851967499) (lf 11074117765) (lf 11074117765)) (node (lf 11611234467) (lf 9150485879449511854132) (lf 11611234467) (lf 11611234467)) (node (lf 12396716473473078722576) (lf 828744803935240200) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 3244303)) (node (node (lf 29138736029701) (lf 8043681219631762702360) (lf 29138736029701) (lf 29138736029701)) (node (lf 103916265447589) (lf 8855419040162426601526) (lf 103916265447589) (lf 103916265447589)) (node (lf 122060489179290) (lf 101164465717260) (lf 122060489179290) (lf 122060489179290)) (lf 3522875)) (node (node (lf 14698127515) (lf 1008892084880883740) (lf 14698127515) (lf 14698127515)) (node (lf 11732696719070832541742) (lf 8265042170506912530496) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 135805726941383) (lf 855785094605422618) (lf 135805726941383) (lf 135805726941383)) (lf 3424633)) (node (node (lf 1335331) (lf 1008900880973905964) (lf 1335331) (lf 1335331)) (node (lf 117661167575234) (lf 8486484176279750525014) (lf 117661167575234) (lf 117661167575234)) (node (lf 2023543) (lf 8781541985277836836906) (lf 2023543) (lf 2023543)) (lf 864791188308672523))) (node (node (node (lf 9740205143287027277830) (lf 7895981166252251250712) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 846773498580123812) (lf 8486511179185817124916) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14430134419) (lf 882806691161735176) (lf 14430134419) (lf 14430134419)) (lf 3162395)) (node (node (lf 12147990677) (lf 8855419023669752184856) (lf 12147990677) (lf 12147990677)) (node (lf 7010591510958326464662) (lf 1080963974583681078) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321431) (lf 7674566191972782178324) (lf 15101321431) (lf 15101321431)) (lf 3342661)) (node (node (lf 88521223397517) (lf 8265042150715703230492) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602264933595545776) (lf 8855419045659984740416) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121098341) (lf 8781442900588476366880) (lf 8121098341) (lf 8121098341)) (lf 864774695634010123)) (node (node (lf 55528894341157) (lf 900814491930394668) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852101) (lf 9150666042126304673878) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577650871) (lf 107764488273988) (lf 16577650871) (lf 16577650871)) (lf 125351036928011)))) (node (node (node (node (lf 286731) (lf 1080973869248479243) (lf 286731) (lf 286731)) (node (lf 10847144907794593103878) (lf 9150666019036560490540) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114362699776136) (lf 9150612004428334268512) (lf 114362699776136) (lf 114362699776136)) (node (lf 17248952545) (lf 1071961172301512766) (lf 17248952545) (lf 17248952545))) (node (node (lf 647179) (lf 7084369463003828371480) (lf 647179) (lf 647179)) (node (lf 11216124826914795126800) (lf 1116992771199549494) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 999917328870719638) (lf 6125012663782550487052) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195179)) (node (node (lf 48929945346069) (lf 9150359765465805717532) (lf 48929945346069) (lf 48929945346069)) (node (lf 136901614280857) (lf 1026938369496236090) (lf 136901614280857) (lf 136901614280857)) (node (lf 140752589553824) (lf 8191147084731138834454) (lf 140752589553824) (lf 140752589553824)) (lf 3440987)) (node (node (lf 1564823) (lf 8855446047466539712540) (lf 1564823) (lf 1564823)) (node (lf 11953940559313576148996) (lf 8412679177889687191624) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16108085478) (lf 7305703376888051138596) (lf 16108085478) (lf 16108085478)) (lf 1116978477548142603))) (node (node (node (lf 2483101701) (lf 1035951066443415563) (lf 2483101701) (lf 2483101701)) (node (lf 12416589961) (lf 7379562419573154644020) (lf 12416589961) (lf 12416589961)) (node (lf 6376005711) (lf 1117019159881777254) (lf 6376005711) (lf 6376005711)) (lf 3178761)) (node (node (lf 5570224147) (lf 1080947480969297944) (lf 5570224147) (lf 5570224147)) (node (lf 12148170915) (lf 9150485880549023481910) (lf 12148170915) (lf 12148170915)) (node (lf 12691900403601495359512) (lf 828755799320117260) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3473717)) (node (node (lf 6789122479188201341064) (lf 7896026204447548293148) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685058205) (lf 1035953265466703930) (lf 12685058205) (lf 12685058205)) (node (lf 15369781412) (lf 7453205266386399789082) (lf 15369781412) (lf 15369781412)) (lf 3244399)) (node (node (lf 10625756967207516176400) (lf 8412526040109193527340) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 15369543813) (lf 8486529204579442917448) (lf 15369543813) (lf 15369543813)) (node (lf 974899) (lf 891803991590617126) (lf 974899) (lf 974899)) (lf 864790088797028363))) (node (node (node (lf 13221798021) (lf 7379400274593406222360) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 8412679166894570913844) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353737) (lf 828750301493461000) (lf 132506252353737) (lf 132506252353737)) (lf 3195157)) (node (node (lf 10268876947) (lf 8855337958876459368472) (lf 10268876947) (lf 10268876947)) (node (lf 846777897163571364) (lf 8486511180285328752694) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 794653) (lf 8191210129628363997196) (lf 794653) (lf 794653)) (lf 3309887)) (node (node (lf 1286173) (lf 1116978477548388380) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 9150485886046581620800) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846534) (lf 7453340374375221149722) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3187075)) (node (node (lf 11208532131) (lf 94566456180780) (lf 11208532131) (lf 11208532131)) (node (lf 126458200121538) (lf 8412724221582542372950) (lf 126458200121538) (lf 126458200121538)) (node (lf 8121147447) (lf 7453340386469849055280) (lf 8121147447) (lf 8121147447)) (lf 1008906378532012043))) (node (node (node (lf 109961364447364) (lf 8855211858086892765208) (lf 109961364447364) (lf 109961364447364)) (node (lf 3288719403) (lf 8486529193584326639668) (lf 3288719403) (lf 3288719403)) (node (lf 1720516) (lf 1071957875511640072) (lf 1720516) (lf 1720516)) (lf 3293467)) (node (node (lf 47832447000599) (lf 8486511163792654336024) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 981890277923356730) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338137) (lf 936849887495585812) (lf 6510338137) (lf 6510338137)) (lf 3260743)) (node (node (lf 88521223348365) (lf 9150485866255372320796) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602263833815416992) (lf 8486511185782886891584) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1621357445350457416) (lf 101165807894560) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 1008889885857349643)) (node (node (lf 12148056227) (lf 9150548925446248644652) (lf 12148056227) (lf 12148056227)) (node (lf 48933166948361) (lf 8486511200076538052698) (lf 48933166948361) (lf 48933166948361)) (node (lf 141303956299961) (lf 1071965575314260038) (lf 141303956299961) (lf 141303956299961)) (lf 136347495383051)))) (node (node (node (node (lf 548899) (lf 1080981565829988363) (lf 548899) (lf 548899)) (node (lf 15503515811) (lf 8043600170231632674868) (lf 15503515811) (lf 15503515811)) (node (lf 1663171) (lf 1035951068054077536) (lf 1663171) (lf 1663171)) (node (lf 3187075) (lf 7674755370644922777670) (lf 3187075) (lf 3187075))) (node (node (lf 3288473613) (lf 8412535036313332006936) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 8265006136212335362102) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798001593970114710) (lf 7453178237092054122508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326251)) (node (node (lf 18143619751945) (lf 7379508363183486566428) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622809) (lf 117656200593466) (lf 16711622809) (lf 16711622809)) (node (lf 15369789635) (lf 101165136805910) (lf 15369789635) (lf 15369789635)) (lf 3277151)) (node (node (lf 1318945) (lf 8855464061865049227292) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 963880279876485192) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129856716849) (lf 828755801064947750) (lf 62129856716849) (lf 62129856716849)) (lf 94561892663307))) (node (node (node (lf 4630618117) (lf 123153758814219) (lf 4630618117) (lf 4630618117)) (node (lf 101166211170440) (lf 8486367063997741006900) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449731147) (lf 5903624711100845686792) (lf 7449731147) (lf 7449731147)) (lf 3326217)) (node (node (lf 14161191059) (lf 8043645190834743672856) (lf 14161191059) (lf 14161191059)) (node (lf 819754100241744018) (lf 8412679167994082541622) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6376087579) (lf 8191120057635816423436) (lf 6376087579) (lf 6376087579)) (lf 3424567)) (node (node (lf 828750302635278472) (lf 8486322014807327686684) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738356244535) (lf 1080990361923141690) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892455) (lf 747682206444732442) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 15100813469) (lf 8043600165833586163756) (lf 15100813469) (lf 15100813469)) (node (lf 47834058006599) (lf 8855473093253559795784) (lf 47834058006599) (lf 47834058006599)) (node (lf 1666396739890462770) (lf 792726998811541546) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1008905279020367879))) (node (node (node (lf 319495) (lf 8412417942723020161048) (lf 319495) (lf 319495)) (node (lf 1351106279510458380) (lf 963869284760207412) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5839151171) (lf 6272631650169745866760) (lf 5839151171) (lf 5839151171)) (lf 3162391)) (node (node (lf 86321931657349) (lf 8265105198911463276568) (lf 86321931657349) (lf 86321931657349)) (node (lf 846777897163456660) (lf 8486529194683838267446) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 69825498701915) (lf 8191291194421656813580) (lf 69825498701915) (lf 69825498701915)) (lf 3440961)) (node (node (lf 15944730714125) (lf 8265006121918684200988) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926222913568) (lf 8412679173491640680512) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108016365720617126) (lf 8191291202118238208026) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3383707)) (node (node (lf 11476983971) (lf 864785694911365164) (lf 11476983971) (lf 11476983971)) (node (lf 4899528773) (lf 1008923972731666518) (lf 4899528773) (lf 4899528773)) (node (lf 7986798679) (lf 891817192172601406) (lf 7986798679) (lf 7986798679)) (lf 100064014286859))) (node (node (node (lf 614411) (lf 810731499703140376) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 8855473082258443518004) (lf 3154468903) (lf 3154468903)) (node (lf 1605780) (lf 7305793433487435923464) (lf 1605780) (lf 1605780)) (lf 3211553)) (node (node (lf 10256777044238822162438) (lf 8486529178191163850776) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107974297) (lf 1080969471201902650) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332690018337) (lf 828747003898052630) (lf 53332690018337) (lf 53332690018337)) (lf 3178833)) (node (node (lf 720662262378037388) (lf 8412679153700431380508) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13356277955) (lf 8486529200181396406336) (lf 13356277955) (lf 13356277955)) (node (lf 15973761194) (lf 7674701306558673305632) (lf 15973761194) (lf 15973761194)) (lf 1116976278524854279)) (node (node (lf 12148121765) (lf 8855419034664868462636) (lf 12148121765) (lf 12148121765)) (node (lf 5436416009) (lf 8486529214475047567450) (lf 5436416009) (lf 5436416009)) (node (lf 16712122552) (lf 1071971072872398928) (lf 16712122552) (lf 16712122552)) (lf 981890277923356683)))) (node (node (node (node (lf 1597573) (lf 1008926169741606923) (lf 1597573) (lf 1597573)) (node (lf 11879637157) (lf 8855256909476329340980) (lf 11879637157) (lf 11879637157)) (node (lf 13624713357) (lf 8855473108646722584676) (lf 13624713357) (lf 13624713357)) (node (lf 3252619) (lf 999907975236354118) (lf 3252619) (lf 3252619))) (node (node (lf 5435957257) (lf 819738703521300504) (lf 5435957257) (lf 5435957257)) (node (lf 3691421747) (lf 9150449851752004452406) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882121) (lf 8781343810401557757964) (lf 66526426882121) (lf 66526426882121)) (lf 3457325)) (node (node (lf 10330573015638421454868) (lf 8412526031313100505116) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1414164371814629402) (lf 1080983764853276730) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007331) (lf 855766398478565398) (lf 15504007331) (lf 15504007331)) (lf 3490145)) (node (node (lf 53330676293661) (lf 9150620974244193681436) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646789) (lf 8855419050058031251528) (lf 1646789) (lf 1646789)) (node (lf 132507191877809) (lf 891813892429758502) (lf 132507191877809) (lf 132507191877809)) (lf 1008900880973791243))) (node (node (node (lf 10000343173) (lf 1117018059967332363) (lf 10000343173) (lf 10000343173)) (node (lf 32438747504683) (lf 8265042163909842763828) (lf 32438747504683) (lf 32438747504683)) (node (lf 1712209) (lf 8191020976244990836744) (lf 1712209) (lf 1712209)) (lf 3260685)) (node (node (lf 1220629) (lf 8855301930079440338968) (lf 1220629) (lf 1220629)) (node (lf 1387137825643986964) (lf 963870384271835190) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12765570287405265141786) (lf 8191147079233580695564) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3391803)) (node (node (lf 10404224881745549475850) (lf 864776894657544220) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 69823216705591) (lf 131949851967546) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029808365607) (lf 765696604954247194) (lf 61029808365607) (lf 61029808365607)) (lf 3539315)) (node (node (lf 123705863938201) (lf 819749698637578284) (lf 123705863938201) (lf 123705863938201)) (node (lf 98531217821735768226848774) (lf 1080973870188331080) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859795) (lf 999900283755282474) (lf 1859795) (lf 1859795)) (lf 1080962874132037643))) (node (node (node (lf 40133852274697) (lf 702645113209454616) (lf 40133852274697) (lf 40133852274697)) (node (lf 95119232770189) (lf 8855419039062914973748) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728707) (lf 828755799051681800) (lf 1728707) (lf 1728707)) (lf 3293463)) (node (node (lf 10268876933) (lf 9150548914451132366872) (lf 10268876933) (lf 10268876933)) (node (lf 11437512784544503578662) (lf 8855473083357955145782) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364418639) (lf 675621313871790100) (lf 69825364418639) (lf 69825364418639)) (lf 3178821)) (node (node (lf 2214830093) (lf 9150449837458353291292) (lf 2214830093) (lf 2214830093)) (node (lf 141300197695665) (lf 963875881829974080) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913040457) (lf 7010528447911373914144) (lf 6913040457) (lf 6913040457)) (lf 3539327)) (node (node (lf 15235113123) (lf 8412616112101741101100) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 1026938371241181270) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712130775) (lf 999903583229689918) (lf 16712130775) (lf 16712130775)) (lf 119852807700491))) (node (node (node (lf 9887652990688889487364) (lf 8043591147639215128600) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468967) (lf 1080962875072053300) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 891787498916200456) (lf 48934106488855) (lf 48934106488855)) (lf 3227941)) (node (node (lf 118209782161559) (lf 8855473066865280729112) (lf 118209782161559) (lf 118209782161559)) (node (lf 136902151184567) (lf 981894675969933370) (lf 136902151184567) (lf 136902151184567)) (node (lf 12986944728738332016672) (lf 720658409657204758) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3359063)) (node (node (lf 846764701413179532) (lf 8265123215508996046876) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13624729795) (lf 8855473088855513284672) (lf 13624729795) (lf 13624729795)) (node (lf 1957999) (lf 936836689329520672) (lf 1957999) (lf 1957999)) (lf 85765799510027)) (node (node (lf 15369412773) (lf 9150593961442522431532) (lf 15369412773) (lf 15369412773)) (node (lf 110514274869385) (lf 8855473103149164445786) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438225983) (lf 7674737351848366751806) (lf 69826438225983) (lf 69826438225983)) (lf 1080969471201902603))))) (node (node (node (node (node (lf 548869) (lf 1008916274136809479) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 1026915281496997932) (lf 1368103) (lf 1368103)) (node (lf 936859236700815496) (lf 1117012562812010586) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17249018097) (lf 936853182003937342) (lf 17249018097) (lf 17249018097))) (node (node (lf 94568470126724) (lf 9150395792063801491480) (lf 94568470126724) (lf 94568470126724)) (node (lf 35737416605713) (lf 1026920777309962294) (lf 35737416605713) (lf 35737416605713)) (node (lf 103367511405016791359471638) (lf 6272568601973985820684) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3309863)) (node (node (lf 1253401) (lf 1116976278928293912) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 1117002666804314170) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709957996704) (lf 828753600967917590) (lf 123709957996704) (lf 123709957996704)) (lf 3277145)) (node (node (lf 1269911) (lf 981870489130188828) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 1116998269160849472) (lf 1613893) (lf 1613893)) (node (lf 69826438291503) (lf 7305676355290286866468) (lf 69826438291503) (lf 69826438291503)) (lf 1035913683047514123))) (node (node (node (lf 1089541) (lf 119855223881739) (lf 1089541) (lf 1089541)) (node (lf 12416508041) (lf 1035926877187293236) (lf 12416508041) (lf 12416508041)) (node (lf 13960249484) (lf 1117018060370149476) (lf 13960249484) (lf 13960249484)) (node (lf 3514795) (lf 1071971067906162768) (lf 3514795) (lf 3514795))) (node (node (lf 1543675923) (lf 1008889885857628184) (lf 1543675923) (lf 1543675923)) (node (lf 3691405347) (lf 8412616117599299239990) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769369) (lf 828753600296828940) (lf 66526963769369) (lf 66526963769369)) (lf 3375413)) (node (node (lf 101715094462613) (lf 819740897981153308) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559213) (lf 1080987063388209210) (lf 12953559213) (lf 12953559213)) (node (lf 6778560549) (lf 936831191771381782) (lf 6778560549) (lf 6778560549)) (lf 3457381)) (node (node (lf 10625756950164750401552) (lf 7379508371979579588652) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 125907571875973) (lf 8855446071655795523656) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153054011731607728) (lf 1071957877524906022) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 94566456066059))) (node (node (node (lf 13221601413) (lf 136347898544139) (lf 13221601413) (lf 13221601413)) (node (lf 11544125602) (lf 900818889976905780) (lf 11544125602) (lf 11544125602)) (node (lf 15101206729) (lf 675614716802023432) (lf 15101206729) (lf 15101206729)) (lf 3260687)) (node (node (lf 10182728842672787832836) (lf 8265042148516679974936) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916265447573) (lf 9150566945342316298294) (lf 103916265447573) (lf 103916265447573)) (node (lf 120410617757850) (lf 7453340366678639755276) (lf 120410617757850) (lf 120410617757850)) (lf 3162431)) (node (node (lf 120407060603027) (lf 1026906483658801180) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575607) (lf 8412616123096857378880) (lf 12953575607) (lf 12953575607)) (node (lf 135805726941351) (lf 909828290133966874) (lf 135805726941351) (lf 135805726941351)) (lf 3449251)) (node (node (lf 2617548835) (lf 1026915279751823404) (lf 2617548835) (lf 2617548835)) (node (lf 126457260597442) (lf 8855419057754612645974) (lf 126457260597442) (lf 126457260597442)) (node (lf 8523817079) (lf 855785096081817648) (lf 8523817079) (lf 8523817079)) (lf 963870381587218443))) (node (node (node (lf 10268778629) (lf 8043555118842196099096) (lf 10268778629) (lf 10268778629)) (node (lf 846773498580123788) (lf 8855446060660679245876) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698569923) (lf 891813890416492552) (lf 14698569923) (lf 14698569923)) (lf 3195163)) (node (node (lf 12147925125) (lf 9150566928849641881624) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 1116992771602710582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967070935) (lf 720657310145576980) (lf 14967070935) (lf 14967070935)) (lf 3162439)) (node (node (lf 86322065875085) (lf 8412616103305648078876) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595545760) (lf 9150566950839874437184) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584129097) (lf 855785095008075808) (lf 7584129097) (lf 7584129097)) (lf 900803493189844999)) (node (node (lf 55528894275589) (lf 8043744281021662281772) (lf 55528894275589) (lf 55528894275589)) (node (lf 5436416069) (lf 1080981566769725526) (lf 5436416069) (lf 5436416069)) (node (lf 2039929) (lf 936857586492899398) (lf 2039929) (lf 2039929)) (lf 126450682773511)))) (node (node (node (node (lf 548875) (lf 981902372551442443) (lf 548875) (lf 548875)) (node (lf 10847144912192639614982) (lf 1080958477025542188) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175256455500754599946) (lf 1026943868799320160) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17248952513) (lf 7674737355146901635140) (lf 17248952513) (lf 17248952513))) (node (node (lf 9961593105863934033926) (lf 7379517368183718068248) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 11216124835161333678096) (lf 7379562420672666271798) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1108007568553951382) (lf 6272586616372495335436) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3244331)) (node (node (lf 18143619768329) (lf 6715425576528734748700) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526425) (lf 1035945568885194810) (lf 12953526425) (lf 12953526425)) (node (lf 6913040483) (lf 855785094336987158) (lf 6913040483) (lf 6913040483)) (lf 3490139)) (node (node (lf 1826967) (lf 9150593952646429409308) (lf 1826967) (lf 1826967)) (node (lf 1459221259681832964) (lf 8486466154184659615816) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1974385) (lf 792723700276658212) (lf 1974385) (lf 1974385)) (lf 85770362912779))) (node (node (node (lf 4630585349) (lf 1080987063388209163) (lf 4630585349) (lf 4630585349)) (node (lf 828759099600830600) (lf 8043645206227906461748) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449747535) (lf 1117024657439916144) (lf 7449747535) (lf 7449747535)) (lf 3211529)) (node (node (lf 10134659219) (lf 1116976278525132824) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 900819989488533558) (lf 12148170899) (lf 12148170899)) (node (lf 12691900407449987383320) (lf 7010528436916257636364) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3522869)) (node (node (lf 720660063086346376) (lf 8043600157037493141532) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12684992669) (lf 1080989262411497530) (lf 12684992669) (lf 12684992669)) (node (lf 125909249589412) (lf 7674566195271317061658) (lf 125909249589412) (lf 125909249589412)) (lf 3285391)) (node (node (lf 87046201075363972785569808) (lf 819749694074175532) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 15369543813) (lf 8855464086054305038408) (lf 15369543813) (lf 15369543813)) (node (lf 811091) (lf 8191246172719034187814) (lf 811091) (lf 811091)) (lf 900818886352863243))) (node (node (node (lf 7231862348606289805445) (lf 7895909108658213191704) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 8486466143189543338036) (lf 24741897609229) (lf 24741897609229)) (node (lf 131956429430984) (lf 7305631303900850290696) (lf 131956429430984) (lf 131956429430984)) (lf 3227925)) (node (node (lf 99516339626131) (lf 9150485864056349065240) (lf 99516339626131) (lf 99516339626131)) (node (lf 846777897163571348) (lf 8855446061760190873654) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1826911) (lf 7453376395475658784780) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 18143888236565) (lf 85770363158556) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028272) (lf 900825487046672448) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108016365720846502) (lf 891797394520850458) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3219847)) (node (node (lf 11476967587) (lf 7379562415175108132908) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 8486511197877514797142) (lf 1646665) (lf 1646665)) (node (lf 8523800679) (lf 936845485422542896) (lf 8523800679) (lf 8523800679)) (lf 1026920777309929483))) (node (node (node (lf 106507) (lf 9150359763266782461976) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 8855464075059188760628) (lf 3288719399) (lf 3288719399)) (node (lf 1720468) (lf 7305766411889671651336) (lf 1720468) (lf 1720468)) (lf 3391773)) (node (node (lf 10256632912558071889926) (lf 8855446045267516456984) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653868811560468630) (lf 1008911876090232890) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338129) (lf 7305766418486741418004) (lf 6510338129) (lf 6510338129)) (lf 3342663)) (node (node (lf 103914654638229) (lf 900805695837372444) (lf 103914654638229) (lf 103914654638229)) (node (lf 4765294659) (lf 8855446067257749012544) (lf 4765294659) (lf 4765294659)) (node (lf 16040681643) (lf 999900283084193824) (lf 16040681643) (lf 16040681643)) (lf 1026904284635267083)) (node (node (lf 15369281699) (lf 963864886713696300) (lf 15369281699) (lf 15369281699)) (node (lf 4899512329) (lf 8855446081551400173658) (lf 4899512329) (lf 4899512329)) (node (lf 17181909238) (lf 111063023157322) (lf 17181909238) (lf 17181909238)) (lf 8456192011)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117010363385823243) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 8264961099116549947444) (lf 15503646887) (lf 15503646887)) (node (lf 1794251) (lf 9150666047623862812768) (lf 1794251) (lf 1794251)) (node (lf 3195139) (lf 8191264204709729747014) (lf 3195139) (lf 3195139))) (node (node (lf 5435957261) (lf 8486322012608304431128) (lf 5435957261) (lf 5435957261)) (node (lf 16174817457) (lf 8412580088802280210486) (lf 16174817457) (lf 16174817457)) (node (lf 53332287348809) (lf 7674539165976971395084) (lf 53332287348809) (lf 53332287348809)) (lf 3375405)) (node (node (lf 48930482233365) (lf 7896017197248293535772) (lf 48930482233365) (lf 48930482233365)) (node (lf 9150449853405433594008) (lf 1008926169741606970) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15369789603) (lf 999900282413105174) (lf 15369789603) (lf 15369789603)) (lf 3318163)) (node (node (lf 35736342732825) (lf 9150611967044938924060) (lf 35736342732825) (lf 35736342732825)) (node (lf 1614019) (lf 8265123239698251857992) (lf 1614019) (lf 1614019)) (node (lf 7583965233) (lf 828759099599880230) (lf 7583965233) (lf 7583965233)) (lf 864785690750451723))) (node (node (node (lf 2483200005) (lf 1035953265466703883) (lf 2483200005) (lf 2483200005)) (node (lf 101166882275464) (lf 8855301945472603127860) (lf 101166882275464) (lf 101166882275464)) (node (lf 6375989319) (lf 7305577260705321746440) (lf 6375989319) (lf 6375989319)) (lf 3178765)) (node (node (lf 12013723795) (lf 8265006119719660945432) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 8486466144289054965814) (lf 1482805) (lf 1482805)) (node (lf 6107521051) (lf 828759097855049740) (lf 6107521051) (lf 6107521051)) (lf 3473719)) (node (node (lf 828750302635262088) (lf 8855256896282189807644) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 69823350956091) (lf 1117019159478976570) (lf 69823350956091) (lf 69823350956091)) (node (lf 7449927751) (lf 828755800259641370) (lf 7449927751) (lf 7449927751)) (lf 3359091)) (node (node (lf 15100813465) (lf 8264961094718503436332) (lf 15100813465) (lf 15100813465)) (node (lf 56630687899719) (lf 9150620998433449492552) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023651) (lf 909828291207708714) (lf 2023651) (lf 2023651)) (lf 1008905279020367883))) (node (node (node (lf 581639) (lf 8486204919017992585240) (lf 581639) (lf 581639)) (node (lf 1351104630041640972) (lf 8265123228703135580212) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5839151123) (lf 6493992579054663139336) (lf 5839151123) (lf 5839151123)) (lf 3211543)) (node (node (lf 99516339658901) (lf 8412679151501408124952) (lf 99516339658901) (lf 99516339658901)) (node (lf 1499191) (lf 8855464076158700388406) (lf 1499191) (lf 1499191)) (node (lf 69825498701911) (lf 1071933684510818316) (lf 69825498701911) (lf 69825498701911)) (lf 3473729)) (node (node (lf 1946378261) (lf 8412580074508629049372) (lf 1946378261) (lf 1946378261)) (node (lf 106115691323553) (lf 8486466149786613104704) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 8781650062872800903194) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408255)) (node (node (lf 12013854883) (lf 7896107278036934131756) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 8486529212276024311894) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798647) (lf 909831590682116158) (lf 7986798647) (lf 7986798647)) (lf 105557411708939))) (node (node (node (lf 1155085) (lf 7084360455804573614104) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 9150620987438333214772) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 7674728314962298044424) (lf 1761367) (lf 1761367)) (lf 3244321)) (node (node (lf 100615582834835) (lf 8855464059666025971736) (lf 100615582834835) (lf 100615582834835)) (node (lf 136901614297269) (lf 1116998268757737530) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332689952801) (lf 6051252714582900473878) (lf 53332689952801) (lf 53332689952801)) (lf 3211601)) (node (node (lf 846764701413228692) (lf 8486466129995403804700) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13624713411) (lf 8855464081656258527296) (lf 13624713411) (lf 13624713411)) (node (lf 15973564586) (lf 855771896036704288) (lf 15973564586) (lf 15973564586)) (lf 83571339624459)) (node (node (lf 11611185285) (lf 9150566939844758159404) (lf 11611185285) (lf 11611185285)) (node (lf 5973286921) (lf 8855464095949909688410) (lf 5973286921) (lf 5973286921)) (node (lf 17181909176) (lf 122058139484248) (lf 17181909176) (lf 17181909176)) (lf 1008911876090232843)))) (node (node (node (node (lf 1335443) (lf 1026940568519524363) (lf 1335443) (lf 1335443)) (node (lf 12416508069) (lf 900818886352912436) (lf 12416508069) (lf 12416508069)) (node (lf 14027366541) (lf 9150621013826612281444) (lf 14027366541) (lf 14027366541)) (node (lf 3260675) (lf 1071965570348023878) (lf 3260675) (lf 3260675))) (node (node (lf 3288604689) (lf 864774695634288664) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 864791192469504054) (lf 3959857203) (lf 3959857203)) (node (lf 48934106505241) (lf 720652912099065868) (lf 48934106505241) (lf 48934106505241)) (lf 3178801)) (node (node (lf 10330573015638421454856) (lf 8486313007608072929308) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1414164371814563866) (lf 1117012562409111610) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1859779) (lf 8191210135125922136086) (lf 1859779) (lf 1859779)) (lf 3514795)) (node (node (lf 35736342700049) (lf 1035913684658733084) (lf 35736342700049) (lf 35736342700049)) (node (lf 15369576645) (lf 9150566955237920948296) (lf 15369576645) (lf 15369576645)) (node (lf 141303419117745) (lf 909828290939273254) (lf 141303419117745) (lf 141303419117745)) (lf 1026915279751708683))) (node (node (node (lf 11074084997) (lf 125352782102539) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 8412616116499787612212) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192777) (lf 5903633718300100444168) (lf 62128917192777) (lf 62128917192777)) (lf 3293453)) (node (node (lf 29138736029715) (lf 9150449835259330035736) (lf 29138736029715) (lf 29138736029715)) (node (lf 169328347742228) (lf 8265123229802647207990) (lf 169328347742228) (lf 169328347742228)) (node (lf 120410684874907) (lf 855785093665898508) (lf 120410684874907) (lf 120410684874907)) (lf 3440955)) (node (node (lf 10404368996933625331722) (lf 900805692213379100) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 69823216672815) (lf 136347898544186) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407143526599) (lf 8191120065332397817882) (lf 131407143526599) (lf 131407143526599)) (lf 3252619)) (node (node (lf 123708011454621) (lf 864785690750566444) (lf 123708011454621) (lf 123708011454621)) (node (lf 127007083520195) (lf 1117002667207360584) (lf 127007083520195) (lf 127007083520195)) (node (lf 1859763) (lf 7674701312056231444522) (lf 1859763) (lf 1859763)) (lf 1116991671687872523))) (node (node (node (lf 9739988966106397196292) (lf 6715389545532692463640) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103915460059277) (lf 9150566944242804670516) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728659) (lf 7674638242969750470664) (lf 1728659) (lf 1728659)) (lf 3326231)) (node (node (lf 12147957909) (lf 963853891597418520) (lf 12147957909) (lf 12147957909)) (node (lf 11437512784544503578646) (lf 9150620988537844842550) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913153249393756520526) (lf 7305604288900155785236) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3195205)) (node (node (lf 1946329101) (lf 864776898818342940) (lf 1946329101) (lf 1946329101)) (node (lf 141300197695649) (lf 8265123235300205346880) (lf 141300197695649) (lf 141300197695649)) (node (lf 8121098343) (lf 8191120068630932701216) (lf 8121098343) (lf 8121098343)) (lf 774702701744422923)) (node (node (lf 8338730055520019054755) (lf 8486403088396713525292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286983) (lf 8855473100950141190230) (lf 5973286983) (lf 5973286983)) (node (lf 16712130743) (lf 1071961177267748926) (lf 16712130743) (lf 16712130743)) (lf 123151745236999))) (node (node (node (lf 95118293049477) (lf 8264952076524132401176) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 900819985864540214) (lf 7449600047) (lf 7449600047)) (node (lf 52232641470487) (lf 8191246156226359771144) (lf 52232641470487) (lf 52232641470487)) (lf 3162407)) (node (node (lf 14429642899) (lf 9150620972045170425880) (lf 14429642899) (lf 14429642899)) (node (lf 12416639129) (lf 1008916274136809530) (lf 12416639129) (lf 12416639129)) (node (lf 141302345490641) (lf 8191075027137100775446) (lf 141302345490641) (lf 141302345490641)) (lf 3424599)) (node (node (lf 1319067) (lf 8412697168098940895260) (lf 1319067) (lf 1319067)) (node (lf 14161600707) (lf 9150620994035402981440) (lf 14161600707) (lf 14161600707)) (node (lf 69826572574823) (lf 8781587015776552484896) (lf 69826572574823) (lf 69826572574823)) (lf 864776894657298443)) (node (node (lf 15369281669) (lf 1008900882987483180) (lf 15369281669) (lf 15369281669)) (node (lf 114912455614601) (lf 9150621008329054142554) (lf 114912455614601) (lf 114912455614601)) (node (lf 1720444884563640414) (lf 891817185730150462) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1116998268757737483))))))
set_option maxRecDepth 524288 in
private def p29188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x90239ec64f018d0dee36c835086f30dec1bc85c28e6f1ac435347358c0e17da399c67d0d1d0bb6317863900f50b9617285bb05d91a1e02a8686891b1234247423f80e608fa398c09d1e311cbe7178e2c8e5301bc78a468184ea1a02031c05100c5017e028805e80c30144030413d80e204f2105c055041501f6037807c848301cc120413f80e204fa0a0c071028101e60378078882301d420843b980ae0ee21dec0570779083e02a820e8423015410840f580a603d2078c05301e103ce02980f2881f01d4207407b80de01ea121c0730485198e3a386628dff1d1c37f46b58e8e1ad2392c7470e491a663a886988cdf1d44337461b8e7e186a38fc73f0e511c1639f87048cfb1cfc33e464f8e7e193a36dc74d1e191b6636d86d88d8b1b6c36246af8db61aba38ec71f0e391c3e38f870e8de31cd437847278e6a1c9a311c7550c451b3e36787328e571b3c39547098d9e1c2237dc6cf0df51b9636786e48e2f1c5c39847158e5e1c52383c72f0e0d19e639786788c2f1d3c30b46df8e9e1b7a2dac73d0b69188e39b85b4802f188c00b461f8c3e005a30dc61b002d185e30b80169e8302ac077c05301dd3cfe2ed85ee9e7b17742f94f3b8bb63a8279cc37d07893cde08d81a69e6b147c012464d8c5e1d3c32680c69e67095c356869d8e6a1a72798c60d0b513cbe19382649e5b182477bc5dd0bdd1b363088e688cd73bdc335436b8e2e1b321b1c36b0bf20d8a688cd9f05b23442795c4d713cd3ca622484208ccb1d343324f2780de0254128803300f13c961fe80d900d93c8e1e084909ca301047284f21984a156c615464795862b142ac8ac0841b0154106408f8c8e023a78fc927067224f2328c72f0ca11bd61a681a48c83023c37a86409e3b1b9c3164f1b85fe0b9a321c08f0de6190a374c6e90de71d3c37946a5811e1a940784f1987d2110278bc44b0b513c56014807c8c97192c0474f13808e021a788c051021e03c237ac74d0dea110a787c6310df13c36320808e8d0f1a1c10647398ea21ce42da434184ee0c641a046a38c621a8a785c37507893c2604c806580a201921a1c5fd06851b2e39786ca9e0f1964334461d802e023c30e86168d271c5c34946e18e7e1b82782c1cf04cd1bbe36786ee9e073a4c1aa4f018c6218ea11fc319047d3bfe039823e9dfb05fc0be4efb866e0d3a77cc7570d7b1d4435e4ef78e5e1a4231fc6930e2e18fa749c7450da91c2e3a8870a8d773a4c35d47458e8e1d12324c649011d1c06380871f0eb53bd608482ba9de70a7c15d4ef1869e3a6e74d86ba9d6b3ad415c45a78896169a777c5d109ae180a776c29f05713bae152833d06391d4e3aa87531d753b9e14f8ee68d1b0904047861d0d191a2e3a6868a8d071cfc3414ee98cee18c639f86309dcf0ae4743831c9dcb1d5435d4ee380de094403e46a18d1a1a841464e65807a399231cc74f0c713b2e765828c8c5718ac3a986029db30e1c236468180e601540e58ed904821a043a7868c9dc3015476c4edf8076021a76ec03b007a05ea322c645011d0eee04783bb0c8a1bae39f86ea9db718841464ed98396083276bc6390d431d3c35046598e7e1962352c6590e7e1912310c6210d493b561cc852a9da705b476246558e9a195230ac0530c293b260478ec90c593b46397866a8ccf1d3c33346e78e9a1b9a30ec74f0c85186633981a68c2b02ac04786410c86191430a86190c3a19cc3338659034e04fc26880f08cb7196c39786849d9f19d4766c74f0c991a1e343808f0c421922145c28b1d97023c34f8ec98e9a1902763c3770a553b1602180869d870c042f84ec1875214aa35cc4470b4118a631486b89d0f3a1c35d41d783ae07642e14ebf9d323abe75787529d7b03f41754ebb8b8e180a740ce810d753ae614f8eb78bd60aec75ac7430d531d443544eb388b63a9a758c6d5069d3abe31587410bd53ab615582ce9d57116c2374ea9860617d2753c39d08d93a9605e82ba9d4702f423742fd8bbe182c17e85f29d43181c2f74e9f8b8e17aa74ec1d100493a6e31586d09d2b116474a4e998ba6180a74bc1a106a13a56072846e9d2718ac36883509d230d4416f8e8f8da21ac63aa86b09d1b1164745c0d908dd1aae075812e8c4b1aac1a886250da93a263a98e878eaa1a9a742c29d05751cee07682de8cc71cec2da46278c4e198a741c70f0e3e1b0a740c7550e8139fe0df850c9cfb189435a82de8dfb1d5437e4e7b8ce239e63a386aa9cef176424d8e7581da1212739c6090bdd39c620b84209cdf174c19c82dc9cd739ac64083db18f939b630485f69cd70fc41ef8c7a8cff0a3433f874d0d3d1b1e3a686c69cd30c9c2fd4e67878e17841e24e65825201b2731c6ed03a71cbc32d41d183a2074c2e1448d8bc20f1c2464e618bba13a272fc5b70b7a123a72ec60b0bed396e2ed85f48927124c2dc848c8a07140c2fd44ff89fe17ea72cc6110bf5395e247848d0bc239561fd8e5386ea0f1a728c40100d9393e1ff83c49c9b0ffc2274e4b865e17ea724c3290bf5391e0ea82468e471d443914e458b8216e40c3818905d1390e3008e418e8238fe3aa87529c7b172c25085ea9c7716e471cc609060617ca71bc5cd0bd538d622e845f004938ce1528335063538c60ea821a9c5f38bc24c849d168938be5a084a316a538b65ad8b71092e2d32715c28904a5) (ReplayFast.packedGroup 6 0x36bc29b8db09c4314ec29c8e20a0330ce474c9017869e405636c875c8fa30cbc3e8501383c20a0411950118a22154a003c6330dda0f741dc800700c1403e1378686a01b3a3c1a8500b86de0f4c1dc469392ea12644c4463f838e09f4106447188821d3c37c4319807601b211fc01d004604f671a8470800b0c641268005027a000c008863e800b19b476886930c7a08fc00280788c7f09b431f4e2f8156053c0848e2ea0131834803c44b0a19401644b855b1129400e22c85e50b8540061e684089d87177c7614fff85ea20827fec45b0a0205fc26145af862216ba7fdc41708493fe6288852a9fef0abc06982d2874f0cbc0428266872b0e541d380249feb0c2403581329fe70ce41a84ff18bb616ba7f7c1f505a93fb61288cac9fd7176c2f84fe9838204c21b6c1c106d93f9e03581349fcb38fc3004fe3852e16a27f0c58b0b453f7e39386ac9fbb0a7406182ba9e4717847914fdb8e861aa47764fd98bb21cea7ebc3151e793f4e2e68fd29fab1af43594e7d9cfa1d627e8cfd105bd3f4e16f85eb1fa318a43a54fcf88c2131a7e6c5cd054a0aec7e5c73705bd3f26223850c9d23173415283351d21198e33187589f8f0e8c36545af8c1617ca2d5c5ab0b5e120a7e0c1db03ba170a7cec07304da19227cbc07508661b6a7bbc5cf0c01096e12d8f6d839e091a7b5c03f00d93d7e2b4856517693bfe2af85630ab62eba76bc7530e813afe7bb8e369a4b3d7c1dc42e39a4a14e468442db85b616b417146cf8976103a31fc24d0c7d1a5636786948c7f01e431f8efe9d0718f403d4c9f8e7a18ea64cc02900f5210e01c80c68c9b0fb432680609083170423746a580a61a9241bc51b0bc6170a416ced705192086155832d059d204e73c86d490130cf475f47d1810a05f23ddc3111cb90c3618680d7059d1e1e0fa82cc860f037c18382ce8e1b182c2fd470b88c2130a25ec4bd0f0e132c3868820897b1eec416870b108218243868821108601c403a8ef70bde204c2ef845309b217ec3e884bd1d063db23ddc7bb0e1b3acc38647fb88b611b23f4c60b062617ca3d0c37d078d1c3638588410f421824416870d08da116c3ddc4c910411e8638687710e1617bc42047718b7211b2386c70d017a1c2c42088370f421dc430485fb1ed60cac35f87e91f3a1eea3b8c8370f4220b43b885fb065e13343c34771905a20dc3d0870d10121c2c420807100de182c3fd84cd0f0e021406c87710342129464f817f19313e56042826a906f20dc3864f7b8c0e17ea41bc387017a1c2c42083a9106e3dec3dd80e50f0e3e5430484cd10593e563858841061617da7bdc06f00e6079412b869b1cf21c9415e85b10a511c3638688089c770654284470d9d562084421846f08a211647e088130e1a1c3c2e884d90dfe1d6c7ca84850c063dec2dc870b108218242f9870b108238ec3b880ed06021f4271dc70b1082210c71d83131f2e1f427cac8430ba216e43858841092e127c41687710c1238ec2f987d106261fec19c86028e173e54385846f1f8e1164404849d10253f1e7ca8fc5873a11d27e1c4171e691c2e421870b0e863a7a385c70b1f2a11bc7e0c84300e201d4228845b08b220844098fbf89b212f27dec45b08e53eee19b831e892b179424a4fb98c1e0a5c2d14fb788b211c27dac60d0bf53ece306844d0a193ec614e833905bd3ebe22c846e9f5b0ea423a4fab864a17ea7d4c2ab05a13e9e19282ce9f4b105c2634fa3837a141a7cacf951042116c2368ea7075220242b488369f430ea42984f95817a1324265882d0f0e03943dd87e91f2a3e7e35f8f9d9cf23bca7cdc4cf09853e6628985729f2f0ce43fd4f95908601c403983211dd60c7c14f87d106660cdc3dd87fb05e20cb43088f93837e0d9a7c8c41709813e3e2f280fd091d3e362fc85a09f1701ac2064f898c1e0a5c1b64f878dbe1bda7c2c7430bd53e0e30785fa9efb3df415d4f8181c611ca7bfc5170a2a00927bec5ad0bd53dee264882c9ef3116c2604f6b80e201cc1958f6a9eef3a4c1a84f7581ca0b4a7b6c3291eda1fec19a87e89ee70a2412a4f718d3a1b027b7c3a908d93db60388073063e1fa27b5c7e90f763da614f83209ecf0a441b24f658e8a17aa191c2a5067a0c8a21ac075086a1b6a7b1c15900f13d8628c85729ebf3c740304f5d88c2130279ac46109c21302711c37509120f1270bc24b03921a8270ac08502f134462908f348a8b151421684371c291516711842b1c2d14fe29f85450b850e061c0837f0b85098e769816d04c6140c1ad81c286c334446eb435b86c20d6c2fd46cb88b211b21a0c6cb06813d6e1ce806c9eb30aac166435986b217ea7abc2ed00c13d5609380e88b370a642cd85fa9ea73a3c1a74f518a2614aa345c2911dbd167e2cf85fa8ccb143c2944277812200a402f4243863209dc332868b1ea200441214f51863204f2399c1c904821ccc0f44f4f8b1a14642bc4f4d88b23a9a7a5c6cf0d113d2603d86390ce93d1e13785390b2616227a2c5190aa53d0e78784409dd33ba40d34f31853e0c6a78cc53b199d3c5615c86a90da60d3a786c4fb034d187e07881d30c3d19fe33f820c8c331b6c30c4f07834e1cf433b4e2f81e23c1c09f4e2d8af2144c29082048eab0dd41e6475183a208123a7c63100c51d362238f308e8f02d4753473f889216a2350c26d0d42)) (q (ReplayFast.packedGroup 6 0x469e83b8e8921e146060f29180a34b0e5c23651a389aa135c46950a383ca428c12b51a186223cf28cfc4c9145d467674b919b90260aea8ccc39d22913f7e7ef85289c87390c2f551978342219a05cc0b9020939761898e5ca32b011c0bd4e7788a6134473b5193860217d28c8c5cf171d463e2309158a30f17848c3518d842a154a871c3c121c5462e14e82dea313178c8c3c3c10aa546161878136a30706841aa41ff83fe14ca8c0cf33057145fe2e98600a2fb081c8bdc29d0b9a0b728bcc1811cad45de1e28550a2eb171c2e685c915c145ce28b81ef0a6145c62518878a2df12a451e516d893228e28b5c0d108e5295652a8879093628e252ac4a5092e21ea524ca4914c2134452a4a4989ae13545245169894e126425188c29c13382425084a917153826463849d11a935e68b48e0909f635e28b4c4f509e635d28b3c4f71b9d45966bb8e0709ee382a8b1c289069d45862e38eb6a2bf0c5472d510d81b244328aec5e3042e14442a7515588a216cc8aa5017a02e1802834c4d920d1456e26c9020a2b30f142a95157a1660ce480b51559d4a11ca8a9c4591edd45461d48ff8a147428c34d514f9dbe101a710c28903ca38828a6c38708e9452e3a58e36a293036423a50cd89aa43328a3c4cd1249451619c8eeea14f030c0cb90a6a2872b1c5b38339180d450620e8474a27f178c28e85c2a27b2fe42648c0ca277136426a8bd2a27344dc5f884cb131d44de26484cd130944d604083ab084d44ce52c84c914c544c6898891b0996295a898c4c91233133448c512f9596132456049559d1a2e324a9c95309922552896c4f106a144ae71a846ca2530fc41f583df1c1d449e26c8bcca24b12745e65123899a2572890c45b1edd447e28b81ef0a5944762f085c2a237085428e81dea233133449144ed8672445c27c84ed06a2405474c5117867238dc85f874109e238fc74c5115817a3aaa889c19d1fe54446026804908e53f8e3078fe2a21f0ce471050b9a172122a87fc28121fd44360dd817c9f0b0a7439c8f84a2170674853510989ae17fa85ac44b2169441e14b8364a20b177475050e58bc64392881c1e51d6b3ad471b51018c0e3b0a285c44b0a1543fe0ca8354a1fb112c2d050fb833a065c43f50f98892168287bc2810b4943d60e08508a1e70794878c29d057143be30385a0a1db40942a8821d0b4943ae0f090248be317c411185a2a1d3085c2ab50e785020992872c2170aa5429e19c90a6a1c717842a6437b86f61d72870c4c916d13ad614e8eb4869b0d342fe8800a1bf3bcc15d829d150d43760ce819711d5425e1939096a1b704ec4b345558aaa17aa86cc0d10049435e2b28569148543562b2856912d5420e8418956a1a7433c868cba3095223aa867c4a3094e2322866c4d71785432e1d58f80a1931afc7b2c5c71ec9431e17c82e4a18b05fc28450c3866a3afa860c19d217f0ce475f4f6982723da285ec29d057942ee30485faa17316f42a650b788c60092781cf030bd542d63068504a167174c19c8600a16302f409c817a9d8f41f47984e879d0e3cc21c1c3831d8d42be0ee81cf0a5942b62328024a1573a2430050a9873e3fe2853c6251d0942962ed854ca14739e415f45558aaa1d0a850c4d9179d427e40983548c83028c320509d9ed23a1c7764ed79dae17aa84dc3371621426619b8b30a12f0a44135509581d61212816d02d1c6d424e0ce8ebea1230eb41018530a11f15fc7bb508d8d7a38ca845c3371dcd42260fc8532a10f25b42b2896aa10b07e42965083833222e273dce7b057d42060d0884aa0ff0cf4775907d9df21802238c09d08e1001613880049013174c4044007813a001a79bc0991e6d3b8e0198ee29dd30f8c774503587c640d283dc1bd0a113d7e2ad8f5ea0f3025c03d4f6380623d8a7dfc4531f7d410e0189042860f0c94183430d865a0c3283bc3391d311ca60488728a0eb182479e4fff81ae3ffa839c7e520e301c40398f68a0df079412b506d862a17da835c5b90be541a62e885fea0cf02bc7d750658b7e154a831c5130a5941862e082eaa0bf15942af8b2ca0bb17542e585d1185940ae2b385610ad6307a130c261053139ae73583e320552ede2ac85670aca2eda82dcbb11dfe2eb282cc24504d1415e22d84c2a0ab147401250538a3e10542b95051865e3ed27c3c1cd043519f61c58f87088107a631d867d03d1413e05e8fae9d5f3abc2ff504d82b6069a825c09f0d49412624080f0a08f0a241aa417182e217ea02fc09900bd371613e82751b89411605e8474a0870564049807aa08316e423750238062024c81150278b7a11ca774c3db204d017e0878ee900bd40fe1ae8358a07b15fc19c8f7698cb319463383ed1bc131961f083d318c940ee2e585eaa0730f746f8503787e6379a81ac3ef07ee3842343c1cb0d0d3b8613a8ee0a06708ec719503198fa0f5463c502f87be40ba62ac24d04a23152817c3eb18e940b63a186a91d0940ae1fa83f71c3140a637686eb03a6191400580f0a04f0f5463b50258a2214b22aac6a9057d15462aa85b70aa1167e2cf8236a047056464f45ad8b6616b42414cdd821e3372810c5c70bfd407e20b8572a03b0214213500f838e403a80dc3371d75103e1b9840e993f327c03d4f158c4a3bca710c29d1e291a8e351828c9b630ccc1774c4598d604446224daf9c42) (ReplayFast.packedGroup 6 0x1bcc075830f080208941cb841903220d8427283c5259e0dcc2188410a59f367416c8dd4a59b394428651938bbe464a965c32f217545964c5885703422562786c96f12ca13544b14d798c121432395c0a11e191a266bc916486fb0df41e6463f8a7218fc344872b0ad9217642e8b73118206644af485d90ba26440cb88f290bb06840ce885c80ab014c02a82e0a593196430d8455246d049e09392c7815e0412962c0fd02691a8e04d86a300c5483e95e9221241d4b0e0268204a58317742fa472589321c9295fc4a71d7d4af628d83c30aa54aee07288208cc7198c301471189be04fc3338710a57314ac20c9224a56f085c2f192b58a32153a959c34706c54abe19292aea5630bc475652af85e23d62145c0a3085a0a2a956cee50639484e2fc80d91d1a484a955c5f90a0a4aa620c846ca45b174c9164e7d897634c2377c5d31cfa3a6200bc6ef002d4a9e73685f70c0e113a805c43720154a96218837307714a8e1fd8e2283bb091c0ee85729e6f13d479b464d80561932950c51321094a7e2898574a51f4a3c3694d03821e340a8aac39d22a94a762e58eb8a50b4a1475c529b88b64a0a94ccf9f06394a5e2e88e7d1ddd4a567448ef2a52740549175291866a4a2a947c6bd25154a362dc8ea6a5170a7c18e5289894e499a943cef3250b02f4941c39d08e54a0609c8eeaa4ff0c3c09a527d853e188a93dc6a9053e45543115279854a0cd416e5027a04e14c2003c42b000d49de08492368a8b133c2a25275810a1092771c0951dc541ee304907a9ec7024c7b14e398bbe38e239ec10d0e7918560388614a053014c8144d2587d200bc0304003821e001c1ee81d31e22004c0018d24a4e700fc74e509fa13e3bca938c0c31de549be01e806c8f0f0cac3c3526d8a56447c1ca526b865617ea934c29f24cf030c75b519ba33648ba932c4d51d31498e2ba8e470aad49861d48f50875f0ebc92fd11f0752145429585bd21b211ca818d0352061497608083c70921496e2fc85a8a4b312ec207525789922ea292ac0f705d5494e14f83370c493b562f1821722b1145628a8ed4800b025400243af875e07fa928c5bf0b6e0ba2927c21303bd47962e391e4a49b151c2e1524b865206fc0be5249899e1422923c337111549162f18552a463060c0c481788a2f145c0f9852ca43744ec90d8bf0a3e348c45c3505da0ba47c21a9ce9306a5490e06c81bd0a12062c0ba5241855620da855c33721563bb291fc4e10e1548f606c8eaaa4770edc5f44fed84960d3a6dac58b0ae936ce1258f309b1f391c8bb4d898bf205f26c2cdb31fda3612652cca51b6a32ec1278d8e994b3294125825119653296652824d1b1126be19c8337135d48e619b831ca31f16e48c751778aa247bc79c5167a3de45da83cc04d0a55358e8b38d6299fb00d483c4ce786ee009266eccfd19ce337461d5237814e03c267ecc53188e045467e4c538212042c62945458866151291ac2eb031a0b9a312c625057112e635e873909720c728f2d05d23c948ce0a18177030202ea7d8c5d31f6148c659f833515cd48be19b8350a45b43c439b8fb0a45705142614fd18b8e3f4474f521f8bc648842e15201a402487a914c33714fd489e59484d7162545a61ba92229c1345a47045225848e15e2067c0cf0049488e15682af0049488615882b30049390e2e38e428bff17fc30285cf166e0cdc5bf4eaf8b8e3aba90fcaf7067a2a7290ecdd909f6359a90dc4d71791486619b86031df20c7a909d21309d1485e7fb82d3055a009290acdf50bfa3762909c145036205da908ce35004a0344237520f8bca3af2906c0850845482e07e82e4a4131704173507d866e41f418f4a81866e0ce45405207866e0c6a902c3351161468e8d188e109b22352901c8e909a2237a900c339066e2a328ffc33706363be430251fd8d6a1d62059c0b3016a170a8e8c5c723a147ee15982e6a3f30c0c17351f79dda0cdc74351f5853e0a7454251f3866e423a8f8c5c917c53a8e2288ea2a3df17842a7448b8922063c24551ed96822a3c07688b2a3d7171c2e58be6a3d3171c2e68ae494eb156c2b28a74a3cf182476151e58b9e2f828f1ca0b03ca29da8f0c3750791477e53d856714893dae11b8f6b046147762ae8c28890b17442424e7589b239d28edd1bd0599476619c834e9ceb114c73a51d7941a079453d51d5899e141a259c1e50ba643cc8d3829d0d5e12cc2da51d3888e3e2a8e8c5d10ba62aea8e7d0150c010dee19c837b2165472e2ed8e72a1a3472c5e68e8d1e9a43428e5c49d0942472a8e6c8eb09422f328e5cba3233223aa8e4c499094e235a8e3c5bd238b11748ac50558a364152794c39d1e51463628e918c9b6344fc01244858dfa38fc22984d9090a180c0758db0a35b1c042424ed78b8e3b5a883c4491fc53d9630791068e4b3bbc7b287588a533b6429445b18e4a39e415f82b9017a16c48d68472a3030a748c051c388ba11ba8e0ce35237f0e5c23951bd83da07ec01243bf8bc6085c28d83bf0aa5094e1408252a377112421351b98d321b4a204c06b081146de051859504e63b2a7c2c5cd1f0946d62e985d917a91c56047871509bd46ce55f833917e50206040817ca343182c8d051b1827205da7f8c3111fe11fa63f485b91d1546be18a85f4a35b0e1c29451ab89aa135c5e351a989923012795c4d51e55))) (q (q (ReplayFast.packedGroup 6 0xda282dc59d05313d7e19292b0976f416c7af8bb717750ef629a83bca5db00bc1f492eca05314e477046a584e61912007c42b02220f6423e9029001e1a92814c11107b240a2926c18906c540a623e90288a970bfc1b145318a2614c22a1c5430a96170a2a0c54124994bee04c811b00c140a681483b8a5f30dd411f52f78cbe1c2425552f59f5e3c2a979c59d089d4bc628c856f0a9d19062ca8640802b004c00a80f10cb60832977c3811c9d4bb604e80628d2b09e412086950b111a1e0398686a5d7092c3404f4b9e960832974cf9f25154b9e9738c7907ba384a973c3d107ae3202972c06908194b8e4cc84cb17f54236149908ca13342645bc4c3398662ce419a8ae0a5c32b6c5bd8335166526fe4df8a97067a2bc24dfc339066e2a1a4d8cc3306720cdc54449af935e26c44df833d13a926be4d789bd066a2732902c88d240a230267dcf870471227667d84f319fd2236446889c989b35b4626811319f147c690091f0a5bf38dc56d52dd952a0cf45774cdb8226046408d8cdaa00b401444d52db866217ea96cc5db256b162c95a46a58d4a40a496bc013077106de0db8506a48f06dc284488da48e22324dbca17136e07945655229866e0ce45424b5d867248a258acb15157a0cd45ae52d58c0e17bc96b844b0b724b5296bc6070bde06142dc8d7925ab3984969c18b1f494b4651e8ef315fd46462e89190a59f46f416852cd87ce386288ec45922394b0e36c8efaa4ff085c11b52599c6e3a04719435986b241da925c2930b4548260a98624a3370a7c8cd50658b764192901c151034d3d9e1938f66a04f0ea481351ad88ce342a58bd1ad162e473e2668942a35b132c2648944a30b261c2668bf2a1cf254c26684cb16bd426e0dd80d90fa1423619581f504c940fe19b91cf245d030615180c105753c0619b928f245d1ca678087289f1f29d4536855f14dd3d5637387029e3b3c749524f4585261cfa7a0c1bf0a11349604e8d249e0f1af47754ef1910e079447c4e0d837646126e2c3390ddd36d68d1920311e536362f182ee9b0f14642ba4d51860a3d9269ad08d0da534ce19a8e33069e08ec8734d0b898e340e0c584c09a0308c4119806b062d33d62b2899299c31164652c5e501fa124264cc4d5204132262e891ad0c0531760538f0698b311647c74c579f5e3156025846c988b0cf4152831a988714646da4c4185e63d6213dc58b1ec1084613d8210987b11b461dc5b9241130ce5c08af3067a2a62325c0a10c95213e71983351de1212617c821704611bfe35a86ff05be16ce2d9848686b340547f941e996b2426c5f341af9e8a1632097c03304a207a4771402d805a0182005c00b00bf1844724400b8d9a024c0058c33035e043c02f8c3d03b9043e622811b021e345202fc849035e30cc308812f02ba024c00584eb069600cc427824f020e012c2fd8359064a03a400f824700be3172427c093109e01e2424c1af18660574049800b069613ac4248c3b032a18442848d51187b04bc0d7810700960b24074801f07524b0a424c8490236043c68548499092310a61dcc3b03bb077408d8d029877024c793884f8c7a19e40d54849822231820eecc590222310202fc0290236017c68a41af832a024c005815d025e30cc1a584eb035e19d431c8c3b191230f4427861103ba32640258fab0d9a338493f88491c5a01dc6528c5518ae0f846c64c55849a31541f08d8699c31b343088fab032a024c005812f1866213c0258cf5061e338267ac13519c303a400f824699bf007c0744c99852e0ea481f813510b2159c42a484f832a18442848077109d30f630881950a1230f42728f0a991f02ac0784c89812630cc0ca800b24fe057461e81950c22142403b884f109930f60ae8093186606540058077074649fc0ca8fb30c22142461e884f8316213a61ec85510b215943dd885a987718440ca84190a1930e605980e8986f02ac09f4c338c2206540c78508909f0ca40bc474f9f82091a097c09300160654308812f0e9e045c284818f19b91d3e049815d025e00c4275834b1e9206ba097c1950c22143430880930016057403b924b032a04bc619884f00520d2c27581ab0e9e19da427cfaf032a14240c78c3b109e30c40888c3707f62132619c1950c2232247d783cf1e16024c005815d069613ac0d586750c7230cc64c8c3698670d2c049815d09d6002c7d78195025e30cc0d586750de601dc9258c8f1872063c4274c39987a106421b92591871323e1a5809302ba13ac647484f987630c4088847d109d323e0d586750c723262619c3cf1e1630cc66f83e119c132260c58508882311f4255437987f63c2a1b0c0af1ea9083e0148060825f1844284818f025d082e23e88c2835b0a9418e40f380e601c464740ef8046008415a8378801706543088509031618440ca92cd020e002c286830f0a120d2c27580f30452107c0778125035a19d431c8c891a0233d40a881dd806601ea079c30f1aa103be3088509031e04c2005c611032a4b34286830f0a1210041a584eb035a19dc33a86730cb21a0c1b08f4101e603bc23b800b002206441b18225052e0a440c5839708320f14208820f03ba14d42c641dd8822014c0ee820b1b8a09f413d847d1c191046699847d1a69082e10586db082234ca1b0c611259a1434187850906c235460c88362882310c421c8d5086c3) (ReplayFast.packedGroup 6 0x253a88bd147222e448e266895ea22f11dc266894f12760a7c7a6896f09463ae488b8ebf1c5e3f4a88cd3a5096211dc900911914d22ca45b88ad123ea4d14267870b1f5e04e405e9298a233446489184b108ee13349d4934712994ea64a68923268a24e249ec4cd12794e3e25184cd1e9a25423a9caef08c2130c2678fcf1d5611b405e83770ea63d345a2938f095222da3a9ca31053e2a5415d833d0ea61a9a273c4612752139c26153a98316061c9d3c461091d4e964d284cd18354e8e2668946a62713344a65291a626240a740ce811c6d445e26693a30b9a17ac3a186bd222e253c948895ea22f1334775911712794e8e493893b219224a29d0c33503594e7e26689112692244a8efd0d723bd4e7619b833512754e6e2fc8ef6a73306749174d659aca35842c98d7e9acb165c2c88d64a41348248455397832e466a864d0c927113e267c48e9ea72b174c19e8ed70bd6133c3a1870b0d7a4a029a2c335054a4d1483b521d8ba604e48d685f9067a3bac362875d1d321804267857d21f248729c9c3390ba617e435386a91c7e1b4c300834f272315f414085a2a71f11849c68ce11a0641843d04083810603a29c6d2031f5d22f647788bd033a216290ec461243a1c2a94ad29520354e2e0f0908aa5c3053c91750c5866e3b5a4dfc9bf25c1138691f84e121893e6e09c8f9aa7130cdc94550d5a1aa265232dc1ad0636323c32d8ee0a70f114c26c8482a70b0cf47775383867a3a6295ed21b180d480e06680dd00493a4e0d08e92801f028400751098ba244228d6c4132359119e2de8466881f10c420750f58c2243d27a0c6111e8139a63078e68841f02441074f2f852a3cba8dbc5e12579402e23c900aa0bb179c82e40f380de03ca62bc45918ad17fe81085fe8e7b029c39e518f885e46da89fc5db0a9d119e233918e9ceb174473a4c53821a314a82ec5c720b94186158913e9dd32e245d084d7172d33ee67d82369d3b012474e4e0f8126480a63dc0e900961fea095c12b24dd20b61cd912a868709fc1a14079812a20b403c4c758b7241821f4cee907d231d41f683e518f531d670783f318e90fa61f48e10a7031824282537f81c6034482a4e93a45e3a4c9a5537d8602396a9bdc33526d54de675385b91d41436623990cb21b14dde1d49148a6eb1ad416e475581da4dca205c40d0eaa102a84ac451212a0ba29b9c33d054a4a5a9b8c32f1ef54dbe0ce8358a6db18242f9536b854a3f6280ac5d1066e3bec80a8602a6d3064463e5367872611b29b2c0d9026d4d8e05e91b0a17317841e090b8a6c34b0c3a55089873e42229afc197245d4d7610b90c6a6b70c54736535988b245e423653579c3242d29aad2790d0238ca9a9c1971c7a3e26749922e8a1718342854e198c1a112c0c2850c87d30fa470c4c4d864e183c6264f65864e3d940c18f88a6a316342b9468d80e61a3279ac45b09c248fc79a8377243b061c24651afa43a376a8bcc50522f214227acc5dd235d0b8607682e085ef0bdc7ac4e8f9d1e0b729a7c2a50e714d3698085bd1f49047e0298051023d4d2619b8e9f1dae1d2c278934889f311bc05e84f923354d2e2538e9ea6931b6491753458dde1d5c3ae86a90d7a1b649a28ef2a68f133c278870b02723c029a2d22f1c5e48e29a1cfdb1d3d4d062518e9ea67f4bfc2a7533d9d160c54835533b893240ea99cc3371ddd4cde5df8bab09322e5299acd110af1492e2b38565177d000e21580029087045c42145d58c0e492a2dac50f0baa16d2999c45b082e342a022c513260214c47fd804504ba021a299c39f0a654cc603b824d1b090e061c083c49eab10dc27a847907723d54255532f95fe0684574532d866a0cf45a74ecf822e1cac76788428c9b02a432646cf88661b3a995c179008605da85bc0b5216d3af617f8ebca6530d1c905532786124c9606f932388de4b3e2e0845d08be4b3a6d8c2ab248236c2681cd031f9d3ab617b8eac9d7b178410b8ebd241603f42e08191091d2a465408a90a3bb15e420e8268a057486c60d4bb7976e40ac8ee85690ac630728eed02b23ba308a915c4e324554c860358238a3bb148c81591dca63f008c123506d8c0e41b2936cf7f0a5d0e5622c845d1da907fe936911f1efe0e540ff4e89a1e23a2485952b1875611ca17ac325255e012495840db85560bd406d82d0a6330cbc0bb515da632171c2e48c010b9a2b242e58bcb22ba4c761e082170aa145762e3915d17f615a45d04133809200fc099515d8b8e173456485c922ba300298cc5c90b8e30042c59318a6370a4c78b53198b8e30142e48c010b9a2b2410b85c70b9230042e58bcb0b8a15942b58bfb17420f04808531785e60aac10b923498830cac0fa8c40a62b008400e80e8a62726840618a7aa623111c2134dd18b22164c6e8530f89a22f9a986cbc509ae2fb2973cbef23563012469c8d3099223527c9c39d084d0ba62dc85c105d131f630883291f25313614a836487d34b9c1f48c7c8d0f09d4343410f821e3132985c29d24cd3dd61968f74a613027c765530785be11ec74c466b988a3bac120866b027d4c1619e82a501da12847e853039dd60cf409c8f9b1dad43de74f83390e96390c36c857d21ee0d3a980c4170af147068e08024a5ff16fc2db82e6a5fb07e4812520586523e0a352c09f0d492236446920506720cf444f43698652)) (q (ReplayFast.packedGroup 6 0x2f487f5401973e23142508b88a01b0cd40d0900d26d54ffe2b288cd094e2e9a9feca7f1382440c50f53fb9f824f629fcd16d14794fde24c8954a1ff1f4487f93bea7df4fbc52253d9865e4f629fac06d04694fce7918234a7bb4f74583482181ca20829f8d37f0a9d0e562de8394a7df07944f15243a48603640de8475083e14329f6c4cd12d9155e79c8556a7d70cb42fd4f15832e030c78a53e9869e08ec14083a6a7cf44044d953e5a20229fa9f1cc41154d498e28c92628e1b0ca438653e1899a2e5a9efc291277d4f76580856516094f6e0de87d0a7b3021413453d79556159455653d5969615945a653d3810a05ea927c4bb171144869279120a7a300943a3ce35234903860b6874701d1033e07080cea79f02143e893cd82fe05ea35cc60d0d7139fe3088e7ea79707849df53c9a7860b4a9e3c4d71bed41068208e72a78b10ac1dc53c38b8211ca701c1a109f936ae6d5853b1c053fb619a8fed1c65099619782649a3f10e468f53c185024efe1978f94a77b183493553bb88fa368a9dcd01f0b7a3e42694c4811a51347621c8d1ca76f128474f519580964652183c0df10820c1a3a7c74f0af14ed6152829f142d0e8e1d18f50a59b15f47445127816611ac74e497392fa25cc26c89909ba716442cb8dd2a15b2cec2b38b06949329248938a56814742b466180a3196d42b604a80971b91328e1258ca29e47010403643d587aa4b32705c95102762d0a64ac06f00ea325221cc439090211ec6ff44399c0211f470543bb80ae10e41dd438d80720e32231cf2308c642b29d9c4d11bed4e5e28681850a094a46481929116762e0c53d9397185d4ec65978b77203630929d7d26914dd09060e5827504814eb629082450ae93fbe1958fee9cbf397c8f753ab80e21b6a4afc47b191d150e4af8543129d449e53584d9149539068938c0e82eb38dc72090b2819303240ba4641885e19029d4ce270b26373a9d2cc2d185e4e562ac8c26a68f0d246ec4e639cc6323a956c07304da1912927c4771c122ea424d88ce996301cc0378cb08dd3103c37492a490430bcc4104f758b82117422f91bd1ee9448670488dd172612945e94d1b88f211ec68d45bb8b7616fc2a74f1388463c4c210492383c23bb23c5c2450a42493a0efc24503bd160689085f926360cbc95089970f162534193895d0656248c0cd897b049226849a381e3134a17449ca83370d4e1aa471f8ee50da61804798922f1df6160c2c092aca737117c0745347865e0c9c4ae832b124625340cd897b268e2692041c45f01054d1e77686a71c7e174419b908b0c0604e425a84cf20ae261289bc13924914486197898f22424bf49a39136a72b3bcc05e8fc5272944de1978997134244dc75993958ace25b29a3c5f905263f82890c32f133a44e41978eb312da0cbc2ae9121132d3a3e7478350a51f132c52e4fc7833a04ec7174ea58996296243ec4cd10fd139e264887c8337066c75284e7065e4e6c89c4e2f866a1aec9d0419b9d4a139c193832f0336439a2f4c45908da394c670419b89ce413c9a38e2f1f8e4a3c2668ef30d4e3b9483886a90da638fc1248477272a3a942b58563274a12a42f493a9252a466c9c483371df618040cd813b1e6209b421d881b1d954ea656988f31d7a30529d2c4e7209e4d1c717928f1d72132c8ae528f9f8e3a94197928f268e413c7178ef30d5e1d2c7e38ea509ce0cbc9a084c923093f1e273832f1f8e13347a684c912c54e5677986af0e96197471b4fc7a72a3a9419793a509963f1c4b253a5a72a3a942738fc7172d4e5675284e7065e4e549cfc98909962faa9cec58b21f14e5675284e7065e156c9ca898b09962fb29cad39312ca132c5cb539388b217843658faf07260e941e0918d092202bc012538f96ba2c229a3cea509ce0cbc1959130a68b4884012852120054ab604f868ca5331354862528f8ad2158c4c492fd131549269478350a43b132442852018996214a717c4e7065e3a9458b44d3866a0a9471b8ebf1fa61d0c3a58109014e49dc35e86d90cb238cc0d6834f0cee01cc136814f1c5e027c82584d3034d44662fc85050a1a133c88c4edb8d7a1ad432d82dc8cbb0cd41528fcd05761a9c35486b11dca1b4c8bd81ad06a20d3c13780ab0222027c078865b0cba157c76d514788b21b2c2729178a23306541ac4c31822230c288bc8e71efb132c42d4f1f8476361a4afc5431e3d07de0f581f70049150e9ce8f7d12bd075e0eb8543042e0ad27bec33d12513a9627285f926b124f622c8e5708d91d4e0ca924889f30d4436986d50d521d147be44e78bf21384193832f2736118419584e70bc2179488c91170ea624f475284cd09f225242b18f4d127d13e627c93489d4b4e7c25184cd123e24542ad8fc7123924f63a99117064e0cac197939b09ce179488c893d1d4a13344944ea5a71e4e523a9d117064e0cac197939b09ce179488c85e1228e3a945b68aef152a4e542af8753243a2dba8a3c32706560cbc9cd84e70bca44642f085b714ca4214891c55b14c53a968fa9123131624c42af898d1d564e4c7525123a3ea48a42309123164a3dbc2ad8b22a247448c779919b0d4e054c956512382b6055c7805117864e0cac197939b09ce179488c85e1222e30547a685631755445e193832f22460c9c195832f09624e6c27385c50bca446488b84cd273a) (ReplayFast.packedGroup 6 0xa942e6835106b240fc7488e2f1d1e1b4c2ad843b08f604ec35e84df188a1c4c770c6831dc13ba60ca90088cb71af432d49d9827204ec91f8ba08cbb2ba449f90c115fd0aee15d920501dd185619e8e9f0e861af451d934322063cc40f0861513b118ae0df90068c2b08ec79742bba65a03bc7ed865d0c560aec30a8b450e4a2d0474688b3094e4d2c404874109aa3bfc5a14615854a17344aa86151f4e03647468e8b1d5611447ba93f922d23ba426a84d917153dd67ba8e8a9f4f44847d780bd01ca3e9c4638879252a13d48cd4fa79d2628f47e6811123351856152814d1c6e3e2430a8fd30e8606540848e930d521af49689239065a03948d8495597463a4c39288c392aa232215dcfdb0c560a94077932d0cba17343069243118622cc9828b4108b23a547d786cb145a02f415d9178918718341528fa703ae50ac72588c308b23ebc36580bd22f2133c3778359252a044443c48c3a812430c43188c303ca48b423d91a6a1870a9498289d703ca42d27d3c8c9260a2e3422c8e951f5e1b2c51f80bd1f4d18ae077932d1fb61974574862b15fe1c9457d8e8d11424cbc95f462b95d21734306924311424f542508afb08b23a547d786cb143e02f48bc829d05770aec267862b0d4d19765848bb3169e19745d590c3094e4cdc74688d0a18738dc8618743032a068435e88d1035a036409c817726320cb44f29103148d197658482a50c1a490c468941709422e5474a8faf148e02f47e6865d022207943125417854a17347e990c301da04245ca8eb71d2a291a9fbc2a50b9a1acc3ab927905be156c300820701d64f5c5d24fcf882e3f3a85ad22d0222189230ac2a51c6e20240ba8f891fa61d0c3a5843b0d7a1b6462292391df609b430a448d899e42d20ebc80903ae3e221e1c493091a0f0c3d053d5a17e3b5c0ebc19503ad4d861978e149fb74cb40778aaf154e29fc5478fdb154a3a4c392888f1d1a2a827edcaaf14fe2a3c30692432856284c8288fdb08b23ebc05e846d1f4f45e4267929483af133c28540ef83ae2efc5568b0701de25b42658b9f099a2ea41578611224e13844678b931e0f03b4152833d26c23f62157caad169a3bfc35382a525a6065c0ad88cf05763aac06f8a4481df03bc0eb8b07155a2ec45df82af148a4f5407781d70992017c5d442af865203947ba83051f4e11cc16a82af055a01348e040ef83ae2d345db8b07155a0a945d88bbb177e0cf42e9942b148a03bc5cf92d31dfe065435386d11dda0aec77d93ef017a164c98c8f070c0103be5228b4d160e2ab4152833d27ee2e4c22c8e8d1f5e315c2f0831701dd4fde2e993df89b2114c8b44f0782723c1c3ab53d5973e3bfc3538eed03c24f7c9f74eff867a38fc7728eff1d314e3e0769296a6c31acc37786bd1dff133c77f81aca60703b426c86eea5a70d6471784cf1dff04e482b41d783ae3bfc9699086a24f116c89352d38aca4a0626593331739449e96990f49dff075c9998cf683af4f74925938f067a075c77f856500be2e9c3928b911d1a23349ff934b101213243a184cf173a1af494090569dff0cf402f8ba30e4a2e3422c8e8d1192433c9a5874309921af49818b9883af4f749c7924b176e3bfc89393d50aca477c152833d0b8e075c06c8e8d247a11bc5c88b9d08a213648b4c6630a4a469a0ebc317119a4c140eb8b90a24f4f745db8eff26c2449ca1093f71745449e89380d91d1a06f4237924308ea16e42de845d1b12011c8ac82152421449e18b940703af11642f08faf18ae03be36580ef01a2122c9bf912703ae4fd278fcf1f1e61185604f86149dff4f749c78bb724963bfc1928307060a505c2b288cd260a2e4422c85e108da3ebc62b80d3091645a41e191daa82f3bfc183938f27ba492ca15896711924c145c68459282e508430884e11895505e4b38809099e132c7c88b989dff4e3c9ee924b067a3bfc5db82a50b9a50aca0b90870aca4f5434394311d1e0d6481f8e91040e133c2be80eb08f6397c5c85431832e4c9c4665417a85633dc75587fb01be4f8c79a9416a8570394a15436d8c220db2343c33d054a171c0ba8e3721861d0c3a0874b10121af435886d90876311416e8efb013e1a1a9b0d38f24962ebc5a381751c6e164c9b052c385124b0a9b4c4b510113d069b48f40a1b7436c5cc53d78afa397a9c7d3d7154d492e5d9924b17794cb65ae8a8f16ba4cb45744b5da71e0cd45ae8aae8aaf155c7b053e189964f82a17c3251f6950b62668950a8573dd4237542989422bea7edca13136629fca1481e51fb550a6556888f1c7a2a82a13ceab173149c644792711425509671a846ea84725b442684a712c950865d890cf1745507e2658b9ca7c7501c9f1541d832e411aa09d05711894f8e5808bb1175e2d1c4b38b8d119238f42e5819728261d2c78186d905120d444ee833527c5506e2668ba6a83313345d4541792ce50562668ba2a8272ec44b38b8d119228fc2e59268a82325442668b44a81f24aca06c4cd15492bf649f84cd15fd02ee05d92b100492a8e49584cb1545080649f84cb15f907c619584732792117c22e820103e200926acc4cb168533de4b38c4b89962e620eec1dd189635640898cf6989707746254efd9dfa05ea1b4c18906d1502e2648b42a813291443c84a11471501e5d888c909422e32a02c3970049500e8788e8503c2)))) (q (q (q (ReplayFast.packedGroup 6 0x1c94424891485f7085c2f182f905f62ccc26b8eaf1dae21262be8333267d0d5e22d906121b10bee14f85cb077e085c2f1832905f217ac75b8743017a1aa477681e1109208d4034922105ce0bac1ab818702ed04b6130855f0cba04b424c89631aa104b62f3812d23322eda096c1bb05f6019c096496385f6258a096c56b1402132491e8a5880cf085c2f180fd241e0354033812c9403085c2f185e71ab2078411a806b249628045c64d599ab22f749a18b0c9ab3085c2f1933b0e861aa47768b3314031c9448a83330afa16ec78d42618abe1974130905f14da2dd46ac88f5094e06845008bd71db7179c57ecf4d176d28062af85cb26763c0c3a1828105121aa457e8a009ab3157c17f8e8d17ae12642f38bb700d6172c99d929d0e8602f43548eed1687078411c82811e06065409b4353a53a132405e929b16c109862b5865d0bce184c13082ff1c163b6c5a185c709920d4c5788a3316c23ae405e929a86a73a7c3a586d906a60cdc45481a1208e392c4e34b438ad6382c5998a7316f623ec0d08b431e9a2f725a1c5cb26763c0c3a1828105121aa45038afda7963bb2130c56b0cba09847058edb1d220ccc57e8b4306a635645394edb8bce4f749258b471d262322748c2170bc60b9c8fd83bf244201a470cd27f046a07dc14c4261842e19741308c3b1d15255619b8e4284c315ac32e85e7066603249ee924b12aa2d1a064c217077e01ac93f82350306062414c8261019207da705c5e72842129c24c88d717132e245514d59834213e41a880bd0daa1d1499d8faf17b90d4e1a981a1168535467468bd699c33a7c3a586d91c8631762c9834e97134dfc7d743539c863a7c2c98352968723ec3928e4311ae15f498e4afd96f62bf445c931d094e15f47214afd96f61c945aa40f780d6036c07b48c585563d7c4628aad815e0baa07bc95101ee0092551c2172311258e10b834701f60b924a8c21303da08d206dc1fb01b524265d1856b1815197632e8908922b135c24c8eae92132624265933317d523168de92ae90130f04670465d899a1324999897e8cb70c3c7a0436d861e0db230ac10918b90c1e0f093c081df03bc0eb8aad055e0c1c4b6941912da183c58382a5177e0cf42e98bb109962e7c8938e6909c2233c4f18b9301da50bc5228fcb21e50c1e0779205055f075c1578ba927da075c1578ba9177e2d345838aad176250ac18341a3867a499426a875706b240648d386bd0346385c7194307948a13245cf92d309e240648d3828103c24efc9f742af83ae2efc183896d055e2c1a183c30703ae2914077860d177e2d345838aad054a2ec419e86152486233c72593ef2169185607781d7177e2ab4583833d06920c1c3069243062e376a183c1d7177e2c1ca15896d055f132c1578b9e8577162c7dc41d7857603bc0eb860f0cb61974183861515fa4f8477f8eab0d4e02f42668fab25a1185618380ef0576075c32d865d0c2a183c40484cb118a3bfc89384e11d561a9c05e8e85285e5022462c60f1c3243d49ac94009013183c100912709c250a4450430781de0aec0eb865b0cba18544b3893f0cc22594a118307122a0c3c7b2890921e613243538eff12c5198630782971e2d18563078e9f0e861d0435e866112a20cf440481ad099e3bfc09d90db0c2a0c1c462930517124d642668d5892a32c0457e8e69285e4ff2330ce9f0e82183c49f8809099e198477f8f0c8cc343d4426930526b2258232ec65b01de075c15d896f1f9a19744b7860f0cc22a8c5ca466189422764468465d92de183c5518951066625bc5ca8b431742449c75588d1017a197407686611dd204725a1c4cb12dd19763548fdd0cba291a4a8c96f0c1e2544551c4e109962e824a8cb0912de25444ecc1c1201125465ca82a511a23f6407686b30d521af47ee81ad148e04e409d8ba120ae0c140c78d148cbb0c946a8465b8576503c07782bb03ae2abc307865b0eae197426790210afa3ee232ec1b90a11196e354892b14fe183c55191271f5649c20ebc2bb01de4cb47ba89d903ae197457e94110b9a25445a1865b032e06744638e0b099e132c3018b970eae3aac35480bd01be4b42705c65b033a0a942e68d591dd61afc36286bd0d6a1d749fb93071715356609c813b20ae2e5a32dc2a50b9a0d441ac8e911e5e3a3c369855b08f63a4c32d4b43854a17344b290c11d261c9427a86030dde156c3ab8edb0eb125464b38ba3033a3f6a32ece9f1dae19743a187410e961af477f86d9035a3c3409d8b4327322e5a0ebcf750b9a4cb430681d71c160a9477089511ab2133c26586030dde2d0c3ab84e11d561aa48f680bd01be3a145164d598c1a14242828ffd1ab13b8630684eb0b9a401c7708f2f032a142426786031f4e1d5a770c2a509d6173486081950a12133c30190190dde156c3ab8759013e044435e86b5034e311416e8ee10ced430615285cd06b240fc7488e8f0ab6133c2be80eb08f6081c4b48e5f12c1401e7748fdb9c5e4b4c86d4e0b95d21236774848d06b1075e3068e9f1dae1d0c3a084cf0d7a3f6c77f81ad03ae382a7edcae91c7642fa4eccb0912de27647e6c4cd175527665a7896f1dd20d4471786d30daa04ec4ec86a90e8a2e845ca8eab1c7a234405e80df1d0a291a7d3c6bd02a606b27bacaaf14fe24ac547940d1eea3ba49174f758da238fc246901a9e5f) (ReplayFast.packedGroup 6 0x9c474882f314ce030c2aa812103ce079435144e3899a0d860338565042e03541b084e305f2312c4c6884912f1312e2b28c4a8e03170491083a51f01120e2e385e3248a153c1d8857d09061c048104c4b86520be410b83bf01b62e242be8e4306664d7461d92ff030e487c0d9932a89c70d84033856501aa138c4c6885912b63a4c4a544e380ce159406d8e9f0e8238fc5c4857d09c62dbc8848b589713085c2f1854f12a316f49bf846e89c7036c7218eaf066e2c9c26b8b1086c30354033856501b604b460c8be714fa2cf494e80bd253646a2177c7430e820e7493d40db81b62f4425088ee81b7129c24c88da81ab178c10b82ff10260efc035823503ee49fc4b1829880cf03542f38afd00ce03542f280db175e085c8db82ef132a3af447b84a9184a171c1b08b77032e3e245974361842e0be446293af165d0bbe10b80f701a9019e1b080d501b6019c2b582ef0d963cd462542ef85de0d8676d80d485df03542b580db12ce085c07bd1b708b23ebc62b937f243d036e50080d481970bfc035895101b603dc065802481ab0354177899509c60d842f38eb3176d032e0658ff486c30bbc6128b8905de2f641b088f70942178c2e580d5132a338410b82f9165e49a453782ab118a32245038bf699c3265475984e297130bbc1b088f716ee03544ca8bd9184a4d4c597446781a600921b0c2ef08ce019c06a8995038218441b084e288cf0bbc06a899508ce138e2658bf688cf0bbc5ec8d51175e127410b846719c229bc81d87411c7e2e22177c55f05de03544c985e7176e157c2658eb317e90bbe2b580d505de342a1b0c4e30a110bbe2e582ef0bc615ac06a85e7042e0be46d883612496259c9ee88c9280e49a451f82ab118a281c6448b98940f119c920436185f2085c2f183bf118a3acc7068eb71d4a281c2508360940f3ba41998ee1140e2c62770c5cb053e3b82774c2f9042e172c2f182e705363b8693383609d6f172c53988fb1666386625092689c1b178c4cc885512fe128426c8c891d5e15f42dd4db192c60bbe2b580d505de342e4ba8b8d1d66132c5e142ef8ad6035417789671b62342c6254db18ad603542f393e29a17085c23385e305fe204c3fd8eab20c2012c6738d0a99c3178c10b82ff1026036c6d84c8989b2114c17382eb066603ac64442ef81aa3acc177848792ae132c5b042ef81aa3acc6a8812d05de128442a83618996238a177c3bf042e172c2f1903b0e821d2c37e86d919c20ccc748848708de11b41d2922106c20bba243c5e308a216f42e0924505de0ec4075848699c333841a88999032e23ea6acc2ab05e648d26a8c3bf042e178c17f806b102638626a0c2170bc60aac17982eb031a3a42409c2b324a90bee77688131df5035617d85e7176e019c82e80d517b230744848c2500ce35445fb84d91a8223dc2508e3d1d5e1d0429b86fd270d354691e88f71aa220845374d519c7a1d0471f84a108b62e2206ac55f17ae3084484855f16ea03546a0c1bd05fe01ac9b240d591ea128406a905e85f7019c48482fb025a29bc10b8bd91aa223dc2508e3d0e8238fc6ac8bf71a822fdc705c3bf06ad354617d8bd900ce03245d7849d20761d0471f8d591aa22fda6acce3f184a13649d84d51825a29bc10b8d4188ce2e265bb8c25165e4ec47cd90c885f7019c48482fa940f136476b4909865206fc17c8611068e0d9a17dc0670ad60bec2f389092496501c5a380d51601242603382fb1212085c2f183bf140e2d545bd85cb094238f41ab874117122d82503c3bf00ce0bec4848a0706ae04b410b8d41094229345868fc5088e02f494a81b523a935062e385e31d3e03543a08b0d16322e2637e8485270e0ec48324a07877e019c17d890917ba172c2508e3d0e820d5c37e8bfb08a60e747e28447203a100c50383b1084e0a2414c848302ce12d46a04909825a15ac44088fb1192235c45c83bf06ae238c45484d90ad6232494a865d817a3f1217dc2ff04c23d0406440d5866e3382064c2ff037a085c2f183bf00d604dc06a922101923c6a033c65d00ce302c484855f18122e240338c0b0abe30240968a6312120efc2f18217179a172c17d8b6b05f2258c6078b2311d60a7c2508e3d1d6e4d0c3a080bd03c24a6c11a8beb00d2488424242fb80ce19746058c0f21a2338419b8b2280cf019c410865c84330864922412d8bc64c5a033c12d14de019c0968c1d0bce2edc17d88f7183a17242538b2f1d7202f42648eab17ed0bee096865d05f612645a142fb825a197417d8b7700d603647064b439d1a2f6217dc5c90bd61d0c354806b05fe2cbc75c8eed017a2d0a033c12d0cba019c24c84a31c162f644048bae80cf085c0968a6f0cba019c17c8c25165e0a7c4b1916110924d0c05e8bd903c211645c493f308e5098606c839508dd019e096865d16ee019c47b8c251d262cba033c21705fe09845ec80670306482a130c2ff042e2124612412d8cba2084096855f0bce09845db905f14da308447a829f094e458426480bd25362fd2130c2610cba0be4096856b0bce085c70582fb14024f749258a3f053e45849a184c9017a07845cc93f308ce11ca500c51915450bee10b826105f204b42b5865d0bce0bec925884917190bee2b58e0b05f62f745268b0d0b8e3ae426480bd1d562f0a17dc3bf0ad6382c17d913306af0e741ab48498bc6)) (q (ReplayFast.packedGroup 6 0x4de1b2813690af28045a347e790aa3a4c4a346a581ee04b459680f7025a3084096836516ea302474988f5066e1c945eb80c918b22eb426784a321890bbe1c9921081ef281c484855b06ca04b403382ef164a2db460a88ed01ee12847a68bce81ef171c19b8e430bd615f43a586d901ee3bea177ca071212156c09682ef12022ce42538f4d20ba17ac3a186a514f20bcc95d84cd133d1a9635491550d490bbe2ad812d05de129c24c8f4d11b10bbe17785c7025a156c25e856900ce215c51393491d3e1f9c45584491e9a0e743a481a112822c3c80e871d1e06135c48a89c909fa0a0c320485785e64aec266885685df156c1b2812d11762bcc1778a3505e64aec266895885df129c2e3934326961494177485792923a4c42b4a27944e3a4c4414b039402019a503c067121228062248963873a3e2a4a0ce9f0e961b643a08e3f0b8e2504592898b1f1243240a78eb89283250499c84cd12912506587939912ed032e06f80cb072608fa484c12d0ab615a41b28b49174a2ee448488cb1d262c0a484c12d0ad2156c5d28b030ad2156c096836516920cdc39285e9171d0d961a380670c1e0be414b8f6706c60d940c090c724a20ba410992a92449236e194910c918b158c61048599c822faa1b2c60f24b60d92424c58b0b41204e2428024901b38d490f480b874a4b9239cc19b04d1119e07384668e031a8c237846d072e480a351c45d1c6a480c1d584748a37147428d44c78316131a28dc5bd0a36138e901846e8973250426c8942890b31542374483a6ae019a22ace3b06a1114e30690fc877f183478b436185261d321abc44d0c1a14140c28fb285d7063409a426191ae3a4c58640f7850203da09bc4cd12ad04b606a806681ef11242d240d5842e178c95a40c5830604da033c0671db60312064c2ff00d631640c292c480cf179c06280670ad203242b28217140203dc36590871e6a507a064c0c9018a179403385650ad2179c10b82f9236e23145008ba724964f748ef85c701aa23349ff934b26861d0c3a081e10a4a4fcc93d40d585f2085c99440c981aa179c03385650ad203245d384cd210d035603385650ad203245d38b4b00ce15a42f3924b018a159474688cd1d264f72064ca01018b019c2ad8565018a179c5db80c904c2266a064c0c500ce138c0338565018a156c8f58bdf01aa23f425080c9166903560338565018a156c2f38bb701aa0bfc035812d1336156c2b282619d66132c5fe412d837a4d92064d03b0e861d043548360818b178c0338565042e03240628d5914a1031606482170bc6019c2b285690bce04b406282f905d6492c46691df094223141308a0717390bae064812d00ce159406282f90bc6085c1df88c5110a12847598a5d04c229f2062c12d018a019c2b285690bce0bac9258b4b119a4d4c9ee42eb8192031410b85e300ce15946ac8eb3251d04b606480670bce258c17f82170bc635448ef82ab01f60baa064c0c500ce15942b4812d018a019c2b291eb0ad2179c0648357119a38649ee4357818a019c2b291eb06ae12847598452829702c40a544538186159475c839589962c721abc0c900ce15941ab80c484c3114c2f18c8909b216fc24140c992c6031403380c90aca15a4096cb9109963acc5e340c9818a019c2b291eb0ad2179c064812d24962d2c46693b709420982096c0670aca0314064812d09420d5e7598356825b019c2b280c501923acc09684cb16c904b606280670aca47ac2b4903b0e921d2c31386d906ae030c0cb812c86af132c47242618e921d2c06181970c4e1b64096c5551e060d4409081e703ca09c435140c9842e178c17f88131aa20e54237846d01ba415476a83752489031610b85e301aa019c2b280c505f204b4064890921aa24841df88c4825b24244bc40c98192031417c80d500ce159409684a11e822162096c0c500ce159406a91eb121243544a58eb31306114c35287431d3e268a064c963018b035403385650ad203144bc8b91025a032452882611c162e242be8565178e236c8f5856517ce2d6458881e9053e40fc8558601022e14943ab84b9252909862b2812d14a247ac2f587430e821aa41b08b10818b019c2b28261018a435442c8e3d0e861d0435483571a8224821abc56510b212842e583611295031610b85e300ce15942f3812d018a477c44283bf094238f43a08e0b0e0229742428a7c818b019c2b285690bce0d5c925880d10162d2c46693dd094203147c443578b9615941df845509420d5c5c488e50afa114c39c915b12091ce63ab88ad0d4b1aa414f8eed0a4a1ce222ac3bf042e1c0470585cb0bc6159481d87430e821aa41b08b1d090a2cf21b0ceb91d460d82062d03b0e961b643a08e3f0e861aa42e58eb91dda406c19b8efb06c2031405f81e309ba180435284550c35098606a884901920982424c0670aca354486a43619dda149493e40d580ce15942ad80d518221334033855b0aca03544cd80670ab6159406a8bdf1822019c1b084e3904229d21b0c0670ab6159424c84c917fa172c2f38bb708b64a1459a40d580ce15942b485e701aa2e9c9258b9106c2133486a4361842e178c48a83950afa4fc423740d580ce159406a80db06c2178c10b83bf09c62f4447785cb10920be44628b2724d2299a424c5cb0aca23bc2b48b6f1c7a065c3a4874b1e06189c36c83510666) (ReplayFast.packedGroup 6 0x132460742d5a06e15ac2b488f6859f216c26688f0859b0b3c1668ff70b820ab48d282d4a19f310c28c827b0b16363a3a3c8f9219e23aa167c1ed03f61d1c16750fd833e22ea860c6130bf53c86790855f0aca308242cc8592181433628f9030a06b091c86c4c0d89d23032818c4150af1303663b8df692133034266899690b321645818559219a2422581cb03180213445f14859a056156442c502b9606305263bd21b20564af42688be887df0fbc1fb83eb07e231da817d031206a40ba87dc99709962fe2429d21d10a5320628c911c98f304c418c43ef98f20f9c1f78c80a1ef162c93150dd965e309447b8ad7260a2f6281cc5c108ba119c1694c6798ce40e286dd0db18b540de481856711f138267049120859f488c1674e099c1240da632cda30226341a1ebcc6507ad37b686e85390a7637b286ecd9d0a6e369a81ccde9207231aa86dcd9d07ba368286cc58d0ae94356688857498f3384c1fa8c78a1a3087c8ac50c397b62fe426c8c26a06f40dc252849711b940de478849f17a5319e81b8c6907b2319a81bc3e1206d430686090c2870b16fc1c242cf88ce0b3a1ebc3d71bc925ee46e8bd3033225ea864c0ed15a1430e5e88c1909b24b9a860d1ab261e4b9a1ebcc6b07ae37a2588c3a9162142d62269396a14312a424e88d6a12b2ecc25488fa92af255c09d8b60906f20dc82a921ea1274e249708ef2a11f078412b50879262132c55f5083867a423a28bd0270752145c101813ca10340247698f2ea0bf03649ed505da51e2482810c32f01b24f3a808c3a91ede45cc35150078bf2490a7fad15316153fbe11d8c449fb7056c7424fcd832e3e227e5c0e301a23dfa7d9c0d103ed0a2e138828a9f5b112487b4fab899a303a7d3c3391fb13e6e97c83c8816f041405b92329f17056c8234f8992b606844c64989931243748418b6a9f030f247bac37f08d939062e08e409e870cbc9e74f358ba24e1a001c09900053cbe2258426836f13940db4c9580e2325278dc5d1260d02b605692c89e2f0c54098464184e6190237fc5d90dfd1cf6015873c9e1b1734985464d85024cc208cc1190c993ba622c92aa9dc34b1c082845f08e526264ab88550342262276dd0fb2102246a75cd1a508cd1e1e7f7878701ce17048d292229c1716e48e24463899a150a1c9c39308d90c9656284c9159d0c1619283051c1611b4242846f01a60e5c2314991a30a132426589909d6f1324752c4cd12fd3a8e2e091bf1c813a4649984cb15810b5623391bd05a9390615684672562488a71dc2891df5386619e936a8b6703b42d98fd89c1b01942148f429c170c1419285c108be11748ed4393874a0e4c23394249ba7374c9d44dd5842a0a641184db3a392473267ac105258e117c2374c7b97b2156c5ef4463a446476a204c4090abe33d2204c99b0ab626521e0c06715ae156c56e43a1816231ea1b6c32705220db207cc5e101f10e464c684cb17dd03e61e08409231a0e441d0802501f2118a2e5c5cb0b9a2ad26d8c5cb0b9a2ae26acc5b9231a38d26a8c29d1515350647d8895067222e20f8c1f1074a0e4c0fa92169a170d240e1819299c315442a783790ee13226024847498c738d463180e9004a0e4c09e4c6388de4d9c9014c598ab626c2625d0cd10b130ce77690f1150d26c64d88c329713156c46b4b118b7a45ac7bf4b03a61a135485040c588923d341ce80c51e5129e614b8cfa944f11642454a0783723eca4e4c30f2641075e2f381d692ab04a423749419baa0f8c631491588b246949c6490997f613445ee48c3952e2b2c56d88951d262a1a42bc4a3212520862e386008fcf1a9c3588e6e8d4b15f422946938c1a168a2f4ce370e961b640ba843b217e4c248ec45c9a0aa153a0d8c1b102f9138e288901106ea4562232c46504c1120e5148a7d12aa28da203c1fd20c5019e930806683ff3eb406881fe86cb101c1aac37d08410d4e71a84e286770cb47da42618bca49720cfd165032e0674476413789a23052096c60d263503de2b188f481973a7c3a586d90e861af419b93431b663bea064c60d2485019e2418066818b0df48a7842680cf0d94033858f01ee1a942b180c5181e2dac5d180cb1042298c06488eb025a2f342508e3d0e861d2c35e86d916460cdc9a18f891df63cc40cf8e16825b11647d786cb090a03441c99344819703dc0628c0f0d4a158c5d1836516d6262406488eb1e9a2f349a98b22819303dc06286a50ac62c0c5d140c58d4a17242b180f7018a2ecc06488fb094e17ac3a186a9099a26644108a7309922fec22d92871665032607b80c50d4a158c5d982ff01922f7424c84cd133248f427493b317f5031606286a50ac603dc065812d04c2126426b903b26921c9448a87490e961f943f188a906761c7436c81a11c0619041aa412d81961a942b180f708ee04b47a688c31d262c02096c0cb018a03dc26687e681970314352856301ee0d945a38af11e9a2d5409b80cb104228ca065c8b9094e158c1a98b46818b215c17f86a50b92158c07b812d019603642f484991d562c345c684e9219a0cdc03580c51bb917a617f85e909ae40ec392874106663a2c37e90948197215c09686a50ac603dc48484990d262c345c6819d0196132c5268bc3222a466a484c85701ee4d249d145e9a6922c32096c12d019217a242bc6a50ac603dc1b2885700cd))) (q (q (ReplayFast.packedGroup 6 0x4c141a4813b02a6055c7da82c719c6112c9a68f13030a3ba45a8440d82722d5491f895685a7171c35f86c50e8a1d742f58601055b12a4146c57d0d720aba117c8b90ab622ea0facaf10ab62bca0a5c305009e052c0fa8293045e0a342bd808508c50a36027814b211a08ec12481d906160c142c7840d051a306c5948ad110622dc441985d31c66213c35f86c50d7a1ad43ae86d324f23a64859835104fa10ec984428d881a013c0a5908d04760764182830905a60a3459588f315a617343a39258851b0c140ec8309009e052c846823b081a0b4c12282490b1e171c14685e90d7612843a382ad15651d1e71982a50d7e1af435a86d305be04441a846bb8b8e23ac4498e33054a1afc36286b50eba156c93c82df1d7642cc78d88ed040e03ac267857d1cbe23522f4c1d906120c2c18288a7094212a45858f4d055d0a3676b8e431d3e10ec3a1874b0d7a1b641a8834f013e09cc146869f0bd2496418f87cb275517a654287df0fc217a2169cb6b16e62bbc54a88b70b8e4c141528c4516a61afc36287450d6a1d742ad82df05ba3aec30082d301d6081c26793d6881b0764185840d009e052c846823b052607d4117830506121d1c3d08b3f120e2b9c0d086bb1c651e8604293130f4206841a886d30da21af471f8c45063e4ce42648ac7157604e47e747a190b6226c69a93988e8f2a745c38af70ba63114362875d24ca180c300839316cd10360a5804f211a0a4c0fa822f03b20c2c182830904760a4c042840d09460abc22485a50ade3ca2206c40d0e8e217475f84cd12751d1e76b8e431d3e133c2be874b27721b641a881a1033a214a206c747081a2be454f8e8106351d1e76b8e431d3e133c26a857d0e864ee435e8aed188a2a4a2bdcb1524524b722a6c58b0a8f1464871454181561c4229fd1b316bd0c7611d81392699052ea15814a85a72db445d934b1701052e027814b018a4ccc0ec830b22724ccc18281d906160abc184856913120c744df88c31d7e121a0a5c04f03b20c241828c4304f6162c28c90cf21f2391c20b90e30bf216ec7b6814b05a50c76a1084a90e8d0ab622c91a508ce3eba0f8c8bf1a1625720efd22f207e1b4c2be86bd20664a7a027c40703be013c18281d906160c2429f81f1055a240c5c18ae3185e2cec18e942b13410c76265819725a6300a156c2ad272a30b2156d1f10a820ab42a3855915be282c15282891df6406436986d10d7a3bfc18e84b517fd151e2ac8b36855b308c59882ad140915065bf855916f10ab6961875c83e30cac0f882ad0b1a4eb229fc1d90616077c184804f0a7e157c2ad8f4d21b914fe790853f11fa2cd456e93051e9a31ea29fc56511ea2b5459693051e9a2f5a213c5851d95103657c82a5153d0e4e267857d27710b2e02580432621077e0ef8fc5009d0b0628c85751c8e153a0efc0e503b20b1c16082c9009e0c2c0ef82ca85870e4c8f841df860a0e741618421084e105476f81df08cd0b2e0ec830b05960c1416382c3009d0b2e027839d05950e4e44684a115010b364278b168597103402742c3888e430210fce3f22fd013e0ec830b176e0764184804f044e087a117c32b04d5087e9378f230a323ebc705847283bf146410a81de827b0854119404f845e21040ec830b045e3ebc077804f027a3ebc1bc851908de07f42dc8419043e1534169832b1c8e3d3a09ecfaf08de39ac2dc85c10701013e28c84730b7211748ac8215043e4f241958e47027a0f142ba8f4f009e106c1f4422f860a14640ec830b01de0b2416082c701ce034c64082c308d6170c1658e6b083e0b341348245045d0b361c982cd04650e4e28c82151c8e151c673857a859b416c2a842cb9e7214fc7b042c383b20b04640830b01de40bc23685b9070108be81c8eb883fb11bc7d785b9238d07ee3d083c700462baa0ecd325264608bc1ce81fb0e6a0b340fd81fd059608bc02582c326ae0762161d11f00da40da0ecc22f009601b41178305059a0abc16581fd206e08e49f980231c6207641e38e6b25e615d2117c2c3059a08bc0fd42c3859a0cb4073832b03f60b2c04380d303fa03149fa806d1c6208e486a92f3084d07f60fe839d05860b3419581fb03fa0cb40738087237508be195832d01ce021c79741fd83fa4c8c16682cb0096034c9f98215280907f616182cd0596039c9fa8215045d07ee0fd839d03f90ab6073839283f70b0c16682cb03f60c14195846d0b7a163414c85751c8e08c20fdc2ad0a8207b40fd813c8a831504156c2cd06560b2c1828dd5045f039c89541fd855a07f416682cb045e17e45db9031a0d611ba815c1ed03f650922dfc41926a10b467098024855b08bc156902b05a10ab6166832b0b7e0ab481a4541a7860b42161d2cf08e508be99182cd06560b0c165932701ce150410a9327060a0a64937822e8a83146471a8541048e15d22a0c54127e940ae06f80e701a64fd47188d1121b136a629c85371b510e162e083848a3f147c709d31f20612c565958b73066a2b4a575c51f24492a065408b149523174c30093750eb12a06548833d15022baa708cbb9177e156c5d94b03960640aa1ead12907aa384c1ed8e10a243433c886c58b0d71308e5988c2316f2309c8f98c1ea06f086c11a4f219e424e92685c199032e2dc20a5d2c7029613a468543939c6a0e4a7fbc9bf18b247c2625cc4b17f6) (ReplayFast.packedGroup 6 0x3e20ecc30b0ad2159429181d703b2036e7a680da83b315a429181d7061615948f487cb0bd61d0437e93931d6607644428a67143a294473b8a5c83b347a42f587410dfa1e840ec910306490c2e07c85690a4646640eb408181c60202166cef326c64a2a0ecc86d137627d473a89ea81f3013c07c41a39c663f5493c40f983b20c2c07c85cd0ad2148c0eb873f0aca068c166851906ae3acc1c98395099630121cac3351e2a156c2b284cb0d0e23947a68bc7093222dc5f743938aca0e521abcaf5170a132c19e8b65203e4c042be823b1d8d0b360ec93331135076607c85690a46075c39f844903b2162c28c8c43221a169480f823b05020b3487341d98e7e15a429181d7034603e42ad81d910160d5c1c983c118023f1c60a43c18ab6132c2768bec87272c6c2648b2483b3156c265880b16c503e62b4852303ae156c2b280f908c1068e18580f9053a17342b4852303ae159439f8543034610244d1894b12b614640ec89831e9a4f7c4bc41d983b21f8480f41a38ab61594224880b06ae068c2c58c430a9a169411d828112a6213c4a784b92031068e4cf8981129225640d1898a81f315a429181d70ab6159439f839311260f0454d8ae515160cdc78a889901f22ae43928acf116f0e748e948938ad2148c0eb8f29082e0d5c44943939252249c49d8937126a162c28c910d0a9a407c498892d125e126494c430b8e7e15942b4855b0a46075c2308393061641742b4852303ae0c2c2ad844926ae22dc461858b1886151c2d2823b14920a0442790191455230e2658a5a916f467c518430b8aca105c4058a75146e0c2c53e8f610fc31b142be87e09017105c7944461943a286c2c58519221a407c898439392262484488890f123e153419a910d124a245c392891a861728dc51481d906164e8212fc41708c2340a0a4d0b3072641da023c44b0c1a105c2fd8e710846011c12f934d02924cd239fc5650ad2202c291873f0d9a22da44dc5650ab6226a39fc60f052a1cfc0eb489b97fa132c4cd480b901615942918569113622de99981ec9137183c0eb939d0189202e2b4852303ae021e223839d2622202c0434893a10e1334264892e8a97135c4b8421d8c1a3f842a5827b0b16146410e917690a70a7c6a846158c2a0b7a163c2c71885210671f86b11e3520c63a1874b0d521af436c90928fc31d7485947df83360cc23e5c55b0aca3e3c1e0910314111e86507910315c91d4630891468e8f179c70885691189119601084648e6711748d245b38bb216ca394d1ef19c102ee8e180ba8e27013c68040ad80a602b235dc04f0ea11aae02193d0833f0d2c0cf40e1808603822f4c17f20ad155e35e8f308a8310ec2a0454b889a212226fc45b243d119e2de8fcb08e510360718efc84c33ebc62b8459262a098407441c18382152a203c0fd02610e460c79056836706cc95942f385e63a348b8887e867702f435542f385e6128c8b6430b8276297213bc72904ed0c2613a873285e7292c24e8a3c85a709148ee42d18a32155a163c23b24b107d675b939e83db0e4426684c91305039e1db88ce81a748ec5df404f858e013c1798c4101a6039c688828d03da07d2163c04f05e640ac7d442c5a132309a157c21320690ab611d884e8557009485b80af091d0a3668882d0845f06240c884c283eb3ea406f80e70556384c2338213246a4a349fa41d9a7420c74719414b8342065c4c7404f880e076402793bd0295076618281f5009e052c0ec830b23e226fc8908c5883eb052c02793bd045e07d4027814b03b20c2c1468c2706760764184830b120e26945738b3f009e448461685d70a1e065c1a88e2f0da604e409d934f180e11447d2428d8296013c19d828d03ea0764185822f009e052c30682ad151a24e40cb84cb158e13848e886a5207d0ab614681f503b208bc027814b060a0d2418582ad055e24347da82c5058e0a9416981950a16133c83b86ef0eae1d7408486bd0db23fb467442d38ba638bc1ac903f096a133c2be93b913090abe15285d309d6065c1a88e2f06b240fc74786d30daa04ec21d86bd0d6a31149b584df0e261a0c81442ad929a065c1ac837b099e15f426593b9163d0a360a5804f06760764184830b045e07d40a583050692013c7da82c7115e226c42d84cb11ce448447f8fc3235a0d5c96988dd07920abc0ad83b719dd08be027814b0c1a49ac027814b067607d40ec8309224208bc1468adb0ab62b82146c28d055a0b4c206855b133d10360cb8ebf1c5e156c250813902762f8c91f8c0085a726640cb8ebf06ae4252156c8fb0ab62402146cb390ab62cca117c04f02960c148909175067607d40ec8309061608bc156900505a60a340cb855b12690a3681f856905190b4e56a8933032e40fc2b1828c855b013c0a5848d03e908be1178a870ab62a22117c60d045e0ab416981970ab62522169cebf06b212842ad84cf26b22c3a156c947032e3afc156837a845f22a42ad88aa83eb052c027833b03ea0c140ec830b12ba2bdc5c38a9d061222fc0a584cb16ce3f0c7838b5a83eb052c027830503ea2dec9de91210ab62e020fac04f02961834935804f02960c1489081f5152e156c54c41f5860a0764185804f02960c2419d912103ea08bc1699305035a10342f4855b12b117a618281d90612013c0a5912103ea0c2c19d822f05a606b409c8c450476)) (q (ReplayFast.packedGroup 6 0x20145ca48b7899a2e2a44dcf9921de10647a8480595f60a148c8829f066e2014855860103c21d5c3ae86bd0db21a8c9038efb12c208ec140824b04ca275a402c803171a15f4289929f047647dc0f0852c90070a145c78b9523222bec401855b172615645c88607100a0794855939105f520161428b8f0ab22e444eb8285171e2e5457d88030ab62e4c88085d5154215f474490b303c21d5c3ae86bd0db21a8c699832f12c1200e1428b8f16821eec2ad8b928f170c447b2428591360a147f88b40850b226c142937d15410a163c58b9122a22e545c682d10afa14d44028803050a185e0278a38850b42cc3ae86d90eb21ad43ab86a906723a2414e8e851f620d3c1a881e303ce39bc77a9277014e0a1432b80150c2d226e8a8878b17222e342b28b928f17162c168c78b172209ec79c82d121da10647fc478b8f162e4c44d85651719226e94f85191136363c7cc489ba5fa0b463c58b9303ae178c10b82d09133146413d8f3921491e2e28c90a51e723d82398d15f0b7239cc0e182110bdd1b1e50981e513650cc60b783308d471b6435786c52125080e5df8b4d066e2c1a0f9c20303e6009234fc4d72029096e12d85a28d1b36b423d8d088d0b2e8c0d08b46833f041c8b2819f03322db2332cf8903323f345b7462196ee26540ce8c0a8bd3019c06d454b875e073c0268c8888cb0f1c81741cf839e013c1024461832a48ba222c1e50cc905f606c9007037a05f221bc4471f250e5622c8faf090a1ccc7a685e524420e5400f906708ca0aae1558217078306446c6439588b21214399934487233a2c1b1c5b90be90d0e2148730868319543738481086e4b5c82441f199ba336c0f88c53022e30fa0f8ccdb186230d20a5cd1b1a3d039e073814b03e23824606828f072208bc17241f181ce177c1ca85df07821cfc98a80e924422ab20a5c1f11c12052a0f8c78b08dd039e03380e682973aac60640e78682440404a8217042638241e58de90e7e38240e18d6d03e225ec0a580e7033d0d0610b9193176d08462fc93cd1b110256930806985f2025410882f9012a06cc7a0834100d20c921a0c1b3012a085c17c8f4106824c541ce9000868311bc23a85b908be0e941ca8c62836702540d982f904230a3c75341b38366084c04a821105fa019c17c8445121106e6778886e836706cc04a82f903720ca41ad81771c8a4a0a0dcc2fd1d5606e2147c5b90d4506ce1a381b28423038c17741b385f206cc17e83630bd206e60339138812b0d1c04a861105fa0be40dc8363052e14240c7935d176d06e60dc809585fa0d041a382f91c120c646628211176e163c14b8dcb06c602540c0828f00a634521a0c2fd1c120be4635805106822edc2c782971b96026c1a3828f9b960d2c16b8ddb06c609c40c2828f079637dc34f86211bd21b1c7cb8437068637bc7ce8df90ade36ea1a0c34704230be410b8da30bc60e5429a834b05ae376c9ae84610422061c14882470d0a352c1a08dba84eb25cc2a589908397072c13a868c8a9713542a548938bc643a2416c82d06a521b62ef936c901b144c95c480b9466068444047e1976613545cc44958eba3bba174c5c105620acc242846f05de03a2081c103030a0ba424a47cba3ca180a2f4c1850bd1129e15884a68f43038c8ca84728907418439f42cb9f8a0b2c1924445888a4ccc89c4445888a148c1948f83176e3a9c241873e888b178c10b923505621ccc222478b8bbe1a8a1c8c18707211d3e20a92748e7f1ccc90883ab01c611d2351c5c1246916fe53d855914ed150e4f281e5148d14860f289fa8a073ce478584248973105c3a744a783d61e2a069c0d3185912662be85fe85e70bcc253916e890716e41ca440d84f63ce487b407f80fe1032230c36303024d72222c5e30a3220341e0d2350b82121212ed0cd072e105412e8424872b0ac4109923485df0bbc89543259d4e4e6c7e24083809e0e747538fc52622474c04140db81b6148c1928449072906c606c81b0864b0c9406d80f905260e9c906856f0b490c9606d832501f206d48044325809e036c0ec80f90bce148c2b4855b03ae46647a68eb3062e0c942c5928d05810c9627483491fee2c0c6ee40659e1e0192185c75705871aa435e82cc81b7036c29182c3088e0e52161c3c101f207642f3804f06160c5c19280db09d605341e78f4d073a3f1467a931102da141c0c882c31ace376468781110142069c33d86fb0aca1112192c0db01f20c9419787330102140c80e9135242207ac169c52105a50206399832f0fa20204068921103ee102612293d8864b0c941e0c523072b15a40eb4357840a073c716432581b6111c1e781d90bce013c185831701f23d341ce8fc51be233d49888d1502da0a640b380530a0e372c6a584cf00e219042b281d909063abc3d0430b861603e4192851901b23a3474591c30b721a8c10a9158864b036c07c81bd01b23a2c23a85bd0b7e14346c4841d26a10c2e8cc80f881b7036c2f380f903b20d5a06dc5230ad2075c2b2830b01b64ccc0ec85230bce013c3e5830b062e15a40eb85651e9a36c42f582990e861aa41ca81e1009e0c945148a5d146e299c94c8a7c872b0e743898239042a01a48954393882a00921abc6131c950c9642982b883b3013c07c83291cb215a407c852303b2075c0429097073a49d47a184151f6507660ec860f1c92) (ReplayFast.packedGroup 6 0x41c0e1817f030a060c1a58d311b4a3664038835b1dbe1a2c124828b1b2d0d6e31d8d9d1226356c08383e70302341c0c28da5090205fc6988071030636640e1842b00ae00fc21e8c5b21b602740858ceb1da60d6c6268d970c8209c46d386450b1a1bac1de43e7807e244c6ad816d19d60f9c683810d1b4518ee01f89131ab6041c238831907fa013c070847488e3244c6ad84438302110a01fc3e7007e110e6328c5a807f00fc6cd810700823d6a1f3c91302ab06046ad407d87e6368a01fc3e7194e00fc62d80351226356c37b92ed08e218bc31c84cd19f900fe653807d007e00f46c18ceb0a4e00d422189131ab618ec67e8155123f05fc698407d9226356c03e86f7194e08a46c18527006a110c04b863b0df2247c67e44438dc20e3a03ecca71b2e08c42cb80971226356c03e84430def10b4126c1851b4901f601a80970df21bdc370863900fa09241268d95039e148c1c749139252244c67581171b45244e083891318b600f4036839d015e041c365818d187a0412496c46d0d960a3c05c400388fa000a494cda30222341a493c707095524963198f08924310a46cf491f899a110248dc3f71b45245e0c58d309227046c6d149118832367a2bbc085086d145e20b833d0a2e15f49dc8577099e08ec74c8ef9188923fe88793911d11230e2eb83390afe405a45ed0eb1d691f460bd823b1ed10c8677986a71dca0a7c19793d9277e08ec1408321213e04e40ca8e1488d30cd41834147828e11a47d2474f8bbe47e2391c1eb2235199619b83068a2f174c19e86010eae1af4622831d1dd510260f083a78512443a1ccc6651179067e0cf90fc83e7145c06883990a2642440f9840900490e661cc874e82a7054c59b4307860e02f477986a70d523b9436993e91e610c1e042832f0fa205ec0ca913682a730b439188c316fe0adc4888281060e3bb48fb86af0d5208ec36988ff1826054c1d38a0b05120efc6144307856e244c18391e3075e307a183c3071221244e15b815292230adc4618b7f066e0d3c17d86d30d521af47798f31017a08ec0f0815327b2478c8138c1e91ff230c5bf875d26722f8419b93991d2e267474688fe82a7230c5bf833714ee2674351875d12223bcc8cd86a71dca054c9454911817a3ebc5f087cb09b23aac5ff4909866e021448486d30d521af477990b1251524269178efb032a0a0470a93bf02724e2a466c60f1c95230e484899d118624445ff8909119924467e18b37009e29dc484891115be2f84489912711fd244e4ce8fdd0d4e1ac49b5833d1859242602f8908922303ec484cc1309924ccc5ff48cd89962672461c4cd18251c8e0278a768ddf47c406d89be8297052c68e4617879e0f2a2dfca670ab2298a282c55911090eb65188a67051226aa1cdc5bf14e10d9e51a88830342299200dc01b19bd0d1e1528a2486270ec418982251bd90c4e29b8c6c85f306ec1878329032231f49098366855f3dfc29541c1896213a207dc3470c220be47b387510626070414b80fb055d0c4e0278094855f0be4863925126ba0aba06bc0e31c69013606b8bbb00ce075c28a90631ea20134940896b03de4842186c3ad0a610b467438ef281af185c1898ba701ae23341688b4b07362c12168cb0501ae23341828a4306262e9c18888c281af14144b580d70fd22d2a06bcbbd12120c4c5d38723050a3bbc3ae86d90eae1aa43778aab0a0a25ac1688baf01ae290c879940313c1035e282896b01ae3a8c18647238a0a3a344b546ef8a0a25ac3778e8d05091bbe282896b1ffe290c5de8313174e24241688baf1dde1d5c391914922be40841c38bb5088a2782282d41b062714145a586ef062639b2377c6ef12d614145a583051486479c555829d121223347ee86a70d623f648d082848a0b18242828ec315551416377896b0a0a23345de90a70c2d141630485051fae0a12282cb050c122ef448884cf09b214242828ffd17392446377896b177a41dc3ae86a30c2d1bbe3048909177a2c148f38aab054a3cb414289111696115492188cc88ab03b47ec86ef0d6a133c36a845492230c447a04909977a2424555833d160924265828bbd066e0bf45a542d1a326185c48488cd05a23d6414242d1960a24445a58349177a2aac19e82a5121223341688ddb10821a9c3688e85245e02f40ca813101d6061c9b986ef1a8a2e9c267814f20f625aa488c9091cba2332484c61712122c12487c5d305ba47f474c490d853a0ce48ce490985a22ef414f89090c12479c83a8aab050a0cf47ec86b30d523a1405e903092130b445d388c387362d2c305829f177a230c79e8aab050a22de19e938e873722dc5de42d18602242414282d108b21774365839b078e122a484cbbd1556013c5218315119a03b41888b4b245a23560f0906285a3409455582d11dee013c5218aab03c243c435386b1053a2ef414283151fe223347d38b4a918b14442ed90d085a3176c0278a43177a182c304902516962e9c0f08e89234e48b42be84cf09ae135407582d1274e2e72461d1e7174e2ef417e8b4b116f0684406d19b1006201605e8faf0509200e94993388c2f013c52142858c2e20145a08803171a0a1430788c3052e16a488f880c850b20145a088b70e1a2e445c982850abe2e3a45bc961050a2e3c5c888b70abe2e4a45bc80516820c4473688b69187200c9508b8c900b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ec23d84330e2101de6d180291b36003c65381671a6205cc02180031b3a0f4c20d84471b3e01b427f81251b4a13142498479249d00a60078ca7083e36840148d9d0856003c653816d1ab6000c2758017029a02846d1850707b2004c1054029801e329c02180291e4a316a014c00f194e05b46ad800309d6005c0a68da10142069c33b863100523c2201fc41d12421102014c07d1b41003e0a6807718b600fc6ad80291b4201f4007402981ba34c40b4803f1ab601dc62d80031b460534014809100f613fc31e8da50cf23cda06ec03f1ab601dc62d80290122000c0a684eb002e3d24707403f80ee00fc6cd814d0006058c69880dd0253060468340dd802e03742808da51b46257c32b8667186e12ec48840dd98b6368401dc029002e0fd401d4077800601dc0da8d5a80ef03740018077032a141c28685f9031605e2009c1a708fa004c33940dd807e366c06c8e50807f000c01f80970122024c6d08c5b1ab6111c732403f9b460e1c0a6803f1a0e037462d81251259037601a801707da00ea01fc03f08f6369401a814d000613ac00b807b0c7a19e40d380cd830a356a01fc035029a3a0c0a6800309d6005c0e98679191e069c69881631ab500ee107809105d9004e37386550772004c078402d883a38346cf400f8142005c0148f56800f0a743f38e84800702f400b803b1b42368c01f80031b3a001c68383f1001e316c04e80cd06ea037446380df01b204d451e8965032a048c25587030e0e19543198c8f041e00b473d8160824711dc1e240dd807636841728da2819b003c62d803b1b42368c01f80031b3a0fc46cd82e5002e349431a86fb0c661c1c255834308ee04a2007c03b1b42368c01f83f11cca00f403680cd01b2003c6d18da11ab613ec06e82291b2e165c02687351752019c07c8f51174503766cd8d8324da149c5d1400f807636846d1803f000636741f8803d00da03342358375001e08a41ba8e53078a3af472d902501dd003e1188e6724e5001e6d1803b1b420fc46d1803b1b4200fc0018d9d031e36942798017118e04940078c5b000e3ce2007cd9f1b4a3de45cb81871cf9001e6d1803b1b420fcc0018d9d007e005c23b84891b4a13cc46384ab02461c1c4928d5a8007368c01d8da1064a037422c84771b4600ec6d083d9076200fc68384930922133c2f2800318b6399401e806d1ab6037c27d800f147a2eac552833f053a243a001c017000e000c0e98d5b191e247a192c2e501ba11dc6d1803b1b420f6401f8017118e12ac0928707000e316a06ecda3007636841ec803f01b90b9627d84f3049a356a01fc03f0076258a105c18f1a0d00fe7a68eb3007d04a679c8d9e807f005c2748db51b4900ee01d8733007e3674094839d009611ac1d48e5506f2399c2fd819b0d7608d472880cd04624bcc2e441298e66366c23687fb0b72170422c85f307024bbc1e68c5b215204a40c7818d1b4a30ec04d41298b7217cc22c8d0718ea04a41058d5a825306146d2809b98ee036c625403f9b46005c01f8d5b0136366c1e9836f1eaa36940c8818b031e0b946988d07015611f407886570cbe1b7c384838901b612b204dc03f1ab6368c00b84191b3e0dcc09482af18b60f8404d42af824a3942147c3e1051d04a620c8d9f007e356c6d18d0707be11f41b980171eaa4a946d286ed03a6062c6478d30807f368c00b803f083e0e742358419194e367c0948e650246316c68383e108fa0a3e78e820e8253368c00b8e5118b60f840bf81850302234482b8da51cae468a01fcda3002e366c0c2817f030236946988d0708f6398c805403b8076036400b8da30e6600fc6cd86cb08da04a41e7828f07fe316c01782af0246063c0c68d5b1b4a30ec27a92fb0c5e18cc36f8707071e03e425742af98b600bc6d180171a0e31d409a818502fe3694698847b191e195c32f86df0e120c941c7428f9b461ccc01f8d9b00761b2c09483cf08da036400b8d9d06de0a3c6838c7508fa0abc6d283410dba1c0c1c4832581f212b2157c1851fcd0a3e00b8123038b356c04dcf55013504a61e28d9d07a6037614280b588fa11e4683809b831e369201fc7330076033406e839d08d610641d48d9f007e04a40928d5b0136393472a8e670b32172204dcda31b3a0f7c6838da31b3a11f41b980171eaa0a143748da5194a12442588e6101dd00ee2fc809b1ab602d4728839d007502d66d180171b3611b43fd85b90b7a170422c80b5051e041468381c50416316c01e83ff055e17d46ce855308fa23645c488dc84170f3c6d1802f25f618b431786550dbe0e2c0098f1108f613a46d241c59b46005c93783811b3a0f5c105409b81363d340c08d07002e368c75981851b4a11ec469409ba4de00fe2fc803b8b3e113a00bc9131ab6110c01f8da1020e394404d8ceb24de00f41ff804f1b3a0a2c4898d5b02c634c46cd836f00ae368c01d8ca7006a01bc17781c5030a06046d28d07201602ac00b428b81d2098e05a846c813700fc6d081071ca2411201dc9131ab6041c01d816d0136316c085cfc5063100ee01d8c5b0137014401f8da1083e366c4898d5b020e05fc0c28183030234c46d28d991a0e01c40858ceb04c6365c20d809b04e2367c1b884330c861b3a01dc107063200ec0278324807f0a2c1f3803f020e11c418c80831dbd0a2e1f3863b1b3a015c01f89131ab6) (ReplayFast.packedGroup 6 0x240058da109ee028421984410df2003c37593c4801f003c004400b81be368c0058009002e13d400981a7012602d2009c6750c72107c001803b19d5002e0018ceb02b202d2004c19500fa367c0018ceb1b4a368c0048431085236746d080130016316c01592fb0c5a19540488d9b07f6388c1ba8d07024649da005c1951b4a01f46cf8009086236742148da100060ffc00580290912042a014c00319d6065400b8d070262029c18c9023194d004e6d18003079e0fdc62d800b07d6366a005c0a51ca100266d18da5032a00241fb8c5b0016368403280af194d002e6d1800907ee316c1e78da5032a000c04880411b3500260188da701ba36646d18da5000633ac0048c5b0056026497d862f0c6618e433c803f0016062c65384fb1a6236840a78119083e366a004c0dd1b32368c6d2819500fa367c0018ceb00a2002401482711b2e08a40c5818f1b0634c409880a9029e004c7288d9b0a4e0dc4421838d0dca194a009c00319d63694028818b1a62053c054818f1a0e368c0ca80171b42019427d8ecf194e004c6cd81511b3900266d281950006014c00480571a0e36740928065194e054409a8d9a824b015c6ce80531a0e122400192a307fe042e11f83c480a336940ca80030126329c0c78131021500a66d280311b4e03746cc8da3000633ac014814f122d00a603e8d9f00ea1b6c33986450dc2005c30c80290e5613ac6cb8da125e610040928d9a807f000c675801702b201947b18029034a09246cb834b20b500c606e8d991b4636940ca807d1b3e01d40018ceb002e15f413f80911b3600fc65380310126056403281b500a2316c72881312546367402b8373077610d418986730052365a028c051036d06d60018ceb007e329c0ac80930122366c06e8d9904fe368c6d2807d1b3e01d41e781b518b601441f086451b3a1cf47118d06836b0f3c01f8ca700ca000c0488d9b1b4636940ca8041808201b409892a307be367201fc0911b36368c6d28195007e071462d80af036907161f981b4807f03746cc827f1b4601f46cf8075000633ac01f8c5b00a200ac04c81b79d924bea01fc0911b3603746cc827f1b4636940ca800302a2367402b803f036b107c6d0403f80fa367c03a80a109f600fc325415187fa388c63c413580fa367c1b8800319d600e400b838b0dc619440638077829e01da092c07d1b3e0dc40018ceb00720e2a06fc00308e903760c88da4816b107c653403f8df600fa057cda300060f3c1f283d90632366c6ce80a59c4604c2032c00319d605640324097898e13a2048c003229901f603e8ca70006450203ec00300fa000c675815f00c901f620c847480f70944139859300f101de0c38d3080cb000c6758065015234c405381871a0d01966d08097000633ac0188017193d01660018fae8077410c6534029813e1bd2007c4791b45002e0018ceb002e06140c58d5b1a62053c0d340038006003c683800b0302063c283400b80523674005803b00b21b2c1e24059805236740058f748077111c001400f801e002c131400f8016366c6d183eb01d600a46ce800b001e019469880770076316c01e804f01d21b2c23685b90b8201ac1c0403b9ab6002c6cd8da3001e000c275801700b200ec09a86330cf2383c65380431d8a1e1c0744077849a01946988da3000613ac00b847b25ee257a032c17f031636946d1847b005236740058d9b000613ac00b8d5b0a0e019462d803b124e18ca032c3ff0d960a1201dc02f25f500a60058d9b1b46000c275801707a600a4683847d08221c0c32a8341191e245c6d240298016366c1b78da307a6005c0c081c48017368c00b800b1b3a00a46d0841f194e00ec6cf806518b602d4147406580ca002c6ce80291b42368c0018401055e341c23e828509ca124a032c00b1b3a0f7c6d1403b805210646d04029801600a46ce8da307b202d41ce8284805336746d183d90856000c275801708ee12ac38187050dce1be49528d9f083a329c04b84408017012c6d1800306ea00ec62d83fd00da048c0058da107e206dc142400b8076316c1fe8375009601b4092800f000600a46538e651ab6002c06f8e4f127a1f7c27f403b8052329c025801700b200ec6d083791caa17842358f6f04ee092435d8234807700a465380171b460fcc10786350df618cc33c8091000613ac220842d1b4a062c6988e0f0dee356a014cda3002e107c6d0802918b602741f98065007500a620f8da106ea012c0148da300060ff40368e651af2404423583c707e2415490f80ee80530dd4025800309d6005c00f80a5015e341c0148ca7083e3684016812301e2197c37d803b18b61c04036403b883e36846d1800309d602741f9803e805b005c1e783fd18b602740164029815e341c0588d3106ea368c00b8029079e0ff41fd8c5b1b42083c01d862d02a219546ad895f049900a60578d07016234c40528da3000613ac00b812301e219640e986770c66383c6ad8e6518b60fdc107400f802e00a46cd80771b42003c653816d1ab6059c698800309d6053405081a70cf61bec3398da30a0e10841f28441085e369c0c8856f1b32090c6ca40778052366c0078ca702da356c001814d09d6005c03b8c5b005e02640d386770c6201841f68da280ef003c65381671a6205cc021814d0006368c03b83ff00da049468380ab09d6106c6cf84ff1b4a)) (q (ReplayFast.packedGroup 6 0x285c9da810b02a24a8409f4151a1661d6435a87570d7a4e8409c83390bae042c0188fd9207e292c0ca8edb0336385209fd06d0b7d02ae85987570d7a4e8471987590d6a0ce40059279207e0b7c04f82410156072c347869109ba136c32c8ed1027e065c078414f81724ed45188a1714d6175c08587b50f6e15fc2c285870a720ce412492791d1e1ad436a93091df5048e9508a62821729ac0948a67029e28c41d6812314ca042c4618a168217042c8c98a68829f042c3dd8a688253042c53486071dee1eec0858a6920da00c48808a17149629ac51883390252295c98193b5017104a60858a6914d644048368a4b142e00c478380b88247042c53481290246176c30385f125b1048e0918a3114d604a428c810b14d24adc50b83390ba6176c2a78207075a40641a786d50d6a0b7480f829b19022922094c1230b160eb42be8a3114d6042c534919322ae285a092c57d0015048e0858ff114d104662ed84e30a5d042e0858a6524c2448a085d1510bd2298a06fc06714d1031606281e50512096406f815f057d037e35486d302ba411a062c1e50d361a7473c86d71f160afa05cc0b9018a0e8c59140c581ba013c51180df02462ca408580c50231048e06e80da81bf03740ec87bb165103160628129164d03160628b2301be17a459440df8246031605c853303f207fc85480c481bb019c8c98b28817302e459480df024a2bfc06e8a85029e158c592414f809e22f451140dd8172019c59440b9824a45440a781250c0e3bdc28a910101ba02e206fc12515fe037c453849f1fe9037e0a88b29024a457c83680df164d05460928aff093a3fd2092cb23024a2ca42b48afe826b3b8c0a0816082472c8c8808122824b2c8c0278a23026a4df40928b22826b042c8af8ff1023102e605c8b230217042c59240b98c0e3bdc05c8134829f2c9459385590ac22c8c1d18afe8217053c4538a85009e288c3dd8aef1656429c4a28559164e441458580ed0215053e18a87350ab22c9a094c3151cb61564592412382461eec0944135a0da229a094caef0c0e013c5118a85165604a44e281e511fd04a630385d51e8a162c092caff0aba2c92091c0db1651046657788a70bb62a1408c84591e762c9c595857b1c42429c4e2894503361b2c237839701a21cfc04281f71f8209a208cc8a7150a2c2c0768aef150a2cac2bd90a71f62251431486b50eba1b5408c90b3069e164c593411995de2a14595810ba45a07949b889c481bf0e8c57f8561164902e658583a315fe127c30391010a2a2a1406e8b25076e013c51180b90d4e3f741d789448173013c5118b0b150a1ac437e85b3066602e4188857a81bb3fac4629024819b182c2bd40b996162a140768107165617dc2fc860b15de15ec8538d0f007e251205bcc2f066e2e0a05ac3a11d5502c62af8563009902be58988af01da2a32052c1e103ca14cc5fc409d94be26147ee8ac6813343245e94093809e00c69308093006221e44428567110100c604c888700620e8c4404099813221fc75984e681333cb48e58447110602644408533073e0d941158e6c81331414049c09901264de404e88788127024c44340999096026443e40a18b16226204ec09d110e0ebc0188880813b0f3c9b890cf075e220443c855d11050266930844b110200c44439381030a35e2049c03124c22202018c5e7006100e67fd845b1f7a00e47d24031910e00c443b809180ce0762018c887069615942ad88850062220a03ec4cb12d901de0278a4480cb41e42964061809203a202cc5cf202d014612d929e8087272c508833713a501063998812807f4b1c05c80b6807700ec82e845b1d663dbc86b8a6e8077019c1d780db14dd00e602180b102ce03a2018c51901aa00c429680db110100c643b888901aa21cc19c85190b16087443f872510f6438c43c84a300ce21cc621823b1c6e1d0c35e82bb10ee38cc43a402d89b22d82015c291249900a619780850fa24f6200ec023003a081200bcf8f0735004e140857d202d003e39b8eec80170ce480b4009a1e61aa436985d3053a1a9c31186b109663a24887922d234e39bc7f9827d050e11fc21d84f10e29000e00b801318b6003c1e7800319d600ac00580911b360fec6d0809d00c218d437d807d1b3e10a46d180091ab61104279824c801f00a4001800f1f6d00a600583c506fe003c0018472801f002c1ba81230026316c0148da1001e341c20f8ca71236000c67580a70026316c00b820f0c5a195407840298012356c09480170026316c1fa800319d600ac04e80610c5a195491b4013802636846d183f10016037c1fe83750246016414240138016000c06f8faf06f1002e005800f80120552005cd9d1a0e4eec03e8d9f1b3a002c32b86f3081e003c6d284bb1a6200240bf8d5a801f0024066400b9a0e000c6758017246d00260148d9b0026000c0168d0700124bd40058da11b3a003c1ec8da2801f01f46cf83730dd6002c6d0800f2789002600580091b4213dc050800319d6005c33b8077034d00b600580091b4213dc050800319d6005c01686590cee4132016c00319d6029c0148d9b0026002400b9277209211dc7858d9c8053002c03e83870841004e004800b1b4213dc050807d1b3e10cc0018ceb079e004c6cd803906e219f2009c0131b3a002c0328ca70012368427b802c80270f3c03e8d9f06e6) (ReplayFast.packedGroup 6 0x13c01082b10566040462b822885572d341018a45175209860d0862484530e4c0128915262a0e5c93a410188b24ac401082b105664702010cfaf20060084688845918a9008622c80d108da00661ce8018803f066c2fd401984520acc0278261020217940108019003e0aaa16ac2d5001108a600f8021240500f623a803d04510bf69b582c30d650bb673591e107dd0b9608380ed076e127c30b8d23258e33ca164c0ed00110abe0278a4e851f15642ae804c851703bc377894084ef004c251827684ff23dc2508bd8837b45240de817d200e036420f817703163e8a13bd1250025098e77980b8845b15940a940819dda02e2028c259010222a41d18009045a22ac2b088ad009e00c48808051111508b604091511151020612c8081115a159c2ac80091156472c05c84c91d662292040c2590c0e3bdc1168081001108b69bc825881431d342268e6d239608b4205408184b20f3c2ae80a11155014683181e104b2181c040805111624b3444f4259915e096445685650ad622a41d1800884b7013c18b425984b2228c45888af00ce4984454855b0ad207644558009111a443439280b884b309648a988a884b322bc2ad85690aca22ac004854d1159093673c88d521e1090e8808890848315f4107423f8ace0022114c28b08e902ae004812d0156157443540ab825a3cb443285db10e217441df8453050215f42d7910110c2002c42f4009801202d2040c2fd1ea20aec14b83111fc6394467d4009845202ac431800911660c1401888d10102013417e92d5111e43cc3538ee51ef60ca4450884d1dd6132c09c9412815702ac114c5e9119d02ae00488b301021e2c0264009809e02ac2f488cf11a2020402687690ece00c411488631e76232c2878009047d08a605588d1049208a4450423fa202223a114c031010201343b48767053e0cdc17d8eed23ee1894353823b04da027c71f8c431196109c7bb40ab8bd2233c1a588d1010201343b3804f006207940f188630baa4404450888d0afa223c14f85d3207e02ac80b809f0d4247fa040c081119e08642b280128103020430582291d86223a114c8d101023fc4465830500621564009906303c243c43538e3f21062282040c8b30102234402780310452004c11f8559119508fe29a88b3009e00c404088d1067208a40098e21047e174c14e87671142164c74480ab23fe4bac487423f8672174c461800b069e232c2be86d30a3215d435e8fef114108a695088630812418a040c8b30102218c144804f0062228446888631166039e17d81e50169020644788b3009e179c468926106022284040819b10da039a040c0312176231c266880d109a065404041198a22046210cc5230169083e19e917e80c30b24030420b8342200a0ffc5cd2315033630480cc83bf0c0c20341038306040a03fc32f00fd074e28e8218839700ec53d41c5a52226820dbc5d303bd06d601f8d0e834f1a6494f823b1c55057646a910e82b32d3414489e282ab2ea45df8b0712da2d340ce88028277133449f40b5a4c2004e580815902aa2ecc09d8b47066e0adc05a81a722022a9c2e981b502ba181c7bd844b0025057605a9101154e05745d140139f1a004c2d441b5816a181c96d41a7816a181c5d9813b168e0cdc0d38967099a3c545d188c90bf6112c71c9119154d069e5d9813b0cca2d1a09dc13b02ab2ec403380ee827704ec5538bb30a2e1c3467b413ba20202d609d8bb1016a019c553413b816a2a9c0aa82fd168d02d60aa8b4717660b5c0eb8bb10c1604ec26781a702aa2d1c16b81d7176202d44b387e9119204ec2678305147e2ecc82b8b0102720cf49748f07100902d609d84cf02aa2d1c182814d036a505482b90f5016906d609d84cf02aa2d1c16b81d71762182c5d981a797321f8426c8ba326b20a120afd36b050904ee5808155168e0c1451f815f12ce2ecc19e93830eae1aa435e8ef3035a02f409d942682bf05545a38305147e2ecc194815f174606fc580833d06164e0a0afc2d702aa2d1c1828a3f17662c0419e93830eae1aa486f80bd05ae075c5d88155168e0c1451f829d17661fa47d788c9271e0a120aec04f147e0a745d9833902ba0a1494b84d7271e03ac1ac88c9032a036478b415d97663ebc74680bd121a23220aac15516022a9c077815d02be2e8c0da81a7050906d65d1834b17663a547468a3f11921a1440641a7a01a23240d2c3150721057e58080ef02ba2a9c1528bb3066e1824796828524861154464415d92ce05745d685db099a39cc5d14159809e28fa0aac155009e05620aac06702a905765d9804d23e61d7402786a3147d05665d18a3f176601345808337099a259c2648b9908b60c1c86589dd05121a7c14281470a3e4d120aad1e71761054635e8f1e82472b3460a833916d9037e06f810b827e048c533878b0215048e09180df827e29a406f81d914c6144c842810a8247054408592fd14ca048c09f82fd0abe29a2091c10b024604fc0ec8a690a4605462c7813f0b7e3fc4532413f829e299c09f8a6502164bf45318567147a0544753873f0b8209143914151829e299c09f8a6502164bf45318567147a3acc898414f827e29940a78f3b01bd053e09f8a650b16042c97e8a6301b61754534413f827e019c534810b2202299c2df8561211228f209fca6b1462042c05c814f027e29a42ad8122827f))) (q (q (ReplayFast.packedGroup 6 0x3cc18982b502f5033e07980cf056a03cc01180cf062601bc039814502f70d340bd8342869b0ce419e87d686871f1419b87c282f701bc039817a862708bc15ac1671f5d08be3f7880100de01cc0c48caf066a05ec3ea40cf8a6a008c079807f00de01cc1be80cf067e0ad440c84d1104e12fc1178cb108f232ca117c4d1104e05ac0b38165026208bc0398d5d09ea370215ac07100e6135c2e787db20fa1fca098c06f00e620043d387ef066a0c4c3ea40cf8a6a0df401180f300fe01bc039813102d6059c0b282b5068617f406788010f4e1fbc189cead0f8241c4360869d1ee63dec18943438afa01cc6ae841b1b7e13dc1a142b5831203ca098c06f00e632c40988145831232ba098c06f00e60c2c2408187190d033e2fe88010fde0cd43ea402381e6062403f856f019e008c87783410262059414c8689062637446b28dd309f638a2098c56f019e008c87780f3031201bc6668cd919aa16441894023819e01fc2b780f300de106c66c802300de33640c48ccd00fe0c4c14c85931979033e2b8807f0ade391c079836902620d341ad807f0682051415a913f097a15fc067435b80fe01bc011cf3b097a391c123802308920f1c29c853719510d362b790ef02620da403f80f3053201fc1a0818900de0d342798cbb19961654189434d80de32e466485fd0626200414487a682630da403f856f01e6059c0b2841b21de0d0414c834d06b60c540b28167030e04c21adc16502ce0d6c2798ce51ac20dbc086818711390d6e6be8d630b2a051415a434d8ade43bc14c84f5069a374c1ad434d89ea13dc1b881df1ac60d241a68e0686e313d46b1836f0342374c3fe436f8ebe1d94144877286d301fc2b780f3067e0da4079806f00fe0cfc2b7836f02fe32821b7c56f00de13d466b436982ca106c1b484f709ea389a1b4cd7f09e636021adc84509ae2052079c0f30ade01fc038806f00e60d6c64d8d570686106c6aa90ef0532350c2ca8845056a1ff43f5870b2432174440a435b81e601fc723807100de0d6c1b482991e7612f420d8c8d0a7232721b4c41b001a0234045807100de323464e8c9106cb3d1c29c8f4a86b701c4037835b192e0d0c1b28d2f02da45021b2c07109ea354a1a1c07f0682181c1a1435b81e615c403f836906b60d041a1c89b06850d6e1ad85a106c90da6303834106b60d9642282b509ae1c2c40a435b89ee0d6c122880109aa407c3fa435b8f4e407c26a879a848b01bc0398244868301c4037807306c903ce03f807100de01cc0798d3f0682106c69d835b1a7a13cc1b2c7f7106a02e43ce882f1f763dc47b9435ba53e01fc30384ef068701c403780730fee20d405c879d10563eec360869d1ee641bc41793eb02510d0603880731a7e03cc03f841b1a7615f40388073067e13cc69e433f80e201bc03987f7106a02e43ce907d1f76173c36084bd0d3a3cec7b9882e866301cc0388317860234da0bdc301195901fe03a807f00de021464a818719160cc4669832f084649d49188cc700820c2c1bc8481199d01fe042807f01e64f640a1841503ed033e264882680ff0cc42b78085065e01c403793ad20a648c403f8c9b193a05ec64985fd017a033c18b407fa0a64eb40a1807f00490cc6042832f03160c960c28178862f1fbc13187c086271ff442283370fd50c2e3f98819066e1f6a169c04f0f590ad62648822852f1b1424a4169a5960744027860902d23f240b8843682d318240378073052e1eb43c890bb0f564d5c3de8f730d36490c0b486b500621ec49bd91e70f510a5e85d860924860a5a159c7930563174c90c4297852e05a63048faf0d960cc40b981690a1a106464a4297852e0ac415987db093e1f62159c2b123961f643ed807100de12f41e583b719a205ac6a742b184c602f4820429780de01cc3af876320e21b0434e906f051749843b742459ee646e482341d18f7607420fdc4cb104907460fd82450f4a01bc03987ed20e21b0434e906f107a07448478530848b1b3412293330f76132441242639f3e41c2122c7bb106508a603a806f1e3232aa0fdc04f0f7d0746037807320de0ea441e410385760a5c08381d11eca441c0fd809502064aca0e8c107240a0aec14b860f0b5229e4728803c820333d430b8d2281fb13343bd40b384c6037a010d15303363ed43998faf0d9600840cd845915fa178428c8c8103a202cc72082b48057066c01593d31e9a0104072845908da03f40689153176e00840cd84590bc232040e882b481fb1164236819b1e9a3a3401587a100da03440208021075e2334725825b03363444077834901fa00941458e6703a103f61bb83750ae6166463340418d963ebc22c85dd09160dd4068819b00561e840128e9d27f500ae22c81871f5e038c068816700561774365849106ea009474e8100805701047d780e502ce0344071819b0bf60914309802b06ba03f411442459f5e034407180e50562091411442b1830e3ebc06880e31a223d3422c857909ca0f0a015c19b0bf601043098faf02c600aa020c2931f5e03440b380e3033603f41c98faf02ce066c07e8041004217ec3038f4d1d1a096c13d821b1ed501063078295008107460e882d281fb3c14135404182fe0da200cc0fd08b23d34365846f075601042f2845909220dd41e38459200620dc9bf801882033f0439c404185620acc22c80408043) (ReplayFast.packedGroup 6 0x5960388073064503f683187e48143019c000407f8a4601c403780730f2a41c43c882f505e24abc7af81cf195a34dc0b38ec4804741cc3dc401f8002019c16982b70f8a007c3fc824d0d7e05a200fc0db000300040e880230eca013c00f87970f5a01cc037807f0186428c93087f88047000403f81d10046132c3fa402383a20004011906d0ffa3acc80887f10ace1fe2000c01f0002028402787908143000400f807f014213343ce40a1800201fc00f802300e201bc050875f032e030c0b086711cf23f748f3879281434d6c011400180fe008c03780730142000407e8f730d2e38fc266915f097a20d481e91930f9903f6011800101420594836882e8003028403f8171000213343b640018142013c000817b01fa037a0bdc07f032e0284011807100de030c0b086711cf23f74266882f22021f320b8c0a100fe01bc0398f730d3a1b5c266941d0ed90286011817126b602848f387608143008c03780a100e605c40bd8f7326b6472c25e86971c7e40f43bb417b82f606249ad828a831301bc039918082f705ec3e9906d0ec105ee8808e390ee505c6050807f004601c40378073032e030c12290a302c219c473c8fdd02e2440493087ce82e3479c3e940a1809e01fc011935b0062065c12287bd24c23cb43dc80a10f5e3cec2ae84bc82d73a6c77d41319e6643c203fc001026200040e8877f003e1de4011806f00e61e3c0b586070f123dcc34b8ee500fd05ae00081d1056e007c96d40758f66132c3bd401fa666000400f882709961e3a00fc1652666007c03a84cb103901d60118609003e4ccc0e8807100e601d43fa816b0656066c3d987dd101e0cdc2e88f1524321dac267924682d742ec01141698f5a41c43eb40758996007e00081650f0a007c3878168803f008c304933300021e0c03880751f7e007c3c041698d8601fa0b2d333000213342648782828b013c3e04131809e1dea079c04f029d033e0f0909c80ff00040e8807100e61df47dd877e8047008c000878d099a20cc4238fc3102e174422d81d10ffe01c40398f910fda133c90c4023800207ec3c6400180021fb40e880010ffe013c3df80230f4a01c4039907104c6427435e80bd03c21b4c87f4023800201c4039804f0f7e1fb484e81e103ca418c41e400183a205a4000830100fe0004011807100ea01bc6608d4702d6059c756817080ff0004011807f019e0c04038807500de33046a381891bae0cdc09840cf8002177c011807f00ea01cc05c80cf06660c046db8e4703b60b9a067c07100ea03cc6a68d4703060c0c0678d2c81e7062403a806f198e375c0b283031ae6033e0d080508003008c03f807100ea01bc1a480cf00021e543f787c306723534663816b1ef61fac14482991b99000603f8023019e0d24038807500de01cc00087a70faa0cd40d68d4d198e1b040b5869d1ee63dec42240018046033c1a4807100ea01bc19b8d4d198e059c0b28cf11ae600040c58e04800301c40398fbb0d8a1d7426780010f9a132499c87c91eba1f1a000c07100e63eec35f86b5066e05342e982a5011200042788614819f01c43eb88010fee1f1419e8eeb0d8a1d742648e99270a1fd42678f5d0fe5008e0388023099e03cc06781450fae1f147758ef92705051602780cf01e6008c267807100e605143d582b10f51051603f8023099e03cc06781450692062c038817b01721f0c19c83591a8a068418a876282f701c40399219213a173c2e981e103ca12f481287ce828b01c403982b30f29033e0798023099e01fc038804f02e2033c3ca87911e02098c0ca80bd028905c603f87970fae1eb4038807304c642740f280bd03c2409c3fc40cf80fe033c8808340819f03cc03f80cf1c8e008c26781710da644040bd87eb05120d3c8c183330ec61d3c0edc1db048d05ee038807324320cdc2e782b5097905c6038806f00e61a6435e8f731f7644043f540f380fe033c011818b106a20043d387ef01e605c436986bd20e21f042a5832d05ed05c641a806f00e6440442282891ee6460c34b87771dca3ffc83887c081e71fbc3d3880100e201bc03983490faa0cd40d68c930d821a747b988450c0e05c469581a10eee01c418a8d44819f008c0c5807100e6033c40087ef06620d243ea83351a71033e011818b00e201cc06783170fae01c403983490f8a0cf469c40cf8046062c0388073019e0cc41a487c3067234e2067c07100e60cdc0c88d38804701fc037807301e6008c0678cb502d605ec7bd834082f701cc01180cf01e601bc65a81651abe01fc0bd8801026206846e1877703be0d220bdc0730046033c079806f196a05946af817b0fae06843b181df06921f0c19c8dc283bf0c0c6de417b819e01cc011807102f6174490c81df060236f20efc07303bd05ee03980cf004603cc0378cb502ce05ec7d787f283bf0d243e2833d1b8505ee03f80cf00e601c490c83370b9e12f479d82b4828b01c4039879d0f2e1e543d381a124321d7c2e985d10f26077c3cc40cf828a05ec06780b909aa105c3ee40cf819e12f4011807f045e310c1a0422f828a05ec0388073063e1af4369822e856b01c4039831f0d7a1b4c917834f0342457c1b7422f89aa13c41a884170fe905ee0388073106a20043f7831f0d7a1b4c8964145804603cc03f8145061605ec117813182d6059c098417b89ae17f419f41458046)) (q (ReplayFast.packedGroup 6 0x1994522419da4b23fb418492788337027c0b840739b0a01cc6518cb6833311e469441898296055c6d48daa8103020406f41578336055c0c4806702a506268c9815797c62adc0ce8b57009e293c0c48199179e036c0a98609161e11a44bb86a30eba41dc2678509032a466c0ab8e2e82cb42cc83b843b06720a7436c86af0c520d3c1a890f11cde027c0b24199956e013c5278199033a2d5c0c487570eba1aa436c9403222625da0ccc19d16ae0ce40a4926517890626157926117ae27a40f2819d16ae06249308bd70332013c52789e903ca440455b8607033a2d5c47f8be2833b1eec0ccc199033749845eb41998bd2054a081c311020506265ef828917c60bec58740018002187a0bdc0010c3102b600080ac82e3000430e41698002463a0b2c001201d0516000904a811f0004047413580021b6a098c0010c8903f60008648819f000430d40c180023b2a016c02d16f5028614b8f30811b27448cb89f08117022c0cc819716bd022e45a819d11c100a60148e9b21fd02267a9917a80ff13345f5406f80de2e8403f8f4d179501fe0448bf300ea301c3dd8b6900fe2b24046808b11d1023603a8c0700de2e840468c0507462fec8af85591801023603a8c0700de4de45d0408980ea301c0378ba107462fec0278a6100fe2b248e58c011ce641042dc80bd08da3a141c386ad0e4e15642228c0506c227e203fc0752326301a03ac06f174217a41d18bfa80df01bc603807f20da30142b0807480df013c530806f00ce158c2b48ac9180222f45fd407f81122da403f8c070ad6158c60282bb180102260278a6100fe301c474806f22ba17ac3a1874b0cde1aa436c8089130e3f740cb80c3018249a478183510aaa09c41a286c90cce18e409a408980fe301c027806f22ba17ac3a186a914c202345fd808903c23bb4590408d80fe15a46034089861a2c447d0407f80fe013c47483111fe2040c6008561180901fe5b4807f179623a40448bf323262b24045d00d1641022603f91cb23ce2f2c60083b711d201bc56480ed020101fe8a98bfb0bba3a842b38c0480df01bc47484a9094a127c6038bf31e5a2f2a037c06f180e0c547ac8e6d1796125c5f9406f80de2fec24e8bcb20c6315c0f7882c80df0f3c03788e90952129424f8c0717e62f2c8e585dd0d96394c513406f80de01fc18a8e5b20da30042ac8c0480df02240378c068113127400c8bca80ff036c6034075a2be3002039cd850c9a093c6c5407183060baa037c5df1d5101162e9907e801b003403788f907520114473800d1ef901be006885b00de148c26588e71d660b52006c00d117e017c47884c92666239a037c00d117e183c0378e49059d01be0068661117d008e4848050801b01440068903120e013c018833700de0c1c011400da4c2241c00688e71efa00040288337009e00c414f800d11ce1dd40a6830710de06e48458eed23ee189417d84b50d4e08ec11e809f099238fc62186190c0a16140a9406fa22e00360068906803f02f4014400d84b2013c018800d003e0ebc0dc908b063a47da011c86f009e00c414482fb03c2418c0dc401f90b6003419b804f00620a7c93081b92411003602780310cca0034149885b099a0efc478400d809e00c4481800d10b61a8c3ae91f302a64bf4167808305a9003619b804f060e00c2000c00100ce008c3f7814500e6007c3ea8e330d7e39e4000884f00fe1734359927901120034045806f0ab61594879867e80df01cc00f87d51c661afc126883e8047008c037807100e6007c00085c720fa15f403f875720361d0c3698e9f1df648bc140859309ea1f4c34987cc80df01c4039801f0002171c83e807f0d660034046808b24f20d94427402380fe1d5c00f87c3216615f400080230172036c26687e500de1df2011c07f0eae007c3e190b30afa0004011806f0fca15942b487eb0d721f62037c5131f324a7c0328383215e4842011c00101f249843f2401f819e007c00080a103b220fc00f806f019e008c02780750eae028400081d9103e0aec25e856300263ee4503857d193220aa037c06f0002007c06780911075033e03780cf009e1ef4000806720c61f4c0f081f902621e8a067c01f00023f8c83180671ea20aec20c8e55083e12f47c3822880df000400f816900ce07642c780230abe15ac25e804f019e05943e7881f03ae05c4037879f06da1324415406f80de01cc09881e113920a0412a869701fa3b94838417180021dbc71e9393102104c603780730261059600f800100ce07642b580b50002157c85484bc819f033c3dc40238002007c05081d902e2013c01187b90f521eac3e080010bce072c037807302ca1b04362869d0eba420c25e92fd204a423c3c840cf8002179c0e5856b1ea20e7c3d74023809e05c40508001003e07640b4800100e201cc01184bd0abe20ec3f580cf20c5008e000817b0b8e3a7c28c818900461f943e7883b0d7e1b14152833d0ad61ad43ae86011e36075c2be90e310210626038806f00e64bf481281e1213a1f0c3ca824d0d36095a0bdc07100e620fc3f780cf204905c6050801f02f605c47f190631ea20aec7c38e53083e12f420b822882f7000400f81d902e2004c2b182bb097905c6883801e82d31d0c03fd261009e1af401185e9000101d635e8001004607643078e490bf61af434c806f00e60c9c03f906f00e9) (ReplayFast.packedGroup 6 0x434053843b028902d611d85750afa42ac9758a9080fb171c80b82fb109e406421d81c90d2901de36a86b522f5012e0e58bd915ae214c42040478a6e055a020c3e5001100662ac822c8013013c00c87bb001100a62e8833d0e75002600480290031002603e8b49008e010400c80090c1201f402585b90b8a177c2378aa9017a0ce474286a70d5238fc3698603009b1d4c1a8404b801239cc00c4047803200248e5807d1771010600c807d148200a68e580098012464c00c4013817a00a2004c01901ce3fc40208b45285a00241d78012801301040278a2d151e2d145a78ae92816116c77f8e8b0d4e00248798f07008e273a020c04f0082291c5578bab099a25bc02590f10d521324369806f08b63a2c0048b5d1d2d012e0208bab148e13344b7804b00262abc2a184691611012e8a880e68083039c00c80b5027601044b2804f0216429c8af8008808304ec05a83390032039c2ed804f021601dc0208faf0d963cec4ed80d1144e012c1ba804d004a388488f801280ef02d400c813b009e042c14e8159029a201c073828502be1aa403b90f121d6004a0afc3390d661b4c3ab8e6f1fb20d3c83b90b304fa027c26e817a80ef02d400c813b009e042c0ac81950d521af487989db065e01dc05c4159827602d419c80e700320d4436986d50d521ad4027810b053a3a148788fb11cde02f40f0820702b23ebc08c801282b3006487989db0056457c1648284827702d400c815f001206841ac84d7050a056402080b502be00240d080e706720d443688e3f216615f436986bd0a3215d411d8c450275056605a815f0012068419c80e706a21b4471f90b30afa0d6426b82850a32361c72391ee816b057c5528009034202d4552940f00560a144018a7e816b056402689b30512013c05a8a130d8e0bec53f415f81ce457c00c415980323cec073412983420d62073c07d17722aa45d281590026039c5a4815f099a25a40158285228a1d5c3ae86a90db204a403e8ba5099a500c4b4415f867201f44ef84cd099225a45cd804f08b62904745829d03ca0984004415980321eec03e8bb922a60a145548ba5169245143ae86d90032135c9b789690672056474b933d0011056603e8bb9174a454c14284d700322aa43058b49067245143ab87590eba1aa435a86d9009e29047428fb11d2e0d6405e80eb001204b60ca8f168253013c520407d81ce01f400c8129266601bc26584c912de4b2c5d541298252006488081ac8253013c03e8aaf148e2d3c4f2829d025204b45d584c900de116c745932d161200248ce900d100904b603e804f148e02d400c855921e60134353906d0d623cb4004932d02be2c22094c96f09964ccc037407d825204b400c804f1426440403e81b2825304b4094804f143d04a6930833d054a04b409485cf0032004c1478159050a013c83689a700121754076857d05be47f47bb415980260a3c8828018825b04a400c8159025a06e49308607002641b400481cf1dee0a120e7c50f067a0a742e7936b26061acc31486a90d7a4d3c3ae90f11fba3cc422b8f7703c609e433541b982b204b419e829d0b9e14d402690830eae1d6435486b51de60b7c05e81b9208200620dcc2d700323ebc14287bb06923aac7cd84e9087104b609489c102b204b49998200825b06e400c906d0f1617540048ae90afa0dec096932e82b300640ac804d27ca04a40ac804d039e00642e7910120da1e2c2ea8009151e4cb42be903f1eee3c540ca875712560cbc16141cfa7ce00620dcc1f303670a3c0094129825206b602681598ab202d203ec01923ce01f2094c1290032013c8808a1302b20a7c53f415980324404027824924c2004c3638a130a1e173c0ac82b8825304a49308013051e143c02785cf003241b40048103145a43cc14e81598d5a1a9c311872708a23b642224129a4c2004c027801906721564026906d00120564859837b0eae1d640d086a90d6a43cc0948f2d02be287a0acc04f003249840098559009a181c19c85cf0afa14e42d18281069e1b4c36a86a90d6a43cc93c8a1e82ab16dc7604147a3e61a8c3ae40ef86721152073c7bb003101f606f84c907521fec51d4019a4c2004c00c80db00ce006203bc3370599006603b8b07177e03bc4b6801900fa2d340268337060e278c0ac80e681df00640268b07177e01f45a686a30eba47cc0a982031e2a00342658b9f08b646b42428f6f0a36137c077407d80fa25b42658b9f08b63dbc03e896d09962e7c22d8019009a051c00980ef0ab2054c2f185190971051e0a386cd1751051e9f6807d80be01f410c8019009a2ea400980ef0ab2054c2648b9f08b6432c8308147051901f602f802b03e6426c0d980ee808f00ac142401980322e7c92b8b07009e291402389e300322e7c0aa8b4d04060c1c03e4155808e278c14a83be808f011c3078019173e13242658ba90c5625b2023c04f148a2c1c00c8b9f169a011c10c8013177e079484582fb1dda0a0435384c9096a035471f8ba90bfe1834034c57d0b4d011e93080ee803301dc02389e302aa004c0f28bbf00d20adc58380ef053e3bb43538e3f035a2ea49028b4d05564ce40068019050906b6034845b245505561d78069a4c225b415b804700d213345d4860d25b501a64b680ef056e183c2668ba909c2276403440479cd22d340238b07177e097c142804f02aa)))) (q (q (q (ReplayFast.packedGroup 6 0x1bf4313811f02420474097805b00ba05840a086690cda3b4432c80cf06d6023c07a83b3068a13742d640e780fa49845b04075809e2884027808b00fa28bc03f8a5f22ba12a42f5874b0db24d7c03a408b811601fc4c280070ad215ac4bf8983043a418a045c07f130a158c4c0407f80fe022c930897e811701fc045855d1301022e8e5800680ff022c003807f2396479c03790a715861574060d2611581022e003807f018601f48e58b631e5a464c5a882e5152501fe027807f24c23cec52c855d14b501fe0278a5d009e001c30485ef0bb6158452d4007809e44c40738007220203cc078806f011625f44978851053a0ce4486938f00fd022e06080f300fa022c03780f101ce001c8538359220a36d2079c0e720da001a078c07d21cd039e03e90e701ce2fc404ed2610139039e8e7804f1232039c0f091391dda1aa436986a71c7e01bc9a1922f09ea406a073d13920c60276033807d000203e4560400783da01f4873804f2262027403e84cd128601bc003898501ce0d2449780f11eb22144827890c81e30cdc4b8827509d240346ee831510a1039e04e84cd000e464c4c24007813a13344a1806f066e001c2af8725130225c49a484a30012202407c83a312fd027603e804f16be037c4be80b9013a039c0338bf081cf2fbc0378337028e3c545f6915f11c1027602780df00fa02e44be8bef013a2fac5af8abf01f20cd45f88f1500de23840a3915f17d9027602780df00fa02e45af897d17de027455f806723262fc204ec33500de1a8c0a3875d17da42cc288857d0aea06dc11d815b05a101fe827897080fb1eec03f806700f901fe03e80fb227101f63dd807f2272027403e8087001102763dd807f00fa0024041913880fb01f403f87bb013a159c5fc409d80fa01fc3dd804f158e4044006809d0d4e38fc8a8815300de420c58f407f80fe01f400bc56b002d03062668abe80ff01f407c80c100fe15ac004407f92fe021c03f40c192fe1b3403f407d8f76498403e8c0301f22fda03ed26100fa03e40608ea517d5030603e926101f2281c15d80090ac62fd203ec6610f7644e200bc3a3001100569308bc280230cf415286bf0d8a1d1435a875d1d3e4e0c78d84cf21722f0a003c94312fa3a4c428400185ae000407c9333090d000600080070a6a179c79082d701f200044cc80070a6a17340278a73053a1d1c9ab8c0f2512280447d400780020b5c07c800713320044612856b00123acc97140118b16114c7d5400785ae03e4610400185ae03e402780070bce00040088281002a005c03e820701ce15f42c58e8903c20304389800881cf0ce416b80f90b46169430680f10e4a039c4c98bd7209e442a078cc0901cf1464394407d853a0a042c783390b9a03f45488e8f0afa027c2d1807d0c1a20a200bc2d701f2001c027800100220a042c78339123a29b42c58fe10c1a03cc889936f10ae005c0044015867209cc1378a91053a0d1a008c58f06720b5c07c85cd2032002c8ec86d50e8a1ad471b801104fa0b7416d917b053611ec5368c811499004621d83390b9a162439686590d061c7c2b684a9093a0054078801105520834737401585b60b7c153820c80030b5c07c804f000e1734073800b23b21b4c36a86d10d521d1435a8e3f1c6e04ec2c18001123a132c0a48a5880030ce42e6829d221e3a148bd81ff00aa21040e3810d006e029c00a800081cf0b5c07c804f06721734073813b0162164c1448821121626b43ae8e850db2056c1a8413b85ae03e4027800e81cf013c16b80f9001e0b5c12480f9009e001c19c85cd0162164c41087570eb21d7435e86b50db24d541a889471fb6289200bc4cf21721b4471f82d701f21ae40a48c4a800f0b5c0738535067217342f3804f000e002c8ec857d0daa1ad42b18539001245ec35c8016800f001c2b18008800f0a04027855f05ae03e42f3874d132a072c14e83390b9a04ec29c800702b63a3a09dc56300120ce42af85cd1eee405c3ab87590eba0a0435486b50db20d440ca8197009e179c3a681cb11ee3a140ff806b0675039e29a80f901cd03f614e83390b9a3a3c487917b09ea18a48a540e78ac6039c00440f381e6302a073c55f01ce42fc7d6862081cf3d341ce87331b6601ac80040c1a0c603e42f383cf0ac61d1c5db8ad513262dd419c885726ae302205ac4c9159502c635386a91c7e1b4c62e860080ef0bec2c990aa809715ac004855f0b8e012c5ba851900ee081c34091871e622d5435f86c50e8a1ad43ae8f1b0bd501de8bd8a910d6615f40a8404b8abe012c340917b15221ad42c98eb080973cc442786c50b261d74410400f937e179c0e58b2f10a601dc56b85e703962ddc4df85c7001e405c0258088801f179c4df8b7703962cbc56b8853001e20e42e38283050e01f4025882121561d5c12585568097081c2f389bf16ee072c5978ad7001e307428c80cb0afa47bc0258bd90d4e127431f8c3280fb2a44487843b0b121c5c07e400f8b8e179c058805905020a1c05a80e71c2e003c8bd407795ae20e45bb807d0162030402cc059069e14e403b40c18b8e179c14080b504da039c5488e8f121e10ec04f80c081cf081c29c871303c242aa05ac5e71e6247dc35f81e10d6a45f4389407d8b8e307428c807d016a3cc416892590d7e1b1435e86b50eba1b4c8bd81ff0c023aec78d835104de) (ReplayFast.packedGroup 6 0x2c74680151786312c5f5929700ea0d6200ac00726ee00460258029002a008c00881a100de002c14e85d3067224340308e8f271e02f40f082071f5e2f0c1d18118809700a400a915100b100a601180110342012c03781e500c2494c0268019158a411c2b386d300121aa432e82be802b012c01180150022068403781e524a600a40308b1d009b002c8808a828053008c03780110342012c00a81e500c2002c2c7919300c90056011801100de00a414e8339121a4e3c00a402980320302008c01100320304008806f0046002c14e83390052182402684551d0a005605e8faf002900a69308bea802300a40058609009607940378069002244040058f3b1d422b0c2dc850f08de11b405e83871fbe0afa008c06f0096002c30480690022472c0324069809a43ca032c5230c8d00a602581e500de00a45f783a705122afc17d80dc8053012c011806f03ca0adc0058007029a02e4040829f0d4e38fc3588ee5220200a455f405980322b02025c059000e00ac0254061853a0ce4312404b8016464c025806110362f040038059065e01bc011834b157e14fc14e80ed1fb21acc31486b5007e1aa43ae86d51d0a42cc1a78351017a05a40ca811708ea07c47288d2680c301bc0038059065e008c00c80611562243405e93ce80c3068426b880306b22a0a02ec4a500110166025806f0696002c4f8808d00b23cac1ac919313690166025834b011a01bc7d780bd2336270a025c06f009600444da8339053a002c30480231dee11544f34051853a03ba025c00b0c12392c003402380de008c433800b009642ec028805903ca0bec140828911ca112c92d404b91c2012c02cd26111c5012e0118867001607940288337053e0bec312828909e223948d382428047001c197802300dd007e2b080088033464c0054011a3ce002e037800b00ba0064003804b00c20ebc5b08ac1067200445fa85630012013c52c806500b22fac140874c80230064030805d0096007c124800700160ebc5608b19054a2d8419c8c430b163d8428c823b1c8e0c6c008917680cb001c00c805d00960ebc0308b6109da2b0200fc06100320174025800b000e0194828801f16c22b045f583390e4a00ac5e1401f803e01960308007075e27ca030c5e90031012e0338018803f07cc00340178d7a1aa47768ef303c2007a005c01900ce002c00b8bf701b60062005c019002e013c02e80670aca157c5b08ac114b201bc5fa85cd053a0ce428c804b13e60a248b1808900161b5436882070afa1d1435a8e3f23de17ac78d8bc28097006403380170aca2b040278a5900ba2d840378339053a09240258b18802f017400c8061002e2d92030c01900c201940338ac480cb005c00c406180de013c0308a5d049a1afc3ac90b30afa4a7c11d8c451639018619c80190b9a001c0f9804f0abe01840ae89a914b6458c00590250da615f40f081a680c3001c0f9804f051226a412687590b2642ca02ec05b00ba2c6400c806f000e0ca40308beb1f062fdc033855f0ad62b045fa8009067a1c949c98bc280c3017c003405d8122006202dc51300ca497c00340298ba60cf49c180291dd618042a082de8033001c00c83af17f1006658f800700c22b1c0348b67003227dc234805a803301a45b3806f00c22b1c00c8c03009e297c0f28e890d4a0172034c0191806481400340618032300c0039205163e0064601806f16ce0cdc030860d00d227dc0278a5f053e079431282fb1dda065414086a70a16169c7f08e3f099e1262034cb1f00de0cdc034800680c32c7c0378b67066e001c03089f700d30c1c02d406197e2016c58f806f16ce0cdc00c8c03000e0a7c0f286251dda13c40d086a7001a38fc06a8e8d0f95017652f8b6717e22b1c8a1829d234e13c4312401980322fe41d4800700322fe423380190a562fe200ccb1f00fe006435e86a900ba27dc0278a5f053e248c003808500de4f6484b823b240e2d9a02ec0190d52013c52f829f014a0ae200cc06f0eae00642b3804f0012297c02e89f7014a2c7c0308b6705120bea030c0070a32017c5f8806117922a8c8718241158d018688493850afa4adc563405d809e297c0378007065e021402e826727b20a0414881e116ce0bec58f405d8ace002400c8757163e01bc2c7800700ba15f42b7820f241a49d456383fb0bc6085c0d7405d80de001c2a392b717922b1c9c2857717e1016e0278a5e8027004c190400780c2027403e8c03130a01a402e805b000e40445fc80c513ee020c03fc567001101f6037805d00b6001c71c806100fa2b144978069062a396c5618147150501f6003805b0c1201a402e806f00fa013619c86a70d5238fc369804d20ed01f674280bd08de0c542dc936c80eb03ac0964069809e016c003809d26b6297a030d357000d017603e805b000e02749ad8b6680b7016c02e88e3000e027400686091ede418c1d485b908be11d403085f280bb001c04e805b001a182403e88b5009e00c4037805d112201d4472807f03ca443c744828100d101fe02d807511ca0274003800d10ce0d840554075809e016c00382cb047d017602d809d000e479c006405b800e013c083805b0596002202dc08b00fe01f402d8b67032e01d40618b1f233601ba02dc08b00ea030c8ae84a90ad2039c0cb855509f23c0c2f58f0d24d2499c13887430e821d2415082a30cde)) (q (ReplayFast.packedGroup 6 0x14940fa402d8bb20b82014c4c9136d008e978823304d20a6200cc4c901bd004601480231d66003c00883a30031004601180110053008c04180868047003c1ce8f4d22923b840118fc5088e39fc988901d04b605b4840829906920e8c3778d671a1e37646e38ddb0222003406d859704fd008e1ce8475073a4524759800f1e9a13a41d7809b0046039405e839d22923acc003800f1e9a00b406d8028805b0e747a6800f1d66026c19491491dc2001c1e785fb005a0d2c2748d171a420d741af8d0d19fe00bc6248039227900be04f814d005e018c3198679001606aa01cc22b0a4e3412011c349004500a66d985cb0bd600a43a1402d801a132404c402989921aa4059402384b61bbc6ee401981b607d2007c067073a013c007914900463f1422384370e7e0ba407082130a0e00640c783c08047013c1ce800f229200e48c98f4d012a1ccc39f8213094e008c224829900520f340a984e918ee16346d740298426001c02781d307fe08cc0f084c917a6037c5b88c1b0172305c2e8807680470e7400791491e9a3f14027809523263e4c0b985fb0032035430940198e660e747a683cd0805003e027839d00320b2c01c800e80330e7403582ff0e0211b41098071187500467599138801f464c89c4001a4c2036c008800f00122a5c00085e7069226fc578801916aa3a3412d804b117100665bd849d20763b5c3a08eff0059005688886ba801f00440278009003200040078a73002a12a424e88fb1d1a2f7200ac5cd00523ad481687430e821d2c01b86bd0d621b640ce8b32801f0064008804f0672003c011829d0076434c01490bf205a3f4c3a0874b0212005201dc011009e006400780230002041c746827700521d043a580159c7e1ac400a40238672000409f82f30e4a42fc5268e8d1015003e00c8339002200040a6804f001e179c004803b0192096c1a48045004600c4025c4a91bb5008e2758023224203da011c4a91c6e032c3f18022808b26b44e38869053a12a4982916109a6431201dc009007615ac501403b89d605342f380090ad600ec41c80231c6e12a424e8b4305a9008e14e83390e861d043a586a91c7e1ac436c8165216607fc8ec83510b0a161c77a828702f50066008804f001e002456d89b914322a1c06584a90946127444a8acb156a3a343ef8fb50089003e00885e7009e002400780011266286456d8a8710624d0474f8acb093a008455a400f80220024015801900521d0471f800f15b62ad40118acb20a201162b58ad6804726fc777401980560024850905f04ed003e00485630ad60cbc0158011009e00640078fb504ee00a434387410e96289471f8164803300242b58b3317ba1d1c612849d058d00568168eb5006e0a742e680550db242fc0ba83391dae3f440b291d91cde10ec139853d0412027c09880ad1f09004600c81d90bce002400884a90ac60b5415d88f48023008c00c80450022076402f80148047011400880190046076474f804b205a02f47d787410dfa001c265804d12ea39d442a404d80220064011804503b23a7c3a1804b205a02f400387410dfa3ebc35e85e7065206fc0bb81391dd62c3473a8258809718440ec8e491d2101160ec8023225e076400c8023000e434c014874309921af460780b926d23baa011c1d90032004401190d300521d0c35491151de640b454340299d3e4b7a011c61109c2076400480190ad6198486e4019a6660064008800900462764022804b017a00a2025d0f5031e0c3c7f4402983b200a424e856b17b101163a88022805307648168e90804707640fa8019820e00440ec834b029a0ca40dd8e8d0cb6036413b8177030e0c3c00c8007189613a40118d171ade3ad48168037014e031c7668675099206a2011c1d90169006646d80d91f7a107417c8f78802b2b6c4cc8f0d11f500460ec8305001200442b58a6e80230c140ec80090576158c536400b8992001e02d80150022008c5b2800b20da01bc00391050015001e00c8011002a2a4c45a8b5101da001c004849f009e28bc14e800b0052472c08083b716c500a600c8011002a2a4c5af88b715d9008e00a801116c2001c03f40158f76002a003c00b000e1eec00883a316c244145b293930ab22d8a003c3a30016001c3dd91cb0c12005485a801116c615645b2400780161eec00c806f00222d445af8a93000e22d43aa8aec800f002c0d28006802b004400587bb16c100460278011002a498452c4015809e004400a8019142900560278011002a2974037802313520a242e981250022005452e80231352156452d828914420ab46c34023802a002c03785d30022001c0278a5d1442008c2be857f14b6176c6c38f6125e208ec10381a2804742cc022875d02721b642309360802b00540838023091a01ba011c00b00220d2c027814f220a008a00ac011002a024a011c4eb00de00440278031149204a200ad06d00150046005801500224cf400340158016005403780230672174c14e8011000e1824026802900950136005806f00460ce414e80112032469c487828103c2081c18a82308097001c746800b22be2c0a014c50f0a6a148c30486071d1a3a2c22888590cc5008e008802300160c0c1c8800680470054008800b062a41b472d8064802b001c0089149002a0ea402c401580de0044003800b002a1824921401586720a74003801101b2) (ReplayFast.packedGroup 6 0x8476a40458062003c02786cd0e7e0312018c01f001f02441d58009001e08541cb9210801f00c4004800f0b7216f422c91c4801f49840188009001e0dd41bc8e6700563a342258e51002a08cc97991670b76172428e937f01fe050c05d400f806200242a885990bf63924004906512a207f47459245223a03440b7800d1ca204140074031801210041d283fb1ab202441778e8b042a074c2a8859d0b3208dc724825a801f096c08740098012002c0974009808a112402286071dee498400782d700a210f41c3804f20da394407380b1024e002446b88fb1a8200c445c88eb053a135c48791a72032081c8094009801228cc53980df14aa293419c914501e603b437f87588013175c14e800900222f345ee833903423a3c29c837a801303cc0048b7b181e4034599400981ea03b414e813b16d620a419c90a71f62035437f86b70d521b5437880b306a20454004413b81da0a7416b89bf252d049e0ab8c21181229b447a8b7509ae0a740768dc48163016c0ab80b11702240460a900d167102c60588b6d01be23b485380ed131648b47258520816303c426b80b1033e13f438d87190d5238fc83b88bb024e3f744ac40b189ae0b5c72589b11dde1d5c3ad86a90e3a13f41b3829d271e43cc435404580a2007e005844e801f007c058919307522b5c0078044816344043dd80b081cf0c4453c40b180a2011483680e70c0e3bdc93080b1152e2b6c55a88950342200c54340b181620112073d261159602c6224805a808b007c0289193159a2b7457086071dee055c26b843d20da225c073849b1532380c38c87211c7e1b6488493912305007e00d800b008a007c1d4919315a90116028800b003e01fc1d48c0900fe007c0278a6d0f7630845ba85d3067202c474280bd0089049e0278a3480a3002c097935b089604bc3dd8e6d1e5a013c8208e730bbe049c09585c51caa01440ab814102762b8409f8900827702f409d8031112e23f47428339016104ee0ab8e5501ea04ec0768add00fe0ea456a414191762a6409fc0f501da04ee6918103188d014609787bb1e5a013c73985df0c12007c02d805082632e145f38b3d15ca0cd40a54051875223dc5ec8c2514de2ddc0288ad6825f0ea4096c0cf00b60002056c0ad00e2134403a404980aa0122004c3f9001104a61d98008824b0ed4004412187a2002208fc3db001104761ec800882330f74004410b87c20022084c3f50011040e1f1800882030fc400440fd87be002207dc43f001103e61f9800881ef0fdc00440f5893e0022079c3b7001103c624b8008800f105c00340ef8826001a03dc03300f5039e0278102815702ac0e54029801600241d7802881ab0ce4369815f06a102ae93080d48123002c00480ab2666001c265809124c200a2055c0e7015603ae306844b1091039e0058009019e49842ae800081574ccc05540dd81ce14dc06e40e783320b8c23d8e1e81bb14e434640db88060f5400440d985da002200cc04f0031003e2ae800e807300e406f40c181823ed206ac00b001200a62b38001800200a2069c001244d0036000800c816f000405b40af800202ba021c0010085033e00081528197000406940c98002475a062c0010389030e00090ac818300042c040b5800247c2056c001227502ae0009138814f00045f240a580022c4a04ec00114a5026e0008af6813300045b8409580022e0a049c001131d024600089a0811f000454e408d80022832045c00113f9022600089d2810f000450840838002305a040c001170d01f60008c2e80ef000459f407580022fa2038c001183501be0008ae680d300044e5406780022cea032c0011519018e0008ae280c300044f6405b8aba002202cc4c3000d015622d8006809b1194004404b87923ce413d40498982001a022c4c900773aac003402fa0ae001a014c03b005200bc022402980524ccc1a58c2716620b1414f804917b6430c2e890150c060a043ab875d0d521af43518eed240e265c0f0823b04960994502404986960b145989333000e309c02286cb18ae3ebc1cb80bd01a23bcc97486a7096a38fc9a2938315b1011699990fa807b3d4c7ec403ba66644f2017c05f16f100b60b593888053013c538402387d21014004401180462d649308b550022002c004855d1e76055a011d26116aa006e005807e80232d6c000c00b00ce0002007c0090017013c00580111d4e16e4739400b80223a9c2dc800f0f760e7400d80290bde17e41a48f4d26f23acc27480070b7a3f1405e873f005a08548c6913f005e0ffc01192750b3608cc0f0800b0216033405c8ee7096a12dc70240238afa08542f785f90f76001c20d802303c200ec0ca84c9021603348fa80810c4a1a9c5b9821f152900ee2fc800702f204e4264810b019a00e697480b8805f003c1ce8f4d22923b847e28f9302da059c0c9402d80223a9c007839d1e9a45247708eb309d21eec22e800726f24004113858d005a0ffc1aa402d86920624540857b136213446d7402980220d8c753401b80223a9c2dc85f500220c540088fc51d4e16e42de8c390092117c00d86ab073a00f43dd800f1e9a3b849bc845d08a202f47598007074610948008f3f0bf2396c0118207044609ac01484c9240100a60e1800703ba00640038029053a3a1435386a90d621b4c016802f0ba646d442e90e117ce411c4f7402f8c46))) (q (q (ReplayFast.packedGroup 6 0xc63480491ad5000e00080031ad6041c6f88111022e344c676801523264b1a001c001232600047368029020e070c0c08d13000605b4676810d1be1000e0008107030a37cc0c08d13198600140138035006601b46f18d9325820ff41108df11cb6379c001847b0a76055a002c029198606046898053020e060c6ec81851be605fc6a481c3029a012c0018221044a364c6e480a300363c9c03d8271000a01e431b8df51b72163c09a858d0a9215bc2a2404b8002060c6ec81851be6060468982d90e6a37c472d847b0b1a48549608abc8093046c6f8401380262f9a022c001008a4984607805b1e763052022cc1924c201fc6074043802a47847c04037806e237c07888f2806f03d402e8bd4805b0c0400040298f76000200ccc2b16fa055c1058b34802f34646fd847b1bf1004e8068b3c801b058c0e140079c3638940858c8280034984048800b0002001c02780490155001e00380190003002c00a8001001a001c0098f0b00c5004e00a80ad0382004c0228deb016e382417f80b506923802006c001000e002c00a800d0a3e012c0008013016e382474585b9081a04b2006c0010016004c00a832f010a140c00381b1038202b47048e1c8003002c000812d01d6005a000c051006e003400a800100c200b414083bf00520232000c3370016000400a81e505f6422c776828902721a9c71f812d008603ac0534051a6ae002c0618000806f000401b90510016030a01bd051001a199400bc02900f900360a68045002e0034060802900a1003600b804501360a7c04080150022002c0098001011206f40f2800d057203d435386b10dfa386479a808f00aa432c01b838708e603440969061051900de022809b053e02240f282b90d5a1c9c2228056802f011404d829f01020054008800b0026000404c872f09ae005c04481e505721ab435384c90e4e1bf402a85ab0a51005e02280170135004e0488093006e019c0098017802e19940418070802f01140418098802701942378091006e417c00b8067008a020400a8075001a024c05e8ef30d4e1ac49bd806f01c603441d8800b0026032c0e9825d0049019600a8091006e417c00b8075008a0204006809300ce0a7c1d8800108a2019405e80d71de61a9c35786b10b6a4dec06781d300dd01960488f43006d005e0338091006e024c1d88045002a002c00b905f0cca1acc00680111c3203cc0478065019d019e0348067002a0294067800b01e501a60488045006e0cbc05a83492042011400a825b015e06d2033c091076201960e9873e806f024404983b10002005401b81e500ce01dc052800b01e6033c03481bd00ca021c2de90e4810f02440338093000200dc0f2807700d206f40328015014a002c07980cf0762432c2d880870eb2022c04a4065808a026c00a8065015e48b204ac5e3243e170c1cb80ef0709022e022809b002a02940f284d920d2469c2be889300c9021e033800b002a02940798519019d01a600080910126011401b81e500ce026c03b800b002a029407980cf0172034c8d380650992015424140678016019c034800100fe01f2034c01500ce433c06540678126000401b81e51dda1aa436986a71c7e00540058067066e422c71d8139008602c40534067801600040228015002203cc02bc0cf008a01fc86780948087174430184cf09b200ba01bc0450122024c0a68001002a010c044806900c2021c04b808b037a0034005802d0ba2015c0928129006e180c30084cf09b209cc01781392116492497481e303ce027c033402da02a00b426784d9027200ba01bc7570eba1aa435e86d91dda3bcc798922f03c600dc05f826d0335025e02b88030d3e4ce4050820b013e1d5c35486bd1dda3bcc94580370152002c06381250c9e4ab2049c04f0126005404e800b015603cc07580ce8127037c041c4c9000d0126075812c808b011400380490992020c0148092809348140484007802a01540038097000e0122049c4cb012502de05681c11c39019e05f817080c73ce422784208057055c26c8136802b0054033839522a60004005807f00c600ac8a9800b002a02c6867812c80cf013c01591530016005409685e1000201fc1ca8faf017a0b04867857d00fa019c06185d30d4e0cf47f2402b802a00ac0484067800203240e590bd00c500567d78459090a1ccc23685dd1eb2289c0278ea10016454c3dd8067091e419c074802b24220a640368e53002a04f2033c73308b2121423685dd144e3a8400583c70bde17e4033921126fe08547e091671e9e062c20e832480cf17742f78f2d072a3d6400584cf08b211b40278ea1017a454c3dd834900ce118c0e180211aee003c0808d7480cf033405986a70d5238fc369805f00420d4202fcb731d322a52028c067016e013c04a8307039501163dd805f012100c60188d7b02063142018c11f0212313a00dccc31b9209446c9400f8016003c00485db1ce6006c2274021931201fc1cc401b801e3cec004400f87560ea420c80010036002c007804f039600040048021011a03240188e51008a146491240458002147410a80c3009e3bb4356869d0af20d5c11d8253046500c602781cb072e0d4c28d821503fa02f4235921f00c60a7415e86a70af23b9411d807d188a019a010c41f006200840be80908043107c1cb803100123944022851d042a07ac11a909704b6) (ReplayFast.packedGroup 5 0x7402d8688800b10f400f801b031e0224002806f0b1a0644000801d1bb6359c8d78d0f1bbe04442c888ee802f000400f806b0bf202240378079087a006c00e80050032009c00b81910b1a16446ef4027807e063404a8d66802f0224002801f00de10f400d801902ae16442c6801680330064608400180f201bc00e8005000207040138093005637dc27d8d6e804f01e404d806d0002007c03c843d003601bc04481c100ee01fc04684d1093637da000c0290666007c02885b900d601e421e801b0112009c1fe804100b2061c023800100e601dc03f809709364f1a039c079013601b62ac8082808f01e400280808083007c035808900f210f400d80050b1a00040208de91bf214dc2c88018808301e40c78089000a1634035801d000213ec6b48d7119f211f402340298ee2014200fc101000a007c8f0811f1bd1007e002801f1bca04841e58de8803f0014020811d07963782003c099000e00a4045401d811201bc00f806d011e001400e80d90796013679180da803b0014037808f00d601b40c28055030202242c685f9003a102c906807906fa013411082251f2901b6047806f000a0224036800b089e0362036c0510b72255200ec089010e01b40c0804f0136007402885b9026608140e68955046d01b600e80510b72255411c401d811e01bc00280790112021c027809b0b1a06040c2805100aa33ec0c1817f003a08c410d81d50b7201ac2fc8edd00da053403980e108dd01ce03d807300fa371a00ec01d1f0e0f34026407b80e601f46c88ddf00f632fa04dc15500a1006600c88fc809b016c02640998136026407c811d18dd026e6388dfd0216381a04ccc73023237fa026c1890102022c06e8dae801300240264007800e026463f811d1909026607c81191c3900a626884d9008900660148018804300a40104097805204c202fc02900bd0256014819e8003033400040938052048a048c00100521cc2047d2c100010236014857a811700a454040898e6a0002043c0290531020e01489be810300a44d8407f8052223203ec029135d01e68c9800080ef00a40f44075a54e0002038cf3b000101be736800080d717dc00040698bde0002033c609000101962f6800080c3176c000405d8c0e0002008c0290021016e014834880af00a45b540558052070a029c029118101462fa8000809700a44ea404980522dba021c029153d00d60148b8480670c54000400d8052003200dc0330001000e00091930052006c001888d268d009e00092c1004d006e000801b00674b0403580279cb6102a00dcdf1003603f46f3401b8086001672d80008007000c63480050302344c0898df0800b)) (q (ReplayFast.packedGroup 4 0xc18c80150a05001600180170099000e0048015001a3c2c004805d00ce00148a880170006001c018918d0e7e0082006c06700ba018c011400980ce01742274005802a036439980088007019c02e80150006005c227800501b100060958000800f01940004003800200cc030806900ce0154001800708de0214048400780c201a40338055000617e40b680e301a21ccc01281f720b1000e000802d00c201a4033801700aa001c07280110005001e030806900ce005c0c18015030a003423a846f2386024400583c50632107c003401180ce06140068195017a132406f80b30172023401c86a7233612d471f805e801b00ec006802e80070184034806700e2005c04380110016000a008c015009627fc4de89ef10e240344e640038302019c00a8045006e113c0028003002600440298043006a03b407d8d2680270054144890500262b9200bc0330001001603380550632399410840038006040407b8c5e800731840848dce8003002c00080750005000600a809b011201bc00b80050002015c2ac8048800301e400f843d003600040278089013601bc00b80050032037c03585f9003a2b2c5e68c0b053a165c01e401d8112156460c8acf009e037c044809b00320074853855917a2263417e80b8803323ac2ac88ee800b01e421e8001000a) (ReplayFast.packedGroup 1 0x16000c00a80690b720184237800500020362002c00300d216e4007846c8007002c033805d0006113c0024003802e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29188 : (runProg 6 (evenMask 217) (s29188,get4 s29188 0) p29188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h79 h84 h93 h102 h106 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29188 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4467 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z907,Z5298,Z907,Z907⟩,⟨Z1857,(R Z5831 u127 127),Z1857,Z1857⟩,⟨(R (R Z3233 u61 61) u64 64),Z7779,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u102 Z291 102),Z4793,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1182,(R Z5422 u93 93),Z1182,Z1182⟩,⟨Z2207,(R Z6874 u108 108),Z2207,Z2207⟩,Z3500⟩,⟨⟨Z535,(R Z4897 u127 127),Z535,Z535⟩,⟨(R u84 Z1429 84),(R Z5526 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2489,(R Z7205 u28 28),Z2489,Z2489⟩,Z3722⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5031,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u65 Z1701 65),(R Z5646 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2833,(R Z7485 u108 108),Z2833,Z2833⟩,Z4087⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4631,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z999 84),(R Z5332 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R Z5856 u127 127),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨Z3326,Z7831,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z343 7),(R Z4814 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1244 57),Z5445,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2252,Z6945,Z2252,Z2252⟩,Z3546⟩,⟨⟨(R Z572 u28 28),Z4949,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5565 u93 93) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7269,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3764⟩,⟨⟨Z777,Z5054,Z777,Z777⟩,⟨(R u102 Z1751 102),(R Z5686 u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2925 u116 116) u118 118),(R Z7592 u28 28),(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩,Z4235⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4703,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1046 u53 53),Z5358,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z2052 u38 38),Z6750,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3382⟩,⟨⟨Z446,(R Z4837 u127 127),Z446,Z446⟩,⟨Z1317,Z5482,Z1317,Z1317⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6995 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3594⟩,⟨⟨(R Z625 u15 15),(R Z4970 u93 93),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R Z1574 u15 15),Z5589,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2652,(R Z7349 u108 108),Z2652,Z2652⟩,Z3858⟩,⟨⟨Z803,(R Z5223 u93 93),Z803,Z803⟩,⟨Z1799,Z5789,Z1799,Z1799⟩,⟨(R u121 Z2963 121),(R Z7656 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨Z163,Z4771,Z163,Z163⟩,⟨Z1114,(R Z5396 u127 127),Z1114,Z1114⟩,⟨(R u121 Z2121 121),(R Z6835 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3433⟩,⟨⟨Z483,Z4876,Z483,Z483⟩,⟨(R Z1365 u28 28),(R Z5502 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2428,(R Z7064 u108 108),Z2428,Z2428⟩,Z3635⟩,⟨⟨(R Z673 u30 30),Z4993,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1652,Z5626,Z1652,Z1652⟩,⟨(R u52 Z2672 52),Z7439,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3991⟩,⟨⟨Z864,Z5255,Z864,Z864⟩,⟨Z1827,Z5809,Z1827,Z1827⟩,⟨(R u121 Z3058 121),(R Z7741 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4395 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4495,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z932,Z5304,Z932,Z932⟩,⟨(R (R Z1868 u108 108) u116 116),Z5838,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u126 Z3302 126),Z7788,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4798 u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1197,(R Z5426 u93 93),Z1197,Z1197⟩,⟨Z2233,(R Z6907 u28 28),Z2233,Z2233⟩,Z3506⟩,⟨⟨Z547,Z4925,Z547,Z547⟩,⟨(R u84 Z1434 84),(R (R Z5531 u93 93) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2503 u108 108) u110 110),Z7220,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3732⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5036,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5672,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R Z2848 u53 53),(R Z7508 u108 108),(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4111⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4649,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1008 84),(R Z5337 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1981 7),Z5866,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3339,Z7847,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z392 1),(R Z4820 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1251 57),Z5449,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2262,Z6964,Z2262,Z2262⟩,Z3564⟩,⟨⟨Z583,Z4953,Z583,Z583⟩,⟨(R u126 Z1542 126),(R Z5570 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7289 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3795⟩,⟨⟨(R Z781 u15 15),Z5200,(R Z781 u15 15),(R Z781 u15 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5691,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R Z2930 u116 116) u118 118),Z7598,(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩,Z4255⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4734,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,Z5382,Z1076,Z1076⟩,⟨(R u102 Z2068 102),Z6761,(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3388⟩,⟨⟨Z467,Z4843,Z467,Z467⟩,⟨Z1328,(R Z5487 u127 127),Z1328,Z1328⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7004,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3608⟩,⟨⟨(R u79 Z638 79),(R Z4974 u93 93),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5593,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2658,(R Z7357 u28 28),Z2658,Z2658⟩,Z3863⟩,⟨⟨(R u1 Z817 1),(R Z5230 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u67 67),Z5794,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u57 Z3020 57),(R Z7692 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4339⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4778,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1127 u118 118),Z5401,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2128 121),(R Z6843 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3445⟩,⟨⟨Z487,(R Z4882 u127 127),Z487,Z487⟩,⟨Z1390,(R Z5509 u93 93),Z1390,Z1390⟩,⟨(R (R Z2448 u103 103) u127 127),Z7086,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3644⟩,⟨⟨Z684,Z4997,Z684,Z684⟩,⟨Z1656,(R Z5631 u127 127),Z1656,Z1656⟩,⟨(R u52 Z2680 52),(R Z7446 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z4003⟩,⟨⟨(R Z887 u20 20),Z5280,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1831,(R Z5816 u127 127),Z1831,Z1831⟩,⟨(R u52 Z3079 52),(R (R Z7750 u28 28) u108 108),(R u52 Z3079 52),(R u52 Z3079 52)⟩,(R Z4403 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4599,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z942 u20 20),(R Z5312 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1894 u38 38) u53 53),Z5844,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u126 Z3306 126),(R Z7799 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4805,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1219 84),Z5434,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2239 u108 108),Z6921,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3522⟩,⟨⟨Z553,(R Z4938 u93 93),Z553,Z553⟩,⟨(R u84 Z1438 84),(R Z5556 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2535 121),(R Z7251 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3752⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5041 u127 127),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u102 Z1739 102),Z5677,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u52 Z2884 52),(R Z7522 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩,Z4191⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4665,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5345,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1990 7),Z6731,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3353⟩,⟨⟨(R u65 Z418 65),(R (R Z4825 u93 93) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z5473,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,Z6975,Z2295,Z2295⟩,Z3572⟩,⟨⟨(R Z595 u108 108),Z4959,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1547 u93 93),(R Z5575 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7322 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3824⟩,⟨⟨(R u79 Z785 79),Z5209,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1765,Z5696,Z1765,Z1765⟩,⟨(R u57 Z2946 57),Z7631,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4279⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4743,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,Z5387,Z1088,Z1088⟩,⟨Z2083,Z6788,Z2083,Z2083⟩,Z3417⟩,⟨⟨(R u106 Z473 106),(R Z4848 u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1338 u122 122),Z5492,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2402,(R Z7018 u108 108),Z2402,Z2402⟩,Z3614⟩,⟨⟨Z654,Z4979,Z654,Z654⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5617,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2662 u116 116),Z7387,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3875⟩,⟨⟨(R u65 Z845 65),Z5239,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,Z5799,Z1819,Z1819⟩,⟨(R u57 Z3030 57),Z7724,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4351⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4783 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),Z5406,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6851,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3454⟩,⟨⟨(R Z515 u15 15),Z4887,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1421,(R Z5515 u93 93),Z1421,Z1421⟩,⟨(R u46 Z2458 46),Z7139,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3656⟩,⟨⟨Z692,Z5021,Z692,Z692⟩,⟨(R u1 Z1666 1),Z5636,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2764 117),(R Z7452 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4031⟩,⟨⟨Z895,Z5285,Z895,Z895⟩,⟨(R u52 Z1835 52),Z5821,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z7759 u28 28) u108 108),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩,Z4423⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4619 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,Z5321,Z958,Z958⟩,⟨(R u102 Z1951 102),(R Z5851 u127 127),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z3320,(R Z7823 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z339 7),Z4810,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5438,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2248,(R Z6928 u108 108),Z2248,Z2248⟩,Z3528⟩,⟨⟨Z561,Z4944,Z561,Z561⟩,⟨Z1461,(R Z5560 u93 93),Z1461,Z1461⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7256 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3758⟩,⟨⟨Z771,(R Z5046 u127 127),Z771,Z771⟩,⟨(R u102 Z1744 102),Z5681,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2912,(R Z7588 u28 28),Z2912,Z2912⟩,Z4219⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4681,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5354,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1996 7),Z6742,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3373⟩,⟨⟨(R u65 Z428 65),Z4832,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5478,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2308,Z6987,Z2308,Z2308⟩,Z3579⟩,⟨⟨Z599,Z4964,Z599,Z599⟩,⟨Z1560,(R (R Z5580 u93 93) u127 127),Z1560,Z1560⟩,⟨(R u52 Z2620 52),Z7334,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3835⟩,⟨⟨(R u79 Z794 79),Z5216,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1787,(R Z5701 u127 127),Z1787,Z1787⟩,⟨(R u121 Z2956 121),(R Z7647 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4291⟩⟩,⟨⟨⟨Z141,Z4748,Z141,Z141⟩,⟨(R (R Z1102 u30 30) u54 54),Z5391,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6802 u108 108),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3425⟩,⟨⟨(R u106 Z479 106),Z4871,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1358,Z5497,Z1358,Z1358⟩,⟨Z2413,Z7035,Z2413,Z2413⟩,Z3619⟩,⟨⟨Z663,Z4986,Z663,Z663⟩,⟨Z1643,Z5622,Z1643,Z1643⟩,⟨(R u52 Z2667 52),(R Z7407 u108 108),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3883⟩,⟨⟨(R u65 Z853 65),Z5250,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1823,Z5804,Z1823,Z1823⟩,⟨(R u57 Z3034 57),(R Z7736 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4375 u93 93)⟩⟩,⟨⟨⟨Z268,Z4787,Z268,Z268⟩,⟨(R u7 Z1145 7),(R Z5411 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,(R Z6859 u108 108),Z2194,Z2194⟩,Z3472⟩,⟨⟨Z523,Z4892,Z523,Z523⟩,⟨(R u84 Z1425 84),(R (R Z5520 u93 93) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u46 Z2467 46),(R Z7192 u28 28),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3691⟩,⟨⟨(R Z702 u110 110),Z5026,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1694 65),Z5641,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7458,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z4055⟩,⟨⟨(R u84 Z903 84),(R Z5291 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1840,Z5826,Z1840,Z1840⟩,⟨(R u126 Z3203 126),(R (R Z7765 u28 28) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4477,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,Z5300,Z909,Z909⟩,⟨(R (R Z1865 u108 108) u116 116),Z5835,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7781,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u102 Z292 102),Z4794,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1184,(R Z5423 u93 93),Z1184,Z1184⟩,⟨Z2210,Z6875,Z2210,Z2210⟩,Z3501⟩,⟨⟨(R u79 Z538 79),Z4901,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1430,(R Z5527 u93 93),Z1430,Z1430⟩,⟨Z2500,(R Z7211 u108 108),Z2500,Z2500⟩,Z3725⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5033,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u65 Z1704 65),Z5650,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2834,(R Z7491 u28 28),Z2834,Z2834⟩,Z4091⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4639,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1001 84),(R Z5333 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z5860,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨Z3327,Z7834,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z344 7),(R Z4817 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1245 57),Z5446,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2259,(R Z6949 u28 28),Z2259,Z2259⟩,Z3547⟩,⟨⟨Z573,Z4950,Z573,Z573⟩,⟨(R Z1473 u61 61),(R Z5566 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2560,(R Z7274 u108 108),Z2560,Z2560⟩,Z3776⟩,⟨⟨Z778,(R Z5055 u127 127),Z778,Z778⟩,⟨(R u106 Z1752 106),Z5687,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2926 u116 116) u118 118),(R (R Z7593 u28 28) u108 108),(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩,Z4243⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4707 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1049 u53 53),Z5360,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2053 u38 38),Z6753,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3384⟩,⟨⟨Z452,Z4840,Z452,Z452⟩,⟨Z1320,Z5483,Z1320,Z1320⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6996 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3595⟩,⟨⟨(R u79 Z626 79),(R Z4971 u93 93),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R Z1578 u15 15),Z5590,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2655,Z7350,Z2655,Z2655⟩,Z3859⟩,⟨⟨(R Z810 u72 72),(R Z5227 u93 93),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1805,Z5790,Z1805,Z1805⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7657,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4772,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1116,Z5397,Z1116,Z1116⟩,⟨(R u121 Z2123 121),(R Z6839 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3437⟩,⟨⟨(R u106 Z484 106),Z4877,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1366 u28 28),Z5506,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u79 Z2431 79),Z7073,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3637⟩,⟨⟨Z679,Z4994,Z679,Z679⟩,⟨Z1653,Z5627,Z1653,Z1653⟩,⟨(R u52 Z2674 52),(R Z7440 u108 108),(R u52 Z2674 52),(R u52 Z2674 52)⟩,(R Z3995 u93 93)⟩,⟨⟨Z873,Z5256,Z873,Z873⟩,⟨(R u52 Z1828 52),(R Z5810 u127 127),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z3059 121),(R Z7743 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4397 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4501,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z938 u20 20),Z5305,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5840,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u126 Z3303 126),(R Z7791 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4799 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1203 u20 20),(R Z5428 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2236 u108 108),Z6911,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3517⟩,⟨⟨Z548,Z4931,Z548,Z548⟩,⟨(R u84 Z1435 84),(R Z5552 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2504 u110 110),(R Z7244 u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3735⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5037,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5673,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u117 Z2852 117),(R Z7512 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z4113⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1010 84),(R (R Z5339 u93 93) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1984 7),(R Z5867 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3341⟩,⟨⟨(R u1 Z398 1),(R Z4821 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),Z5451,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2264 u42 42),Z6965,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3566⟩,⟨⟨Z586,Z4954,Z586,Z586⟩,⟨(R u126 Z1544 126),(R (R Z5571 u93 93) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7298,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3800⟩,⟨⟨(R Z782 u15 15),Z5201,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5692 u127 127),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u57 Z2939 57),Z7604,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4735,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,Z5383,Z1077,Z1077⟩,⟨(R u102 Z2070 102),Z6779,(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3390⟩,⟨⟨Z469,Z4844,Z469,Z469⟩,⟨Z1331,Z5488,Z1331,Z1331⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7005 u108 108),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3610⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z4976 u93 93),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1606,Z5595,Z1606,Z1606⟩,⟨Z2659,(R (R Z7358 u28 28) u108 108),Z2659,Z2659⟩,Z3864⟩,⟨⟨(R u1 Z823 1),(R Z5233 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5795 u127 127),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u57 Z3021 57),(R (R Z7693 u28 28) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4341⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4779,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1128 u118 118),(R Z5402 u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u106 Z2171 106),(R (R Z6844 u28 28) u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3446⟩,⟨⟨Z493,Z4883,Z493,Z493⟩,⟨Z1391,(R Z5512 u93 93),Z1391,Z1391⟩,⟨Z2454,(R Z7097 u28 28),Z2454,Z2454⟩,Z3645⟩,⟨⟨Z686,Z4999,Z686,Z686⟩,⟨Z1657,Z5632,Z1657,Z1657⟩,⟨(R u52 Z2683 52),(R Z7448 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z4019⟩,⟨⟨(R u84 Z891 84),Z5282,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u52 Z1832 52),Z5817,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7751 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4411 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4603,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z945 84),Z5315,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1902 102),Z5845,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z3315 u127 127),(R Z7808 u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4806,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1221 84),Z5435,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2240 u108 108),Z6923,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3524⟩,⟨⟨Z555,Z4939,Z555,Z555⟩,⟨Z1439,(R Z5557 u93 93),Z1439,Z1439⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7252 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3753⟩,⟨⟨(R u79 Z754 79),Z5042,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u106 Z1740 106),Z5678,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u52 Z2885 52),(R Z7526 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4195⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4667,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5346,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1992 7),Z6732,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3355⟩,⟨⟨(R u65 Z421 65),Z4826,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z5474,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2296 46),(R Z6978 u108 108),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3574⟩,⟨⟨(R Z596 u108 108),Z4960,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1553,(R (R Z5576 u93 93) u127 127),Z1553,Z1553⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7325,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3825⟩,⟨⟨(R u79 Z787 79),Z5210,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1767,(R Z5697 u127 127),Z1767,Z1767⟩,⟨(R u57 Z2947 57),(R Z7633 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4283⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4744,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5388,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),(R Z6789 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3420⟩,⟨⟨(R u106 Z476 106),Z4868,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1339 u122 122),(R Z5493 u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2403,Z7024,Z2403,Z2403⟩,Z3615⟩,⟨⟨(R u46 Z656 46),Z4983,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5618,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2663 u116 116),(R Z7388 u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3880⟩,⟨⟨(R u65 Z847 65),Z5245,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,Z5800,Z1820,Z1820⟩,⟨(R u57 Z3031 57),(R Z7729 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4359⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4784,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5407 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6852 u108 108),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3469⟩,⟨⟨(R Z518 u15 15),(R Z4888 u127 127),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u84 Z1422 84),(R Z5516 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2459,(R Z7154 u108 108),Z2459,Z2459⟩,Z3663⟩,⟨⟨Z695,Z5022,Z695,Z695⟩,⟨(R u1 Z1672 1),(R Z5637 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7455,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z4039⟩,⟨⟨Z897,Z5286,Z897,Z897⟩,⟨Z1836,(R Z5822 u127 127),Z1836,Z1836⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7760 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,Z4435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4621,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z969 u67 67) u87 87),Z5322,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u102 Z1954 102),(R Z5852 u127 127),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3321,Z7824,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z340 7),Z4811,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,Z5440,Z1235,Z1235⟩,⟨Z2249,Z6929,Z2249,Z2249⟩,Z3530⟩,⟨⟨Z564,Z4945,Z564,Z564⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5561 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z7258,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3759⟩,⟨⟨Z772,Z5048,Z772,Z772⟩,⟨(R u106 Z1746 106),Z5682,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2913,(R Z7589 u28 28),Z2913,Z2913⟩,Z4223⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4683,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z5355,Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R Z6744 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3375⟩,⟨⟨Z436,Z4833,Z436,Z436⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5479,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2310,(R Z6988 u108 108),Z2310,Z2310⟩,Z3589⟩,⟨⟨Z609,(R Z4965 u127 127),Z609,Z609⟩,⟨Z1562,(R Z5584 u93 93),Z1562,Z1562⟩,⟨(R u52 Z2623 52),Z7338,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3837⟩,⟨⟨Z796,Z5219,Z796,Z796⟩,⟨Z1788,Z5705,Z1788,Z1788⟩,⟨(R u121 Z2957 121),(R (R Z7648 u28 28) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4295⟩⟩,⟨⟨⟨Z156,Z4749,Z156,Z156⟩,⟨Z1103,Z5392,Z1103,Z1103⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6808 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3427⟩,⟨⟨Z480,Z4873,Z480,Z480⟩,⟨(R Z1362 u28 28),(R Z5498 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2415,Z7038,Z2415,Z2415⟩,Z3620⟩,⟨⟨(R u46 Z665 46),Z4988,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1646,Z5623,Z1646,Z1646⟩,⟨(R u52 Z2668 52),(R Z7413 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3885⟩,⟨⟨(R u65 Z854 65),Z5251,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1824 52),Z5805,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u121 Z3046 121),(R (R Z7737 u28 28) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4387 u93 93)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4790,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1146 7),Z5415,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,Z6864,Z2196,Z2196⟩,Z3475⟩,⟨⟨(R u79 Z525 79),(R Z4893 u127 127),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1426,(R Z5523 u93 93),Z1426,Z1426⟩,⟨Z2472,Z7197,Z2472,Z2472⟩,Z3696⟩,⟨⟨(R Z703 u110 110),Z5027,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1695 65),(R Z5642 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7469,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4059⟩,⟨⟨(R u84 Z904 84),Z5293,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1845,(R Z5827 u127 127),Z1845,Z1845⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R Z7767 u28 28),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩,Z4451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4479,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z915,Z5301,Z915,Z915⟩,⟨(R Z1866 u108 108),(R Z5836 u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7784,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u102 Z293 102),Z4796,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1191,(R Z5424 u93 93),Z1191,Z1191⟩,⟨Z2212,(R Z6878 u108 108),Z2212,Z2212⟩,Z3503⟩,⟨⟨(R Z543 u67 67),(R Z4902 u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u84 Z1431 84),(R Z5529 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2501 u108 108) u110 110),Z7212,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3727⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5034,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1706,(R Z5651 u127 127),Z1706,Z1706⟩,⟨Z2842,(R Z7502 u28 28),Z2842,Z2842⟩,Z4095⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4643,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z1002 84),(R Z5334 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5861 u127 127),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨Z3333,(R Z7843 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z387,(R Z4818 u93 93),Z387,Z387⟩,⟨(R u57 Z1248 57),Z5447,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2260,(R Z6955 u108 108),Z2260,Z2260⟩,Z3550⟩,⟨⟨Z574,(R Z4951 u127 127),Z574,Z574⟩,⟨(R u126 Z1539 126),(R Z5567 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u52 Z2564 52),Z7277,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3778⟩,⟨⟨(R Z779 u15 15),(R Z5056 u127 127),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R u106 Z1753 106),Z5688,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7594 u28 28),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4727 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1056 117),Z5361,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2056 u38 38),(R Z6754 u28 28),(R Z2056 u38 38),(R Z2056 u38 38)⟩,Z3385⟩,⟨⟨Z454,Z4841,Z454,Z454⟩,⟨Z1325,Z5485,Z1325,Z1325⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6997 u28 28) u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3596⟩,⟨⟨(R u79 Z629 79),(R Z4972 u93 93),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R Z1579 u15 15),Z5591,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2656,(R Z7353 u28 28),Z2656,Z2656⟩,Z3860⟩,⟨⟨Z811,(R Z5228 u93 93),Z811,Z811⟩,⟨(R (R Z1813 u67 67) u103 103),Z5791,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z3018,Z7672,Z3018,Z3018⟩,Z4319⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4775,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1124 u118 118),Z5398,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2125 121),(R Z6840 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3441⟩,⟨⟨(R u106 Z485 106),Z4880,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1388,(R Z5507 u127 127),Z1388,Z1388⟩,⟨(R u79 Z2434 79),Z7077,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3641⟩,⟨⟨Z680,Z4995,Z680,Z680⟩,⟨Z1654,Z5629,Z1654,Z1654⟩,⟨(R u52 Z2677 52),Z7443,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3999⟩,⟨⟨Z882,(R Z5257 u127 127),Z882,Z882⟩,⟨Z1829,Z5814,Z1829,Z1829⟩,⟨(R u121 Z3060 121),(R (R Z7744 u28 28) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4503,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z940 u20 20),Z5310,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5841,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u126 Z3304 126),(R Z7793 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4800,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1205 u20 20),(R Z5429 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2237 u108 108),Z6919,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3519⟩,⟨⟨Z550,Z4935,Z550,Z550⟩,⟨Z1436,(R Z5553 u93 93),Z1436,Z1436⟩,⟨(R (R Z2506 u108 108) u110 110),Z7245,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3737⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5039,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R Z1736 u42 42),Z5674,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z7515,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,Z4115⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4655,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1013 84),Z5340,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1986 7),(R Z5868 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3351⟩,⟨⟨(R u1 Z402 1),(R Z4823 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1270 121),Z5452,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2266 u42 42),(R Z6972 u28 28),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3568⟩,⟨⟨Z593,Z4957,Z593,Z593⟩,⟨(R u126 Z1545 126),(R Z5572 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7301,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3821⟩,⟨⟨(R Z783 u15 15),Z5202,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u102 Z1757 102),Z5693,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u57 Z2941 57),(R Z7614 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4263⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4739,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,Z5384,Z1079,Z1079⟩,⟨Z2073,(R Z6783 u28 28),Z2073,Z2073⟩,Z3413⟩,⟨⟨(R u106 Z470 106),Z4846,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1336 u122 122),Z5489,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7006,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3611⟩,⟨⟨Z652,(R Z4977 u93 93),Z652,Z652⟩,⟨Z1614,Z5596,Z1614,Z1614⟩,⟨(R Z2660 u116 116),Z7364,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3866⟩,⟨⟨(R u65 Z840 65),(R (R Z5234 u93 93) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5796,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u57 Z3022 57),Z7699,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4343⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4781,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u7 Z1132 7),Z5403,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z6847 u28 28),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3447⟩,⟨⟨Z503,Z4884,Z503,Z503⟩,⟨Z1392,(R Z5513 u93 93),Z1392,Z1392⟩,⟨(R u46 Z2455 46),(R Z7132 u28 28),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3647⟩,⟨⟨Z689,Z5000,Z689,Z689⟩,⟨Z1658,Z5633,Z1658,Z1658⟩,⟨(R u52 (R Z2689 u20 20) 52),(R (R Z7449 u28 28) u108 108),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z4023⟩,⟨⟨(R u84 Z892 84),Z5283,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1833,Z5818,Z1833,Z1833⟩,⟨Z3104,(R Z7753 u28 28),Z3104,Z3104⟩,(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4611,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z947 84),Z5319,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5846 u127 127),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z3318,Z7818,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z337 7),Z4807,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,Z5436,Z1223,Z1223⟩,⟨Z2241,Z6926,Z2241,Z2241⟩,Z3525⟩,⟨⟨Z557,Z4940,Z557,Z557⟩,⟨(R u84 Z1440 84),(R (R Z5558 u93 93) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2541 121),(R (R Z7253 u28 28) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3754⟩,⟨⟨Z758,Z5044,Z758,Z758⟩,⟨Z1741,(R Z5679 u127 127),Z1741,Z1741⟩,⟨Z2888,(R Z7568 u28 28),Z2888,Z2888⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4671 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5347,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1993 7),Z6733,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3359⟩,⟨⟨(R u65 Z422 65),Z4830,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u93 93),Z5475,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u46 Z2299 46),Z6979,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3575⟩,⟨⟨(R Z597 u108 108),Z4961,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1554,(R Z5578 u93 93),Z1554,Z1554⟩,⟨Z2613,(R Z7328 u108 108),Z2613,Z2613⟩,Z3830⟩,⟨⟨(R u79 Z788 79),Z5214,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1770,Z5699,Z1770,Z1770⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7639 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4285⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4745,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5389 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2097 57),Z6794,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3422⟩,⟨⟨Z477,Z4869,Z477,Z477⟩,⟨(R Z1340 u122 122),Z5494,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2404,Z7028,Z2404,Z2404⟩,Z3616⟩,⟨⟨Z657,Z4984,Z657,Z657⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5619,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2664 u116 116),Z7389,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3881⟩,⟨⟨(R u65 Z849 65),(R Z5246 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 Z1821 52),(R Z5801 u127 127),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u57 Z3032 57),(R Z7734 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4785 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z5409,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6856,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3470⟩,⟨⟨(R Z519 u15 15),Z4889,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1423,(R Z5518 u93 93),Z1423,Z1423⟩,⟨Z2461,(R Z7178 u28 28),Z2461,Z2461⟩,Z3689⟩,⟨⟨(R Z700 u110 110),Z5023,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1689 65),Z5638,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7456,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z4041⟩,⟨⟨(R u84 Z901 84),Z5289,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u52 Z1837 52),Z5823,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z7762 u28 28),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,Z4439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4623,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z997 84),Z5324,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1957 102),Z5854,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3322,(R Z7827 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z341 7),(R Z4812 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),Z5441,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2250,Z6931,Z2250,Z2250⟩,Z3531⟩,⟨⟨(R Z569 u28 28),Z4946,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5563 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R Z7261 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3762⟩,⟨⟨Z774,Z5049,Z774,Z774⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5684,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2914,(R Z7590 u28 28),Z2914,Z2914⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4687,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,Z5356,Z1025,Z1025⟩,⟨Z2030,Z6745,Z2030,Z2030⟩,Z3376⟩,⟨⟨Z440,Z4835,Z440,Z440⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5480 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2321 u61 61),Z6989,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3591⟩,⟨⟨(R Z620 u15 15),(R Z4966 u93 93),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1566,(R (R Z5585 u93 93) u127 127),Z1566,Z1566⟩,⟨Z2626,(R Z7339 u108 108),Z2626,Z2626⟩,Z3841⟩,⟨⟨Z797,(R Z5221 u127 127),Z797,Z797⟩,⟨Z1790,(R Z5706 u127 127),Z1790,Z1790⟩,⟨(R u121 Z2961 121),(R Z7649 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4303⟩⟩,⟨⟨⟨Z159,(R Z4750 u127 127),Z159,Z159⟩,⟨Z1108,Z5394,Z1108,Z1108⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6819 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3428⟩,⟨⟨(R u106 Z481 106),Z4874,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R Z1363 u28 28),Z5500,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2418,(R Z7049 u108 108),Z2418,Z2418⟩,Z3632⟩,⟨⟨(R u46 Z667 46),Z4989,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1650,(R Z5624 u127 127),Z1650,Z1650⟩,⟨(R u52 Z2669 52),Z7425,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3886⟩,⟨⟨(R u65 Z856 65),Z5252,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1825,(R Z5806 u127 127),Z1825,Z1825⟩,⟨(R u121 Z3047 121),(R Z7738 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4791,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1148 7),(R Z5416 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,(R Z6865 u108 108),Z2198,Z2198⟩,Z3491⟩,⟨⟨Z529,Z4895,Z529,Z529⟩,⟨Z1427,(R Z5524 u93 93),Z1427,Z1427⟩,⟨(R Z2479 u64 64),(R Z7198 u108 108),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3716⟩,⟨⟨(R Z704 u110 110),Z5029,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1698 65),Z5644,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2825,(R Z7479 u108 108),Z2825,Z2825⟩,(R Z4067 u93 93)⟩,⟨⟨(R u84 Z905 84),Z5296,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1848,Z5829,Z1848,Z1848⟩,⟨Z3231,Z7777,Z3231,Z3231⟩,Z4459⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4485,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R Z5302 u127 127),Z917,Z917⟩,⟨(R Z1867 u116 116),(R Z5837 u127 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u126 Z3301 126),(R Z7787 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4797,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1196,(R Z5425 u93 93),Z1196,Z1196⟩,⟨Z2213,Z6905,Z2213,Z2213⟩,Z3505⟩,⟨⟨Z546,(R Z4903 u127 127),Z546,Z546⟩,⟨Z1432,(R Z5530 u93 93),Z1432,Z1432⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7217 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3729⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5035 u127 127),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1712,(R Z5652 u127 127),Z1712,Z1712⟩,⟨Z2843,Z7505,Z2843,Z2843⟩,Z4103⟩⟩,⟨⟨⟨Z35,(R Z4647 u127 127),Z35,Z35⟩,⟨(R u84 Z1004 84),(R Z5335 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R Z5862 u127 127),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨Z3337,(R Z7845 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z389 1),(R Z4819 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1250 57),Z5448,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2261,(R Z6961 u28 28),Z2261,Z2261⟩,Z3563⟩,⟨⟨Z575,(R Z4952 u93 93),Z575,Z575⟩,⟨(R u126 Z1541 126),(R Z5569 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u52 Z2576 52),(R Z7283 u108 108),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3780⟩,⟨⟨(R Z780 u15 15),Z5196,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1754,Z5690,Z1754,Z1754⟩,⟨(R Z2928 u118 118),(R Z7596 u28 28),(R Z2928 u118 118),(R Z2928 u118 118)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4731 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5362 u127 127),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u102 Z2067 102),(R Z6760 u108 108),(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3386⟩,⟨⟨(R Z462 u42 42),Z4842,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1326,Z5486,Z1326,Z1326⟩,⟨(R (R Z2346 u110 110) u125 125),Z7003,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3606⟩,⟨⟨Z632,(R Z4973 u93 93),Z632,Z632⟩,⟨(R u79 Z1585 79),Z5592,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2657,(R Z7356 u28 28),Z2657,Z2657⟩,Z3861⟩,⟨⟨(R u1 Z814 1),(R Z5229 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5793,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u57 Z3019 57),(R Z7688 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4335⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4776,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1126 u118 118),Z5400,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2126 121),(R Z6841 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3443⟩,⟨⟨(R u106 Z486 106),Z4881,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1389,(R Z5508 u127 127),Z1389,Z1389⟩,⟨(R u79 Z2440 79),(R Z7078 u108 108),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3642⟩,⟨⟨Z683,Z4996,Z683,Z683⟩,⟨Z1655,Z5630,Z1655,Z1655⟩,⟨(R u52 Z2678 52),(R Z7444 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z4001⟩,⟨⟨Z884,Z5277,Z884,Z884⟩,⟨(R u52 Z1830 52),(R Z5815 u127 127),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z3071,(R Z7749 u28 28),Z3071,Z3071⟩,(R Z4401 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4591,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z941 u20 20),(R Z5311 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1893 u38 38),(R Z5842 u127 127),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 Z3305 126),Z7798,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4801,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1207 u20 20),Z5431,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2238 u108 108),Z6920,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3521⟩,⟨⟨Z551,Z4937,Z551,Z551⟩,⟨(R u84 Z1437 84),(R Z5554 u93 93),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u57 Z2509 57),(R Z7248 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3739⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5040,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R (R Z1738 u38 38) u42 42),Z5675,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2878,(R Z7518 u108 108),Z2878,Z2878⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4663,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1017 84),Z5344,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1987 7),(R Z5872 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3352⟩,⟨⟨(R u65 Z415 65),(R Z4824 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R Z5453 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2268 u42 42),Z6973,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3570⟩,⟨⟨(R Z594 u108 108),Z4958,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u126 Z1546 126),(R Z5574 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7302,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3823⟩,⟨⟨Z784,(R Z5208 u93 93),Z784,Z784⟩,⟨(R u106 Z1758 106),Z5695,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u57 Z2945 57),Z7615,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4267⟩⟩,⟨⟨⟨Z87,Z4742,Z87,Z87⟩,⟨Z1082,Z5385,Z1082,Z1082⟩,⟨(R (R Z2081 u72 72) u103 103),Z6786,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z3415⟩,⟨⟨Z472,Z4847,Z472,Z472⟩,⟨(R Z1337 u122 122),Z5491,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2401,Z7016,Z2401,Z2401⟩,Z3613⟩,⟨⟨Z653,(R (R Z4978 u93 93) u127 127),Z653,Z653⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5597 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2661 u116 116),(R Z7379 u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3868⟩,⟨⟨(R u65 Z843 65),Z5235,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5797,Z1818,Z1818⟩,⟨(R u57 Z3029 57),(R Z7723 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4782,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),Z5405,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6849,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3452⟩,⟨⟨(R Z514 u15 15),Z4886,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1393,(R Z5514 u93 93),Z1393,Z1393⟩,⟨(R u46 Z2456 46),Z7138,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3651⟩,⟨⟨Z690,(R Z5001 u127 127),Z690,Z690⟩,⟨(R u1 Z1663 1),Z5635,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2761 117),(R Z7450 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4027⟩,⟨⟨(R u84 Z894 84),(R Z5284 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u52 Z1834 52),Z5820,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z7755 u28 28) u108 108),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩,(R (R Z4419 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4615,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z952 84),Z5320,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5850,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z3319,Z7820,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z338 7),Z4808,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1226 84),Z5437,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2247,Z6927,Z2247,Z2247⟩,Z3527⟩,⟨⟨Z559,Z4943,Z559,Z559⟩,⟨Z1443,(R Z5559 u93 93),Z1443,Z1443⟩,⟨(R u121 Z2542 121),(R Z7254 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3756⟩,⟨⟨Z770,Z5045,Z770,Z770⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5680,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u52 Z2897 52),(R Z7578 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4675,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5349,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1995 7),Z6741,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3372⟩,⟨⟨(R u65 Z427 65),Z4831,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,Z5476,Z1288,Z1288⟩,⟨(R u46 Z2304 46),(R Z6982 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3577⟩,⟨⟨(R Z598 u108 108),Z4963,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1557,(R Z5579 u93 93),Z1557,Z1557⟩,⟨(R u52 Z2619 52),(R Z7333 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3833⟩,⟨⟨(R u79 Z791 79),Z5215,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1773,Z5700,Z1773,Z1773⟩,⟨(R u121 Z2955 121),(R Z7646 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4287⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4746,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5390,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2099 57),Z6795,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3424⟩,⟨⟨Z478,Z4870,Z478,Z478⟩,⟨Z1341,Z5496,Z1341,Z1341⟩,⟨Z2407,(R Z7033 u108 108),Z2407,Z2407⟩,Z3617⟩,⟨⟨(R u46 Z659 46),Z4985,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1640,Z5620,Z1640,Z1640⟩,⟨Z2665,Z7396,Z2665,Z2665⟩,Z3882⟩,⟨⟨(R u65 Z851 65),Z5249,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,Z5802,Z1822,Z1822⟩,⟨(R u57 Z3033 57),(R Z7735 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨Z247,Z4786,Z247,Z247⟩,⟨(R u7 Z1143 7),Z5410,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,Z6858,Z2189,Z2189⟩,Z3471⟩,⟨⟨Z522,Z4891,Z522,Z522⟩,⟨Z1424,(R Z5519 u93 93),Z1424,Z1424⟩,⟨Z2463,Z7188,Z2463,Z2463⟩,Z3690⟩,⟨⟨(R Z701 u110 110),Z5024,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1692 65),Z5640,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7457 u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,(R Z4047 u127 127)⟩,⟨⟨(R u84 Z902 84),Z5290,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u52 Z1838 52),Z5825,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R Z7763 u28 28) u108 108),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4627,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z998 84),(R Z5328 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1963 102),Z5855,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z3323,(R Z7829 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z342 7),(R Z4813 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),(R Z5442 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2251,(R Z6942 u108 108),Z2251,Z2251⟩,Z3545⟩,⟨⟨(R Z571 u28 28),Z4947,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5564 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7262,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3763⟩,⟨⟨Z775,(R Z5050 u127 127),Z775,Z775⟩,⟨(R u102 Z1750 102),Z5685,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2924,(R Z7591 u28 28),Z2924,Z2924⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4691 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,Z5357,Z1044,Z1044⟩,⟨Z2047,Z6749,Z2047,Z2047⟩,Z3378⟩,⟨⟨Z443,Z4836,Z443,Z443⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5481,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2339,(R Z6992 u28 28),Z2339,Z2339⟩,Z3593⟩,⟨⟨(R Z621 u15 15),(R Z4967 u93 93),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1571,(R (R Z5586 u93 93) u127 127),Z1571,Z1571⟩,⟨Z2651,Z7340,Z2651,Z2651⟩,Z3854⟩,⟨⟨Z800,(R Z5222 u93 93),Z800,Z800⟩,⟨Z1794,(R Z5707 u127 127),Z1794,Z1794⟩,⟨(R u121 Z2962 121),Z7655,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4307⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4769,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1110,Z5395,Z1110,Z1110⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6834,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3430⟩,⟨⟨(R u106 Z482 106),(R Z4875 u127 127),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1364 u28 28),Z5501,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2423 u15 15),Z7061,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3633⟩,⟨⟨(R u46 Z670 46),(R Z4990 u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1651,Z5625,Z1651,Z1651⟩,⟨(R u52 Z2671 52),Z7431,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3983⟩,⟨⟨Z859,Z5253,Z859,Z859⟩,⟨(R u52 Z1826 52),Z5808,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u121 Z3048 121),(R Z7740 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4393 u93 93)⟩⟩,⟨⟨⟨Z290,Z4792,Z290,Z290⟩,⟨(R u7 Z1149 7),(R Z5419 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2202,Z6866,Z2202,Z2202⟩,Z3498⟩,⟨⟨(R u79 Z532 79),Z4896,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u84 Z1428 84),(R Z5525 u93 93),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2488,Z7199,Z2488,Z2488⟩,Z3719⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5030,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u65 Z1700 65),Z5645,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2830,Z7482,Z2830,Z2830⟩,Z4071⟩,⟨⟨(R u84 Z906 84),(R Z5297 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1851,Z5830,Z1851,Z1851⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7778 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4463⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29188 ok29188)
