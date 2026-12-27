import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s31401 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441003) (lf 90117) (lf 90117)) (node (lf 10773132750418740527108) (lf 1026938369496236056) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490495683) (lf 5682227753418909384712) (lf 13490495683) (lf 13490495683)) (node (lf 13282196226605860028488) (lf 7305676356389798494246) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 13490069641) (lf 981879286095626284) (lf 13490069641) (lf 13490069641)) (node (lf 26941055131661) (lf 1026915279752134700) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 828755799051681800) (lf 14698504387) (lf 14698504387)) (lf 141303419363537)) (node (node (lf 11879456905) (lf 963875879145439243) (lf 11879456905) (lf 11879456905)) (node (lf 12550840499) (lf 864793389479493690) (lf 12550840499) (lf 12550840499)) (node (lf 14698602707) (lf 6272613637970259607564) (lf 14698602707) (lf 14698602707)) (lf 3260681)) (node (node (lf 12684845197) (lf 1053967664244621323) (lf 12684845197) (lf 12684845197)) (node (lf 1548475) (lf 8486484168583169130568) (lf 1548475) (lf 1548475)) (node (lf 1004422578034032798) (lf 7231871356900223533078) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3359035))) (node (node (node (lf 1138823) (lf 3424627) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 1035953265466703896) (lf 1368103) (lf 1368103)) (node (lf 56630687883331) (lf 7674512142180183867400) (lf 56630687883331) (lf 56630687883331)) (node (lf 1071986469458690218) (lf 792726999885283370) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187981) (lf 864790093830291508) (lf 1187981) (lf 1187981)) (node (lf 8707655931444491223180) (lf 837768493180338228) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129755929673868) (lf 909828288926007304) (lf 129755929673868) (lf 129755929673868)) (lf 1859795)) (node (node (lf 12013756563) (lf 963880280480464968) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 8855419042361449857082) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672326) (lf 8781442889593360089100) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3227925)) (node (node (lf 4228112411) (lf 1117024658043895920) (lf 4228112411) (lf 4228112411)) (node (lf 12953575583) (lf 8855491107652069310536) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 7674737329858134196246) (lf 15504007331) (lf 15504007331)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 102263641554955) (lf 2483134469) (lf 2483134469)) (node (lf 11879637129) (lf 9150395803058917769260) (lf 11879637129) (lf 11879637129)) (node (lf 8486466157489704943750) (lf 6125012661583527231496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856929871) (lf 891809490222497840) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 81605370723245044590002182) (lf 1035926877187244043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 8412616116499787612212) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 8781541966586139164680) (lf 16040730831) (lf 16040730831)) (lf 1941693)) (node (node (lf 84023517438318590189256710) (lf 1035945571099918422) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101167016493206) (lf 8412616123096857378880) (lf 101167016493206) (lf 101167016493206)) (node (lf 6376087579) (lf 7453178241490100633620) (lf 6376087579) (lf 6376087579)) (lf 3178785)) (node (node (lf 35736342700049) (lf 864790088797028376) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197744825) (lf 1035947767908532314) (lf 141300197744825) (lf 141300197744825)) (node (lf 129757741613220) (lf 7453277323980437848090) (lf 129757741613220) (lf 129757741613220)) (lf 3195211))) (node (node (node (lf 1105927) (lf 9060483096) (lf 1105927) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 9150449846254446313516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027399367) (lf 6272631650169745866760) (lf 14027399367) (lf 14027399367)) (node (lf 16175194287) (lf 891820485338775620) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 963872583899070522) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 1026919677798645812) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 7231790286609372577804) (lf 14027448521) (lf 14027448521)) (lf 3162371)) (node (node (lf 10404368998033136959498) (lf 1117012563684425818) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1414164371814563866) (lf 8634103152771341254720) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 23354671194) (lf 909808495569223700) (lf 23354671194) (lf 23354671194)) (lf 3391789)) (node (node (lf 11208532131) (lf 1053944574500093976) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 1117018059967332448) (lf 5033746499) (lf 5033746499)) (node (lf 130857387704486) (lf 7674728328156437577760) (lf 130857387704486) (lf 130857387704486)) (lf 3408225)))) (node (node (node (node (lf 155659) (lf 3260783) (lf 155659) (lf 155659)) (node (lf 15369281699) (lf 1117010363385823256) (lf 15369281699) (lf 15369281699)) (node (lf 1646789) (lf 828739306377019400) (lf 1646789) (lf 1646789)) (node (lf 1630363545429098570) (lf 101166210678822) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 221195) (lf 1026915279751708683) (lf 221195) (lf 221195)) (node (lf 1351106279510458380) (lf 1116987273641721900) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8634058124478159274122) (lf 8191120055436793167880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1153054011731837136)) (node (node (lf 14027202705) (lf 105559559241739) (lf 14027202705) (lf 14027202705)) (node (lf 1466531) (lf 7896107285733515526202) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 7453223273088327909388) (lf 14698569875) (lf 14698569875)) (lf 3195149)) (node (node (lf 12684796045) (lf 1117018059967332363) (lf 12684796045) (lf 12684796045)) (node (lf 12685058221) (lf 1026930672914923592) (lf 12685058221) (lf 12685058221)) (node (lf 6510223393) (lf 747680008495218710) (lf 6510223393) (lf 6510223393)) (lf 3522875))) (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (node (lf 1324114368627269638) (lf 1080990361923141656) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 98531217821735768226848774) (lf 5903633718300100444168) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175177963) (lf 8781532978078582079530) (lf 16175177963) (lf 16175177963))) (node (node (lf 11610988677) (lf 963869285364187188) (lf 11610988677) (lf 11610988677)) (node (lf 1433647) (lf 9150422829054728552500) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 1071957875511640072) (lf 5436465223) (lf 5436465223)) (lf 8121147495)) (node (node (lf 29138736029715) (lf 109960223260744) (lf 29138736029715) (lf 29138736029715)) (node (lf 846777897163456660) (lf 1080966172667281466) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14967038151) (lf 7305793435686459179020) (lf 14967038151) (lf 14967038151)) (lf 3227927)) (node (node (lf 6375858207) (lf 837764092583575576) (lf 6375858207) (lf 6375858207)) (node (lf 12819325103) (lf 8412697199984778100822) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 7305631313796454940698) (lf 1876069) (lf 1876069)) (lf 3342661))) (node (node (node (lf 4630814725) (lf 136348502523915) (lf 4630814725) (lf 4630814725)) (node (lf 12416491657) (lf 8412553061706957799468) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 7305604282303086018568) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503521126143666995246) (lf 891820490707484740) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1433745) (lf 1053941275965161483) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 9150485879449511854132) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 936823496263729160) (lf 14966972615) (lf 14966972615)) (lf 17248805055)) (node (node (lf 14429708439) (lf 1117010364392734806) (lf 14429708439) (lf 14429708439)) (node (lf 1515701) (lf 8412679173491640680512) (lf 1515701) (lf 1515701)) (node (lf 52232909840411) (lf 720657311219318804) (lf 52232909840411) (lf 52232909840411)) (lf 3195173)) (node (node (lf 10625612834976808763408) (lf 98962489376792) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115557105825) (lf 8486529214475047567450) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029942616103) (lf 7453376403172240179226) (lf 61029942616103) (lf 61029942616103)) (lf 3342667))) (node (node (node (lf 581639) (lf 126452897726488) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 8412616112101741101100) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912455598217) (lf 8191093033839028895752) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911055) (lf 1071964470836527172) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957261) (lf 102263910301754) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 1116991671688233012) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 8191020978444014092300) (lf 14027399313) (lf 14027399313)) (lf 3252619)) (node (node (lf 14698143899) (lf 126452897726560) (lf 14698143899) (lf 14698143899)) (node (lf 105015911276715) (lf 9150620994035402981440) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690001951) (lf 6051252714582900473878) (lf 53332690001951) (lf 53332690001951)) (lf 3178801)) (node (node (lf 11476983971) (lf 1026926274868150296) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 1117021358502264928) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243941) (lf 8191246169420499304480) (lf 62129454243941) (lf 62129454243941)) (lf 3539297)))) (node (node (node (node (lf 548883) (lf 3375473) (lf 548883) (lf 548883)) (node (lf 11611185285) (lf 1053962166686400536) (lf 11611185285) (lf 11611185285)) (node (lf 13490495621) (lf 630578721601978376) (lf 13490495621) (lf 13490495621)) (node (lf 13355938164155175485482) (lf 7453376409769309945894) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1269899) (lf 1053936880133685292) (lf 1269899) (lf 1269899)) (node (lf 103915460059301) (lf 9150611975841031946284) (lf 103915460059301) (lf 103915460059301)) (node (lf 13624713357) (lf 7231916385199915925512) (lf 13624713357) (lf 13624713357)) (lf 1153054011731607728)) (node (node (lf 1812111379) (lf 1035933474257109003) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 8486403096093294919738) (lf 1482805) (lf 1482805)) (node (lf 14094467220) (lf 6494019602851450667020) (lf 14094467220) (lf 14094467220)) (lf 3162383)) (node (node (lf 103364428988556) (lf 1080990361923141643) (lf 103364428988556) (lf 103364428988556)) (node (lf 35738356244527) (lf 1117002666804510792) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181475939) (lf 891813891356016662) (lf 7181475939) (lf 7181475939)) (lf 3326271))) (node (node (node (lf 1597603) (lf 3506553) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 6862999537914772619308) (lf 15503581351) (lf 15503581351)) (node (lf 127008023060679) (lf 7231799291609604079624) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177957) (lf 7674755355251759988778) (lf 16175177957) (lf 16175177957))) (node (node (lf 385041) (lf 981883684142137396) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 8412580087702768582708) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 7305793433487435923464) (lf 6375989323) (lf 6375989323)) (lf 206716307161192)) (node (node (lf 12147925139) (lf 1026930675532202056) (lf 12147925139) (lf 12147925139)) (node (lf 12819308711) (lf 8855464078357723643962) (lf 12819308711) (lf 12819308711)) (node (lf 122609976533143) (lf 891789699013197836) (lf 122609976533143) (lf 122609976533143)) (lf 3424537)) (node (node (lf 14966595743) (lf 981879282806915096) (lf 14966595743) (lf 14966595743)) (node (lf 1581121) (lf 1080981565830070358) (lf 1581121) (lf 1581121)) (node (lf 13134550210374361710628) (lf 6272640667264605274138) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3260743))) (node (node (node (lf 13221568645) (lf 98965375057944) (lf 13221568645) (lf 13221568645)) (node (lf 101166211170440) (lf 9150422824656682041388) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729796874309) (lf 6272613635771236352008) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503516619794991923246) (lf 111063023288394) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695883) (lf 1080962874132037643) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 8634040095779488186420) (lf 16040583343) (lf 16040583343)) (node (lf 53331750412361) (lf 5682263784414951669772) (lf 53331750412361) (lf 53331750412361)) (lf 17181687998)) (node (node (lf 18143619768329) (lf 1026940570868416602) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526453) (lf 8412697187890150195264) (lf 12953526453) (lf 12953526453)) (node (lf 122610245066907) (lf 792714905257377812) (lf 122610245066907) (lf 122610245066907)) (lf 3227943)) (node (node (lf 105563922088080) (lf 1080962874132037656) (lf 105563922088080) (lf 105563922088080)) (node (lf 7121298999747529801888) (lf 8855473103149164445786) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029808136231) (lf 8191102054232423186464) (lf 61029808136231) (lf 61029808136231)) (lf 3342673))) (node (node (node (lf 1630343) (lf 131950724382744) (lf 1630343) (lf 1630343)) (node (lf 129205167022243) (lf 8412679162496524402732) (lf 129205167022243) (lf 129205167022243)) (node (lf 1663051) (lf 828753600028393480) (lf 1663051) (lf 1663051)) (node (lf 62129856913489) (lf 1071965570348154950) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288604689) (lf 1053944574500093963) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 9150611980239078457396) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 6272568601973985820684) (lf 1728595) (lf 1728595)) (lf 3350935)) (node (node (lf 120409073901723) (lf 131950455947360) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844221098) (lf 963880277863219272) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12913148743045081579550) (lf 7305631311597431685142) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3309873)) (node (node (lf 15235113123) (lf 1116998268757737496) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 8855491123045232099428) (lf 15235342531) (lf 15235342531)) (node (lf 62129454243913) (lf 828755800930730020) (lf 62129454243913) (lf 62129454243913)) (lf 3457381)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 15369281669) (lf 126450683084824) (lf 15369281669) (lf 15369281669)) (node (lf 15369543813) (lf 6124985639985762959368) (lf 15369543813) (lf 15369543813)) (node (lf 131407411962027) (lf 936839988938145830) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 9887652990688889487364) (lf 837768495797583924) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915728511117) (lf 9150666019036560490540) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906414733) (lf 8781442887394336833544) (lf 15906414733) (lf 15906414733)) (lf 811091)) (node (node (lf 10403094675) (lf 1080969471201902603) (lf 10403094675) (lf 10403094675)) (node (lf 1387137825643986964) (lf 8412679170193105797178) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 65427317907527) (lf 765688909446594572) (lf 65427317907527) (lf 65427317907527)) (lf 3293455)) (node (node (lf 2214846487) (lf 1080992562489983082) (lf 2214846487) (lf 2214846487)) (node (lf 12953575611) (lf 9150611991234194735176) (lf 12953575611) (lf 12953575611)) (node (lf 15369789635) (lf 1071957876451164182) (lf 15369789635) (lf 15369789635)) (lf 3440961))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 11879637157) (lf 8412526040109193527340) (lf 11879637157) (lf 11879637157)) (node (lf 7896134315035445444742) (lf 8191029983444245594120) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906676909) (lf 855780693203468336) (lf 15906676909) (lf 15906676909))) (node (node (lf 385031) (lf 98965375418420) (lf 385031) (lf 385031)) (node (lf 4228243495) (lf 9150449850652492824628) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 7453376393276635529224) (lf 7449862223) (lf 7449862223)) (lf 17249018041)) (node (node (lf 1237015) (lf 1117002667811340360) (lf 1237015) (lf 1237015)) (node (lf 12013854871) (lf 9150639005135377612858) (lf 12013854871) (lf 12013854871)) (node (lf 16711868617) (lf 7305586274501646270484) (lf 16711868617) (lf 16711868617)) (lf 3244315)) (node (node (lf 12819095703) (lf 1053936877918584856) (lf 12819095703) (lf 12819095703)) (node (lf 1441187619047604256) (lf 8855464093750886432854) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 129757741859012) (lf 7010528444612839030810) (lf 129757741859012) (lf 129757741859012)) (lf 3424585))) (node (node (node (lf 11074183301) (lf 109960223064088) (lf 11074183301) (lf 11074183301)) (node (lf 58827026571307) (lf 8412580083304722071596) (lf 58827026571307) (lf 58827026571307)) (node (lf 12101532530700077023300) (lf 7305631303900850290696) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 132507192090799) (lf 7674737351848366751806) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433759) (lf 1116991672963498036) (lf 1433759) (lf 1433759)) (node (lf 62126769446929) (lf 8486484157588052852788) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843385361) (lf 6272559594774731063308) (lf 62127843385361) (lf 62127843385361)) (lf 2105537)) (node (node (lf 1261025489527668744) (lf 1053962166686400523) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 34638576115739) (lf 9150566950839874437184) (lf 34638576115739) (lf 34638576115739)) (node (lf 122060489244826) (lf 882786897804951572) (lf 122060489244826) (lf 122060489244826)) (lf 3162411)) (node (node (lf 3422855203) (lf 981886979388424216) (lf 3422855203) (lf 3422855203)) (node (lf 9445602264933327044768) (lf 9150666044325327929434) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143526599) (lf 7305703374689027883040) (lf 131407143526599) (lf 131407143526599)) (lf 3342685))) (node (node (node (lf 9740205138888510980100) (lf 837764092583575563) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633913990596238000266) (lf 8486484153190006341676) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291233317385788735498) (lf 7674593206973476683784) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1657386792662138960)) (node (node (lf 10805715085) (lf 1116994970222805003) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 8855491096656953032756) (lf 1466419) (lf 1466419)) (node (lf 1761491) (lf 6125012663782550487052) (lf 1761491) (lf 1761491)) (lf 3383707)) (node (node (lf 10805797005) (lf 136347495694347) (lf 10805797005) (lf 10805797005)) (node (lf 855786745484361882) (lf 8855401035659521736776) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967070927) (lf 738672809240461334) (lf 14967070927) (lf 14967070927)) (lf 3424565)) (node (node (lf 55528894275619) (lf 1053952271081603096) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 9150666050922397696102) (lf 1613893) (lf 1613893)) (node (lf 66527500738633) (lf 792723701350400036) (lf 66527500738633) (lf 66527500738633)) (lf 3309929))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 1035945568885194776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907571876035) (lf 6051162634893771505672) (lf 125907571876035) (lf 125907571876035)) (node (lf 1925227) (lf 8781415882289246978086) (lf 1925227) (lf 1925227))) (node (node (lf 900799099506311300) (lf 94567060471852) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 1035922479141093420) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772246211) (lf 7010528434717234380808) (lf 15772246211) (lf 15772246211)) (lf 132507191877809)) (node (node (lf 14026940553) (lf 981890280943468608) (lf 14026940553) (lf 14026940553)) (node (lf 12148170915) (lf 8412580091001303466042) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 7305631306099873546252) (lf 14430134467) (lf 14430134467)) (lf 3293449)) (node (node (lf 10805747853) (lf 1080989263955099748) (lf 10805747853) (lf 10805747853)) (node (lf 12953559221) (lf 8634058121173113978952) (lf 12953559221) (lf 12953559221)) (node (lf 6510338129) (lf 7305658333195195957270) (lf 6510338129) (lf 6510338129)) (lf 3391803))) (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (node (lf 1324083581831888902) (lf 1053967664244621336) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 98530627489893313900199942) (lf 8191020976244990836744) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071986469458493610) (lf 8781442906086034505770) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11611021453) (lf 900818890580885556) (lf 11611021453) (lf 11611021453)) (node (lf 8707709976289488486540) (lf 8412553066105004310580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129756332327052) (lf 936849886690279432) (lf 129756332327052) (lf 129756332327052)) (lf 1859763)) (node (node (lf 14161240211) (lf 963880280748900424) (lf 14161240211) (lf 14161240211)) (node (lf 846777897163571364) (lf 9150566947541339553850) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12618104422856248672278) (lf 891813890684928012) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3277077)) (node (node (lf 6375596059) (lf 1117024657037197323) (lf 6375596059) (lf 6375596059)) (node (lf 12819325103) (lf 9150639012831959007304) (lf 12819325103) (lf 12819325103)) (node (lf 15772442819) (lf 891795196571336726) (lf 15772442819) (lf 15772442819)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 105562176487435) (lf 4630618117) (lf 4630618117)) (node (lf 12416508041) (lf 7379535393577343860780) (lf 12416508041) (lf 12416508041)) (node (lf 1646665) (lf 6272586614173472079880) (lf 1646665) (lf 1646665)) (node (lf 62129856929839) (lf 8781541988576371720240) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1187979) (lf 1035926879670681652) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 8486403092794760036404) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 7674755336560062316552) (lf 13893198023) (lf 13893198023)) (lf 17181802684)) (node (node (lf 10256777031044749778950) (lf 1035945568885194763) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 104465954029718) (lf 8855337980866691924032) (lf 104465954029718) (lf 104465954029718)) (node (lf 6107586635) (lf 828750302298767380) (lf 6107586635) (lf 6107586635)) (lf 3244321)) (node (node (lf 53328528744465) (lf 900818886352863256) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115691323553) (lf 1053962166686449754) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 792718203792261146) (lf 1892455) (lf 1892455)) (lf 3244363))) (node (node (node (lf 73735) (lf 9328918552) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 7896107278036934131756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614601) (lf 6493992579054663139336) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943847) (lf 8781541999571487998020) (lf 16040943847) (lf 16040943847))) (node (node (lf 1140957193) (lf 963872580610506763) (lf 1140957193) (lf 1140957193)) (node (lf 132503030849709) (lf 1035926877187604532) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948559) (lf 7305577262904345001996) (lf 16174948559) (lf 16174948559)) (lf 3187075)) (node (node (lf 85232590957989897410068490) (lf 125351037239303) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 8855464081656258527296) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 936830093333495828) (lf 1826911) (lf 1826911)) (lf 3440941)) (node (node (lf 11476967587) (lf 1080966172666970136) (lf 11476967587) (lf 11476967587)) (node (lf 6644359235) (lf 1080990361923141728) (lf 6644359235) (lf 6644359235)) (node (lf 127008761233574) (lf 8191237162221244547104) (lf 127008761233574) (lf 127008761233574)) (lf 3440993)))) (node (node (node (node (lf 286731) (lf 3285391) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 119853210615832) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369576645) (lf 7305541231908302716936) (lf 15369576645) (lf 15369576645)) (node (lf 1630363545429098538) (lf 7305793449980110340134) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 352267) (lf 1026915282369413164) (lf 352267) (lf 352267)) (node (lf 1351104630041640972) (lf 8486529189186280128556) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027415749) (lf 765686710423339016) (lf 14027415749) (lf 14027415749)) (lf 1153054011731837104)) (node (node (lf 7674638256168252833928) (lf 1026926277217255488) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1466515) (lf 8043681238323460374586) (lf 1466515) (lf 1466515)) (node (lf 1728709) (lf 738667311682322444) (lf 1728709) (lf 1728709)) (lf 3244301)) (node (node (lf 87971266199692) (lf 1117018061242564708) (lf 87971266199692) (lf 87971266199692)) (node (lf 1548469) (lf 1035937872303882312) (lf 1548469) (lf 1548469)) (node (lf 1585320401457250336) (lf 7453250300183650320406) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244351))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 1080992560946429976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768159698950) (lf 6124994647185017716744) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726117) (lf 7674737340853250474026) (lf 15906726117) (lf 15906726117))) (node (node (lf 1417357) (lf 963869282075574283) (lf 1417357) (lf 1417357)) (node (lf 3288719403) (lf 7379562419573154644020) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 7305766411889671651336) (lf 6376005711) (lf 6376005711)) (lf 8121147479)) (node (node (lf 29138736029701) (lf 109960491696200) (lf 29138736029701) (lf 29138736029701)) (node (lf 12819308723) (lf 1116994970223116346) (lf 12819308723) (lf 12819308723)) (node (lf 14967038103) (lf 7674728317161321299980) (lf 14967038103) (lf 14967038103)) (lf 3277079)) (node (node (lf 10805829787) (lf 864785690750451736) (lf 10805829787) (lf 10805829787)) (node (lf 12819325087) (lf 8855419057754612645974) (lf 12819325087) (lf 12819325087)) (node (lf 57731139018789) (lf 7453205266386399789082) (lf 57731139018789) (lf 57731139018789)) (lf 3162439))) (node (node (node (lf 9463472261) (lf 98959536357383) (lf 9463472261) (lf 9463472261)) (node (lf 12416589961) (lf 8486340038001930223660) (lf 12416589961) (lf 12416589961)) (node (lf 57729796874311) (lf 7453178234893030866952) (lf 57729796874311) (lf 57729796874311)) (node (lf 110620845065368920025317422) (lf 107764488405060) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695889) (lf 1053941278180196404) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 8043744285419708792884) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 999873891047030792) (lf 16040714439) (lf 16040714439)) (lf 16040845503)) (node (node (lf 963857191810515078) (lf 1117010364661170262) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1581241) (lf 8486466149786613104704) (lf 1581241) (lf 1581241)) (node (lf 50033349713947) (lf 747678908983590932) (lf 50033349713947) (lf 50033349713947)) (lf 3326245)) (node (node (lf 10625756950164884619280) (lf 1026919677798285336) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 106115288670369) (lf 8634103167064992415834) (lf 106115288670369) (lf 106115288670369)) (node (lf 65427989127239) (lf 909811794104107034) (lf 65427989127239) (lf 65427989127239)) (lf 3178833))) (node (node (node (lf 1122439) (lf 128651921014808) (lf 1122439) (lf 1122439)) (node (lf 129204227498147) (lf 9150485875051465343020) (lf 129204227498147) (lf 129204227498147)) (node (lf 13490495625) (lf 738665112659066888) (lf 13490495625) (lf 13490495625)) (node (lf 16040911023) (lf 909835983359918150) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731785) (lf 1026922978682372154) (lf 2214731785) (lf 2214731785)) (node (lf 16174686381) (lf 8486529193584326639668) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 666609717644263436) (lf 16174948497) (lf 16174948497)) (lf 3260675)) (node (node (lf 12550627475) (lf 126450683084811) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276699) (lf 8855491103254022799424) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909938767) (lf 6125039690877872898070) (lf 52232909938767) (lf 52232909938767)) (lf 3211569)) (node (node (lf 12013854883) (lf 1035933474257109016) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 1117024657037197408) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755045) (lf 891800694129475616) (lf 66527500755045) (lf 66527500755045)) (lf 3375461)))) (node (node (node (node (lf 548899) (lf 3408241) (lf 548899) (lf 548899)) (node (lf 15369347237) (lf 1080983764853276696) (lf 15369347237) (lf 15369347237)) (node (lf 125907571875973) (lf 8781280757807751200776) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407546245323) (lf 7674737338654227218470) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1400971) (lf 1080958476085461003) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 8634112148975479734316) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906463885) (lf 7305703361494888349704) (lf 15906463885) (lf 15906463885)) (lf 1153054011597390000)) (node (node (lf 5570207763) (lf 1053947874981527616) (lf 5570207763) (lf 5570207763)) (node (lf 29140480991253) (lf 8855337977568157040698) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 828755799320117260) (lf 1761367) (lf 1761367)) (lf 3211535)) (node (node (lf 103364831641740) (lf 1117019160485757030) (lf 103364831641740) (lf 103364831641740)) (node (lf 35738356244511) (lf 8486529204579442917448) (lf 35738356244511) (lf 35738356244511)) (node (lf 7181492323) (lf 936849887629803542) (lf 7181492323) (lf 7181492323)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1892519) (lf 7379508371979579588652) (lf 1892519) (lf 1892519)) (node (lf 127007486173379) (lf 7305586267904576503816) (lf 127007486173379) (lf 127007486173379)) (node (lf 1974509) (lf 909820590197129258) (lf 1974509) (lf 1974509))) (node (node (lf 647185) (lf 98962489376775) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 8486367063997741006900) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 7674728314962298044424) (lf 7449731147) (lf 7449731147)) (lf 206716307161192)) (node (node (lf 1220755) (lf 1035937874518523976) (lf 1220755) (lf 1220755)) (node (lf 12819308695) (lf 9150611983537613340730) (lf 12819308695) (lf 12819308695)) (node (lf 999917328870719638) (lf 8781541968785162420236) (lf 999917328870719638) (lf 999917328870719638)) (lf 3490073)) (node (node (lf 10671579287) (lf 94564442800152) (lf 10671579287) (lf 10671579287)) (node (lf 35738356162593) (lf 1117010363385905238) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603336999258325028) (lf 7453232287984164061210) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3293511))) (node (node (node (lf 10000375941) (lf 102263641554968) (lf 10000375941) (lf 10000375941)) (node (lf 101166882275464) (lf 7379562415175108132908) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535120437257) (lf 828750301493461000) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192090855) (lf 114361558171728) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1302663) (lf 1080962875944468532) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 8855401024664405458996) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 5903624713299868942348) (lf 62127843434569) (lf 62127843434569)) (lf 15973728446)) (node (node (lf 18143619751945) (lf 1026940568519524363) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622837) (lf 8486484164185122619456) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 891813891221798932) (lf 122610245001371) (lf 122610245001371)) (lf 3260711)) (node (node (lf 1335331) (lf 1116991671687872536) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595545776) (lf 9150621008329054142554) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 108203214782563847118798918) (lf 828755800662294560) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359063))) (node (node (node (lf 1122313) (lf 136348502523928) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 8486466138791496826924) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12175256455500754599946) (lf 7231871349203642138632) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856913457) (lf 1071971067906293840) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5436088337) (lf 1080966174210916410) (lf 5436088337) (lf 5436088337)) (node (lf 16174817457) (lf 8634112153373526245428) (lf 16174817457) (lf 16174817457)) (node (lf 6107619411) (lf 7305586270103599759372) (lf 6107619411) (lf 6107619411)) (lf 3449251)) (node (node (lf 120409073868947) (lf 131950724382816) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844221082) (lf 8412679177889687191624) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245099727) (lf 7674566193072293806102) (lf 122610245099727) (lf 122610245099727)) (lf 3326257)) (node (node (lf 8338730055520019054755) (lf 109957605818392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 9150639028225121796196) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755017) (lf 7453250307880231714852) (lf 66527500755017) (lf 66527500755017)) (lf 3539301)))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 128649974775832) (lf 125905692565637) (lf 125905692565637)) (node (lf 56629748359235) (lf 828743704423596040) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407411765419) (lf 828759099868315690) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1206973497100812292) (lf 837768490630152203) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 103915460010125) (lf 7084387492795500675124) (lf 103915460010125) (lf 103915460010125)) (node (lf 129756332376260) (lf 855785093397463048) (lf 129756332376260) (lf 129756332376260)) (lf 811059)) (node (node (lf 10403111059) (lf 1116998269764829248) (lf 10403111059) (lf 10403111059)) (node (lf 169328347742228) (lf 8486466146488078221370) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232641372183) (lf 8781415867995595816972) (lf 52232641372183) (lf 52232641372183)) (lf 3326223)) (node (node (lf 4228128799) (lf 1080992560946429963) (lf 4228128799) (lf 4228128799)) (node (lf 12953575611) (lf 8634112164368642523208) (lf 12953575611) (lf 12953575611)) (node (lf 15369789603) (lf 855766399552307222) (lf 15369789603) (lf 15369789603)) (lf 3473729))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 12416508069) (lf 8486313016404165951532) (lf 12416508069) (lf 12416508069)) (node (lf 8486430125394151096454) (lf 675614717875765256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941677) (lf 7674728336952530599984) (lf 1941677) (lf 1941677))) (node (node (lf 385055) (lf 1026919680147488820) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 7896107282434980642868) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 7674737322161552801800) (lf 14027448523) (lf 14027448523)) (lf 17181909176)) (node (node (lf 47830433718291) (lf 1117002668079775816) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819161239) (lf 9150666026733141884986) (lf 12819161239) (lf 12819161239)) (node (lf 2040009) (lf 8191029990041315360788) (lf 2040009) (lf 2040009)) (lf 3277083)) (node (node (lf 14966579351) (lf 1080958476085461016) (lf 14966579351) (lf 14966579351)) (node (lf 175926222913568) (lf 8634112172065223917654) (lf 175926222913568) (lf 175926222913568)) (node (lf 129757741858980) (lf 7453250302382673575962) (lf 129757741858980) (lf 129757741858980)) (lf 3457353))) (node (node (node (lf 13221666949) (lf 109960491499544) (lf 13221666949) (lf 13221666949)) (node (lf 58826892337187) (lf 8486367059599694495788) (lf 58826892337187) (lf 58826892337187)) (node (lf 12101532530700077006856) (lf 7674566185375712411656) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16175194343) (lf 891817186803892286) (lf 16175194343) (lf 16175194343))) (node (node (lf 1695903) (lf 864793392096739386) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681342992) (lf 8634058110177997701172) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644407632502259728) (lf 6493920523659648335884) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17249018097)) (node (node (lf 1269787) (lf 1080983766665396314) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 1026926274868412480) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489179290) (lf 7453376399873705295892) (lf 122060489179290) (lf 122060489179290)) (lf 3195179)) (node (node (lf 2886000675) (lf 102261024309272) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 1035953265466703968) (lf 1597507) (lf 1597507)) (node (lf 127008828350631) (lf 792721502327144480) (lf 127008828350631) (lf 127008828350631)) (lf 3277151))) (node (node (node (lf 9740205143286557491204) (lf 864785690750451723) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8633913991695749628042) (lf 8634058105779951190060) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893198019) (lf 8191102041038283653128) (lf 13893198019) (lf 13893198019)) (lf 1657386792662138928)) (node (node (lf 11879456909) (lf 1116994971498381370) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 9150639001836842729524) (lf 3959857203) (lf 3959857203)) (node (lf 1794259) (lf 6272586616372495335436) (lf 1794259) (lf 1794259)) (lf 3178761)) (node (node (lf 12684894363) (lf 136348770959456) (lf 12684894363) (lf 12684894363)) (node (lf 12953559227) (lf 9150548940839411433544) (lf 12953559227) (lf 12953559227)) (node (lf 14967070879) (lf 6494001593950499291158) (lf 14967070879) (lf 14967070879)) (lf 3473717)) (node (node (lf 29140078338053) (lf 1080973869248479256) (lf 29140078338053) (lf 29140078338053)) (node (lf 1459205866317692932) (lf 9150666053121420951658) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 66528037642313) (lf 7674728330355460833316) (lf 66528037642313) (lf 66528037642313)) (lf 3342697))))) (node (node (node (node (node (lf 286725) (lf 3539307) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 1053959967663112216) (lf 11611185315) (lf 11611185315)) (node (lf 1614019) (lf 6272523563778688778248) (lf 1614019) (lf 1614019)) (node (lf 61030076801099) (lf 7305703377987562766374) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1138699) (lf 94567328907308) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 1053936877919010860) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772377291) (lf 7305676339897124077576) (lf 15772377291) (lf 15772377291)) (lf 132507057660081)) (node (node (lf 11879587985) (lf 981890281211904064) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 8855301948771138011194) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 6272631652368769122316) (lf 14430134419) (lf 14430134419)) (lf 3326217)) (node (node (lf 12684894357) (lf 1080989262411497483) (lf 12684894357) (lf 12684894357)) (node (lf 12953559213) (lf 8855419050058031251528) (lf 12953559213) (lf 12953559213)) (node (lf 6510338081) (lf 7674593214670058078230) (lf 6510338081) (lf 6510338081)) (lf 3440955))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 1080989262411497496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 666607518621007880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1062978719843958954) (lf 891813892698193962) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 11610988677) (lf 900818886352863243) (lf 11610988677) (lf 11610988677)) (node (lf 8707709974640019669132) (lf 8633913994989921583156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 999900281473581064) (lf 1695823) (lf 1695823)) (lf 1728691)) (node (node (lf 7748434236364146507923) (lf 981894678989979720) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846777897163571348) (lf 1026922976333529146) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14967038163) (lf 909828289194442764) (lf 14967038163) (lf 14967038163)) (lf 3162391)) (node (node (lf 4228112407) (lf 1117024658312331376) (lf 4228112407) (lf 4228112407)) (node (lf 12819325087) (lf 9150666034429723279432) (lf 12819325087) (lf 12819325087)) (node (lf 15772442787) (lf 936831192845123606) (lf 15772442787) (lf 15772442787)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 9060483083) (lf 2483200005) (lf 2483200005)) (node (lf 12416589989) (lf 8043618180232095678508) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453701) (lf 6493947543058389352456) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856897103) (lf 8781560002974881234992) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1187975) (lf 1053941275965161479) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 8633977045384704884788) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 8191264170624869285896) (lf 14966972619) (lf 14966972619)) (lf 17248936159)) (node (node (lf 10256777031044682629126) (lf 1035945571368353878) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104465551376534) (lf 9150485886046581620800) (lf 104465551376534) (lf 104465551376534)) (node (lf 6107586587) (lf 7305631310497920057364) (lf 6107586587) (lf 6107586587)) (lf 3277089)) (node (node (lf 53330676293657) (lf 963869282075574296) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744801) (lf 1080983764853325914) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731273482311) (lf 8781442897289941483546) (lf 57731273482311) (lf 57731273482311)) (lf 3260747))) (node (node (node (lf 188423) (lf 125353386082328) (lf 188423) (lf 188423)) (node (lf 90068884532267569981440010) (lf 8043681230626878980140) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490512009) (lf 828752500516749320) (lf 13490512009) (lf 13490512009)) (node (lf 16040943823) (lf 936856481612562500) (lf 16040943823) (lf 16040943823))) (node (node (lf 2214731789) (lf 981886979388424203) (lf 2214731789) (lf 2214731789)) (node (lf 16174686383) (lf 1053941275965521972) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595529) (lf 7453151215494289850380) (lf 132505178595529) (lf 132505178595529)) (lf 3195139)) (node (node (lf 10671579283) (lf 125353386082400) (lf 10671579283) (lf 10671579283)) (node (lf 105016045559979) (lf 9150611986836148224064) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034775) (lf 1071938082557460500) (lf 53332690034775) (lf 53332690034775)) (lf 3457325)) (node (node (lf 12013838499) (lf 1116994970222805016) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 1117019159478976608) (lf 13356277955) (lf 13356277955)) (node (lf 130857387475110) (lf 882793494874718240) (lf 130857387475110) (lf 130857387475110)) (lf 3490145)))) (node (node (node (node (lf 548875) (lf 3309935) (lf 548875) (lf 548875)) (node (lf 125906229436579) (lf 1026940568519524376) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490495621) (lf 7453115184498247565320) (lf 13490495621) (lf 13490495621)) (node (lf 1630363545428901930) (lf 7674728331454972461094) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 614411) (lf 1035922479140667403) (lf 614411) (lf 614411)) (node (lf 1351106279510409228) (lf 8634103141776224976940) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027415693) (lf 8781415865796572561416) (lf 14027415693) (lf 14027415693)) (lf 1085498367919390896)) (node (node (lf 1204243) (lf 1026926274868150283) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 900822186498523194) (lf 12550824099) (lf 12550824099)) (node (lf 1728661) (lf 8781388846397831544844) (lf 1728661) (lf 1728661)) (lf 3293453)) (node (node (lf 103364831690900) (lf 1053968763756265483) (lf 103364831690900) (lf 103364831690900)) (node (lf 1548461) (lf 1053952271081799752) (lf 1548461) (lf 1548461)) (node (lf 1859683) (lf 792716004769005590) (lf 1859683) (lf 1859683)) (lf 3277119))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 1117021358502264856) (lf 1368227) (lf 1368227)) (node (lf 127007083520195) (lf 6272568599774962565128) (lf 127007083520195) (lf 127007083520195)) (node (lf 1941739) (lf 891806191687614506) (lf 1941739) (lf 1941739))) (node (node (lf 139275) (lf 981883680853491719) (lf 139275) (lf 139275)) (node (lf 3288719399) (lf 8043645206227906461748) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 7674701293364533772296) (lf 7449747535) (lf 7449747535)) (lf 7986798679)) (node (node (lf 10182836929063844724740) (lf 1026930675263766600) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416606375) (lf 8486529196882861523002) (lf 12416606375) (lf 12416606375)) (node (lf 14430036119) (lf 882782499758440460) (lf 14430036119) (lf 14430036119)) (lf 3293463)) (node (node (lf 10805829783) (lf 900814488306286616) (lf 10805829783) (lf 10805829783)) (node (lf 1564847) (lf 1026938369496318038) (lf 1564847) (lf 1564847)) (node (lf 1603338648727339076) (lf 6272631660065350516762) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3211591))) (node (node (node (lf 10000343173) (lf 98965106622488) (lf 10000343173) (lf 10000343173)) (node (lf 101166882275492) (lf 8633913990591875072044) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535120453641) (lf 693629116385280008) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503521126143666798638) (lf 936857586492899398) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1302667) (lf 1080962874132037639) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 8412679166894570913844) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 1071931485487693832) (lf 16040845519) (lf 16040845519)) (lf 17181819102)) (node (node (lf 18143619768341) (lf 119853210615815) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711688377) (lf 8855401031261475225664) (lf 16711688377) (lf 16711688377)) (node (lf 12765570287405265141786) (lf 7453250299084138692628) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3162407)) (node (node (lf 12953329823) (lf 1035926877187244056) (lf 12953329823) (lf 12953329823)) (node (lf 141300197695649) (lf 8855464095949909688410) (lf 141300197695649) (lf 141300197695649)) (node (lf 57731273252903) (lf 738678306798600224) (lf 57731273252903) (lf 57731273252903)) (lf 3211601))) (node (node (node (lf 1237127) (lf 128652189450264) (lf 1237127) (lf 1237127)) (node (lf 129205167038635) (lf 8043744281021662281772) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027399305) (lf 8781388844198808289288) (lf 14027399305) (lf 14027399305)) (node (lf 8855513644349823500462) (lf 936857581124190278) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3288473609) (lf 1026922976333217803) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 8634103146174271488052) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178546321) (lf 8781316788803793485836) (lf 132505178546321) (lf 132505178546321)) (lf 3318163)) (node (node (lf 14698111123) (lf 128651921014880) (lf 14698111123) (lf 14698111123)) (node (lf 105015911211163) (lf 9150639008433912496192) (lf 105015911211163) (lf 105015911211163)) (node (lf 105784551419033653416149022) (lf 6493974572352735019030) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244337)) (node (node (lf 15235080355) (lf 1053947873035026456) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 8855473108646722584676) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 999887085186564128) (lf 57731273498697) (lf 57731273498697)) (lf 3391845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 1117012562409111576) (lf 12148056197) (lf 12148056197)) (node (lf 1876165) (lf 5534689829625983565832) (lf 1876165) (lf 1876165)) (node (lf 131407546245291) (lf 891803992664358950) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1663115) (lf 1116987273641295883) (lf 1663115) (lf 1663115)) (node (lf 130303739125925) (lf 9150620983040286703660) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906513093) (lf 8191147077034557440008) (lf 15906513093) (lf 15906513093)) (lf 974947)) (node (node (lf 1812127763) (lf 1053947873035026443) (lf 1812127763) (lf 1812127763)) (node (lf 169328347856932) (lf 9150485882748046737466) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641470535) (lf 7305676342096147333132) (lf 52232641470535) (lf 52232641470535)) (lf 3244303)) (node (node (lf 1302559) (lf 1117019159478976523) (lf 1302559) (lf 1302559)) (node (lf 1432179870104141854) (lf 8634103157169387765832) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 15504023779) (lf 999900282413105174) (lf 15504023779) (lf 15504023779)) (lf 3375425))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 8043591158634331406380) (lf 15503515811) (lf 15503515811)) (node (lf 127008023044291) (lf 7453160220494521352200) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177901) (lf 8781559999676346351658) (lf 16175177901) (lf 16175177901))) (node (node (lf 253963) (lf 98965106982964) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 8633941016587685855284) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 882780300735184904) (lf 6375989319) (lf 6375989319)) (lf 25233924214)) (node (node (lf 1220741) (lf 1035937874786959432) (lf 1220741) (lf 1220741)) (node (lf 12416508055) (lf 8855473085556978401338) (lf 12416508055) (lf 12416508055)) (node (lf 1761481) (lf 6124994653782087483412) (lf 1761481) (lf 1761481)) (lf 3162395)) (node (node (lf 12819095707) (lf 1026915279751708696) (lf 12819095707) (lf 12819095707)) (node (lf 175926223028272) (lf 8486529212276024311894) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603338648727093284) (lf 6494019610548032061466) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3342663))) (node (node (node (lf 11074117765) (lf 102263909990424) (lf 11074117765) (lf 11074117765)) (node (lf 101166882259080) (lf 8043645201829859950636) (lf 101166882259080) (lf 101166882259080)) (node (lf 57729259970569) (lf 7010483398720960593928) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194347) (lf 130854232637544) (lf 16175194347) (lf 16175194347))) (node (node (lf 1433735) (lf 1116991672695062580) (lf 1433735) (lf 1433735)) (node (lf 62126769446959) (lf 981883681256456244) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 6051198665889813790732) (lf 62128917192777) (lf 62128917192777)) (lf 2105593)) (node (node (lf 1261025489527685140) (lf 1026940571136852058) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16711688377) (lf 8634058116775067467840) (lf 16711688377) (lf 16711688377)) (node (lf 120410684874907) (lf 101165002719252) (lf 120410684874907) (lf 120410684874907)) (lf 3309863)) (node (node (lf 2617548835) (lf 864793387331960856) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933595545760) (lf 8855491117547673960538) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 108203214782563847118798886) (lf 7305676353091263610912) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391835))) (node (node (node (lf 9739988966106397196292) (lf 136348770959384) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8633859947400709554314) (lf 981879283209945132) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12175328513094792527882) (lf 7305658325498614562824) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 62129856716849)) (node (node (lf 5436219409) (lf 1080966172666970123) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 8855473082258443518004) (lf 16174686353) (lf 16174686353)) (node (lf 5839151123) (lf 675616916899020812) (lf 5839151123) (lf 5839151123)) (lf 3482023)) (node (node (lf 8043618172539877081226) (lf 136347495694343) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855787295844155546) (lf 8486466154184659615816) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967070935) (lf 8191075027137100775446) (lf 14967070935) (lf 14967070935)) (lf 3375413)) (node (node (lf 1351717) (lf 1026930672914726936) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 9150666049822886068324) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642341) (lf 765702103586127908) (lf 66528037642341) (lf 66528037642341)) (lf 3359079)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 131948912312344) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630151028807) (lf 7305577260705321746440) (lf 56630151028807) (lf 56630151028807)) (node (lf 129207851638955) (lf 7305703380186586021930) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 9887652990688889487364) (lf 864790093561856052) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6936768500368374268044) (lf 7379535397975390371892) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114362766885004) (lf 882806691161735176) (lf 114362766885004) (lf 114362766885004)) (lf 679987)) (node (node (lf 12013723795) (lf 1116998268757737483) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 981886979791339578) (lf 103916265447589) (lf 103916265447589)) (node (lf 65427317907479) (lf 7305703363693911605260) (lf 65427317907479) (lf 65427317907479)) (lf 3178773)) (node (node (lf 6375612447) (lf 1117021358502264843) (lf 6375612447) (lf 6375612447)) (node (lf 1581247) (lf 8855473093253559795784) (lf 1581247) (lf 1581247)) (node (lf 15772475619) (lf 7305793441184017317910) (lf 15772475619) (lf 15772475619)) (lf 3506497))) (node (node (node (lf 4630585349) (lf 9059893259) (lf 4630585349) (lf 4630585349)) (node (lf 11208532105) (lf 8633886968994110799916) (lf 11208532105) (lf 11208532105)) (node (lf 8486466154191170060422) (lf 5903651732698609958920) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 882802290967740464) (lf 1957999) (lf 1957999))) (node (node (lf 647199) (lf 1026919677798285323) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 8043681235024925491252) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 8191246156226359771144) (lf 14027448519) (lf 14027448519)) (lf 2105581)) (node (node (lf 47830836387863) (lf 117656804655190) (lf 47830836387863) (lf 47830836387863)) (node (lf 104465954128038) (lf 7896107289032050409536) (lf 104465954128038) (lf 104465954128038)) (node (lf 16644751560) (lf 675621314945531924) (lf 16644751560) (lf 16644751560)) (lf 3293467)) (node (node (lf 14966841503) (lf 1116987273641295896) (lf 14966841503) (lf 14966841503)) (node (lf 106115691421881) (lf 8855473100950141190230) (lf 106115691421881) (lf 106115691421881)) (node (lf 125909249589412) (lf 7674611231267590848538) (lf 125909249589412) (lf 125909249589412)) (lf 3490121))) (node (node (node (lf 13221798021) (lf 117656804573208) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 8633941012189639344172) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912455614661) (lf 8191075019440519381000) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507192058031) (lf 7453376426261984362564) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695919) (lf 864793387331960843) (lf 1695919) (lf 1695919)) (node (lf 11216124826914795126800) (lf 8855419039062914973748) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396716465226540187664) (lf 828743704692031500) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 17249018049)) (node (node (lf 50031738740763) (lf 1117012563415990362) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814629418) (lf 1116998268757999680) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 120410617757850) (lf 7674737328758622568468) (lf 120410617757850) (lf 120410617757850)) (lf 3309867)) (node (node (lf 3422871587) (lf 1026922976333217816) (lf 3422871587) (lf 3422871587)) (node (lf 4765294659) (lf 1053967664244621408) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 891813892027105312) (lf 131407143297191) (lf 131407143297191)) (lf 3318163))) (node (node (node (lf 9740205143287027277830) (lf 900814492802809900) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1417261) (lf 8855419034664868462636) (lf 1417261) (lf 1417261)) (node (lf 14698537163) (lf 747672311913824264) (lf 14698537163) (lf 14698537163)) (lf 1657386792661942320)) (node (node (lf 14026940557) (lf 900825487650652224) (lf 14026940557) (lf 14026940557)) (node (lf 3557187603) (lf 9150666023434607001652) (lf 3557187603) (lf 3557187603)) (node (lf 1728707) (lf 7305604284502109274124) (lf 1728707) (lf 1728707)) (lf 3211529)) (node (node (lf 10403094669) (lf 1035953267681312868) (lf 10403094669) (lf 10403094669)) (node (lf 12685107381) (lf 981894676372734024) (lf 12685107381) (lf 12685107381)) (node (lf 14967038159) (lf 828753600967917590) (lf 14967038159) (lf 14967038159)) (lf 3506485)) (node (node (lf 55528894341157) (lf 1117002666804314136) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940559313576148996) (lf 5460866824533992112136) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196226605860044900) (lf 936838889426518052) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3359083))))) (node (node (node (node (node (lf 548869) (lf 3162479) (lf 548869) (lf 548869)) (node (lf 12148056227) (lf 1080981565829988376) (lf 12148056227) (lf 12148056227)) (node (lf 15369543875) (lf 6493884492663606050824) (lf 15369543875) (lf 15369543875)) (node (lf 61030076604459) (lf 8781442903887011250214) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 106507) (lf 1026915279751708679) (lf 106507) (lf 106507)) (node (lf 1351106279510458404) (lf 1080958476085887020) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129207314768067) (lf 7453250292487068925960) (lf 129207314768067) (lf 129207314768067)) (lf 141303419117745)) (node (node (lf 14027071633) (lf 105562176749632) (lf 14027071633) (lf 14027071633)) (node (lf 1532083) (lf 9150449853951027707962) (lf 1532083) (lf 1532083)) (node (lf 14698569923) (lf 7010501415318493364236) (lf 14698569923) (lf 14698569923)) (lf 3178765)) (node (node (lf 12684894349) (lf 1117018060974129252) (lf 12684894349) (lf 12684894349)) (node (lf 1581245) (lf 9150566955237920948296) (lf 1581245) (lf 1581245)) (node (lf 53332689952801) (lf 8191102048734865047574) (lf 53332689952801) (lf 53332689952801)) (lf 3473723))) (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 1324114368157466630) (lf 1117018059967332376) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 98531217821732469624815622) (lf 5682272789415183171592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071985919098699946) (lf 101166479114282) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1155205) (lf 900818890849321012) (lf 1155205) (lf 1155205)) (node (lf 8707709976289488437388) (lf 8855274923874838855732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465227) (lf 101164197412872) (lf 5436465227) (lf 5436465227)) (lf 15168323762)) (node (node (lf 1220629) (lf 981894679258415176) (lf 1220629) (lf 1220629)) (node (lf 846776247694688404) (lf 1035930175722487866) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14430134471) (lf 101164465848332) (lf 14430134471) (lf 14430134471)) (lf 3211543)) (node (node (lf 6375596055) (lf 810742494416699416) (lf 6375596055) (lf 6375596055)) (node (lf 1564859) (lf 981902372954128470) (lf 1564859) (lf 1564859)) (node (lf 8634112179769926238370) (lf 6272613645666841002010) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 126452897726475) (lf 4630683653) (lf 4630683653)) (node (lf 11879620745) (lf 837764095133827116) (lf 11879620745) (lf 11879620745)) (node (lf 57729259987013) (lf 828747002958528520) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856897071) (lf 936845486496284720) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1302673) (lf 1053941277911760948) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 8855337974269622157364) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 909801898499457032) (lf 16040714443) (lf 16040714443)) (lf 17248936127)) (node (node (lf 14429642899) (lf 1080981567373705302) (lf 14429642899) (lf 14429642899)) (node (lf 12953526453) (lf 8043744292016778559552) (lf 12953526453) (lf 12953526453)) (node (lf 6107521051) (lf 8191075026037589147668) (lf 6107521051) (lf 6107521051)) (lf 3178789)) (node (node (lf 53330676293649) (lf 981883680853491736) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115557171361) (lf 1117012562409160794) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029942616135) (lf 7453340374375221149722) (lf 61029942616135) (lf 61029942616135)) (lf 3293515))) (node (node (node (lf 319495) (lf 125353654517784) (lf 319495) (lf 319495)) (node (lf 102816082665643) (lf 900814489917128748) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027399365) (lf 7305649318299359805448) (lf 14027399365) (lf 14027399365)) (node (lf 16040943791) (lf 999906876395864132) (lf 16040943791) (lf 16040943791))) (node (node (lf 3288473613) (lf 102263641866298) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 1080962874132398132) (lf 12953460909) (lf 12953460909)) (node (lf 16174948553) (lf 7674512144379207122956) (lf 16174948553) (lf 16174948553)) (lf 3227907)) (node (node (lf 12550660251) (lf 125353654517856) (lf 12550660251) (lf 12550660251)) (node (lf 103916399583387) (lf 8855473088855513284672) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690001999) (lf 6272586621870053474326) (lf 53332690001999) (lf 53332690001999)) (lf 3522861)) (node (node (lf 15235063971) (lf 105559559241752) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 1080992560946430048) (lf 13624713411) (lf 13624713411)) (node (lf 1071983720075411622) (lf 7674737335355692335136) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (node (lf 12148121765) (lf 1035947767908483096) (lf 12148121765) (lf 12148121765)) (node (lf 15369576645) (lf 8190984947447971807240) (lf 15369576645) (lf 15369576645)) (node (lf 1630361895557480490) (lf 882796793409601574) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1155211) (lf 1053936877918584843) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 8855464070661142249516) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906463941) (lf 828759097586614280) (lf 15906463941) (lf 15906463941)) (lf 9445818464107209818288)) (node (node (lf 1543675923) (lf 1035933476472012864) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 8412616119798322495546) (lf 12550824083) (lf 12550824083)) (node (lf 1613973) (lf 7305658327697637818380) (lf 1613973) (lf 1613973)) (lf 3326221)) (node (node (lf 103364831690892) (lf 1080990363466727526) (lf 103364831690892) (lf 103364831690892)) (node (lf 1564735) (lf 1080973869248675912) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 8781442895090918227990) (lf 6913040483) (lf 6913040483)) (lf 3309887))) (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (node (lf 1433767) (lf 1117024657037197336) (lf 1433767) (lf 1433767)) (node (lf 127007486189767) (lf 828744803935240200) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726061) (lf 8781541985277836836906) (lf 15906726061) (lf 15906726061))) (node (node (lf 253969) (lf 981883680853491723) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 864790090944610356) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 855758702970912776) (lf 5302214727) (lf 5302214727)) (lf 2039929)) (node (node (lf 1243006692703223812) (lf 1026930672914726923) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416606359) (lf 8634103149472806371386) (lf 12416606359) (lf 12416606359)) (node (lf 122609976631495) (lf 7453376395475658784780) (lf 122609976631495) (lf 122609976631495)) (lf 3326231)) (node (node (lf 12819112095) (lf 963864884028997656) (lf 12819112095) (lf 12819112095)) (node (lf 1564831) (lf 1035945568885276758) (lf 1564831) (lf 1564831)) (node (lf 1603338648727339044) (lf 7453223280784909303834) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3227975))) (node (node (node (lf 11074084997) (lf 98959536357387) (lf 11074084997) (lf 11074084997)) (node (lf 96768164659336) (lf 8855274919476792344620) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729259986953) (lf 6125039683181291503624) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503521126143398363182) (lf 108864000032838) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1433739) (lf 1080962875676033076) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 8486466143189543338036) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 5534689831825006821388) (lf 1712209) (lf 1712209)) (lf 17181819070)) (node (node (lf 13745439023113) (lf 119856096346202) (lf 13745439023113) (lf 13745439023113)) (node (lf 2039993) (lf 981890278326222912) (lf 2039993) (lf 2039993)) (node (lf 122610245066955) (lf 765693307493105684) (lf 122610245066955) (lf 122610245066955)) (lf 3211559)) (node (node (lf 12953329809) (lf 1053941275965161496) (lf 12953329809) (lf 12953329809)) (node (lf 141300197630113) (lf 9150612001129799385178) (lf 141300197630113) (lf 141300197630113)) (node (lf 56631493189671) (lf 7305658338692754096160) (lf 56631493189671) (lf 56631493189671)) (lf 3244369))) (node (node (node (lf 1368199) (lf 131950455947288) (lf 1368199) (lf 1368199)) (node (lf 129205167055019) (lf 963864884700430380) (lf 129205167055019) (lf 129205167055019)) (node (lf 936859236700815496) (lf 6272640657369000624136) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1974385) (lf 999907975907491910) (lf 1974385) (lf 1974385))) (node (node (lf 5435957257) (lf 1035930175722176523) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607917) (lf 8855464075059188760628) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080978823360086160) (lf 5903633720499123699724) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3326211)) (node (node (lf 14698373275) (lf 128649974775819) (lf 14698373275) (lf 14698373275)) (node (lf 102816351084699) (lf 9150666030031676768320) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913153249393756454942) (lf 828750302432985110) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260721)) (node (node (lf 12013887651) (lf 1080969471201902616) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 9150621013826612281444) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 7305658340891777351716) (lf 66528037642343) (lf 66528037642343)) (lf 3424613)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 15369412773) (lf 125351037239320) (lf 15369412773) (lf 15369412773)) (node (lf 1613957) (lf 5682263782215928414216) (lf 1613957) (lf 1613957)) (node (lf 131407411962059) (lf 8781541983078813581350) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1155085) (lf 1116987274916986924) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 9150638997438796218412) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027366541) (lf 792708308187611144) (lf 14027366541) (lf 14027366541)) (lf 974899)) (node (node (lf 10134659219) (lf 1080969472745799744) (lf 10134659219) (lf 10134659219)) (node (lf 169328347856916) (lf 963872581281824826) (lf 169328347856916) (lf 169328347856916)) (node (lf 47834326425623) (lf 8191120057635816423436) (lf 47834326425623) (lf 47834326425623)) (lf 3260687)) (node (node (lf 2214846491) (lf 1117019160754192486) (lf 2214846491) (lf 2214846491)) (node (lf 1432179320012783646) (lf 8855464086054305038408) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15772459235) (lf 101165136936982) (lf 15772459235) (lf 15772459235)) (lf 3408193))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 810742497369554988) (lf 15503581351) (lf 15503581351)) (node (lf 127008023109831) (lf 7674521149379438624776) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941733) (lf 936842187961401386) (lf 1941733) (lf 1941733))) (node (node (lf 385035) (lf 98962489376779) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 8855301945472603127860) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 8781532959386884407304) (lf 7449731143) (lf 7449731143)) (lf 25233924200)) (node (node (lf 1482901) (lf 1080973870792310856) (lf 1482901) (lf 1482901)) (node (lf 12819259559) (lf 9150620990736868098106) (lf 12819259559) (lf 12819259559)) (node (lf 2040023) (lf 828744804740546580) (lf 2040023) (lf 2040023)) (lf 3195163)) (node (node (lf 14966579355) (lf 1035922479140667416) (lf 14966579355) (lf 14966579355)) (node (lf 175926223028256) (lf 8634103164865969160278) (lf 175926223028256) (lf 175926223028256)) (node (lf 125909316706469) (lf 828755800259641370) (lf 125909316706469) (lf 125909316706469)) (lf 3408201))) (node (node (node (lf 13221601413) (lf 105562176487448) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 864785692898099244) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 7231844327605877866504) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507192090831) (lf 882809987549134910) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695879) (lf 1116991671687872523) (lf 1695879) (lf 1695879)) (node (lf 62126769446957) (lf 8412697181293080428596) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750363153) (lf 6124985642184786214924) (lf 53331750363153) (lf 53331750363153)) (lf 2105585)) (node (node (lf 1261025489527685128) (lf 1035947767908483083) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1531963) (lf 8855419045659984740416) (lf 1531963) (lf 1531963)) (node (lf 122060489244874) (lf 7305793440084505690132) (lf 122060489244874) (lf 122060489244874)) (lf 3326247)) (node (node (lf 2885984291) (lf 900822184887795736) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933595480224) (lf 9150639022727563657306) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 108203214755541699262988326) (lf 7453250305681208459296) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3178845))) (node (node (node (lf 79791760533807327459983364) (lf 810742494416699403) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633913991695816810634) (lf 8412697176895033917484) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12175328519692063694858) (lf 7453232278088559411208) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 62129454063665)) (node (node (lf 9731940489) (lf 1116994971229945914) (lf 9731940489) (lf 9731940489)) (node (lf 8855301943827497320592) (lf 9150620987438333214772) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107586627) (lf 6051225687487578062860) (lf 6107586627) (lf 6107586627)) (lf 3514795)) (node (node (lf 10805797013) (lf 136348502524000) (lf 10805797013) (lf 10805797013)) (node (lf 846779546229620890) (lf 8634040106774604464200) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245099679) (lf 720658410730946582) (lf 122610245099679) (lf 122610245099679)) (lf 3391797)) (node (node (lf 29140078338083) (lf 1035937872303685656) (lf 29140078338083) (lf 29140078338083)) (node (lf 8338874188302428700867) (lf 9150639029324633423974) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454227529) (lf 7453277329477995986980) (lf 62129454227529) (lf 62129454227529)) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 136347495694360) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 7453151213295266594824) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071986469458690250) (lf 7453277332776530870314) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 11611021453) (lf 864790088797028363) (lf 11611021453) (lf 11611021453)) (node (lf 8707709976289488486564) (lf 8043618184630142189620) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129756332376204) (lf 891813890416492552) (lf 129756332376204) (lf 129756332376204)) (lf 1666396739890462770)) (node (node (lf 14161207443) (lf 1116998270033264704) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 8412697184591615311930) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 792710507210866700) (lf 65426780905495) (lf 65426780905495)) (lf 3195157)) (node (node (lf 2080595991) (lf 1117021359777448042) (lf 2080595991) (lf 2080595991)) (node (lf 12953575599) (lf 9150620998433449492552) (lf 12953575599) (lf 12953575599)) (node (lf 15504007363) (lf 882787997316579350) (lf 15504007363) (lf 15504007363)) (lf 3522881))) (node (node (node (lf 1409392645) (lf 98965106622475) (lf 1409392645) (lf 1409392645)) (node (lf 12416589991) (lf 8855247897879028072492) (lf 12416589991) (lf 12416589991)) (node (lf 8486466157489772093574) (lf 6051225685288554807304) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129856929895) (lf 7674737344151785357360) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647215) (lf 1035926879402246196) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 900818887963639860) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 891787499989942280) (lf 14966989007) (lf 14966989007)) (lf 2105533)) (node (node (lf 10256524826167014998022) (lf 1026938371845161046) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 104465954128022) (lf 8043681241621995257920) (lf 104465954128022) (lf 104465954128022)) (node (lf 1794139) (lf 7305604288900155785236) (lf 1794139) (lf 1794139)) (lf 3326235)) (node (node (lf 1318945) (lf 837768490630152216) (lf 1318945) (lf 1318945)) (node (lf 106115691389089) (lf 1026940568519573594) (lf 106115691389089) (lf 106115691389089)) (node (lf 1062975421309026468) (lf 765696606027989018) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3162443))) (node (node (node (lf 7231862348606289805445) (lf 119855827861528) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58827831894059) (lf 8855301941074556616748) (lf 58827831894059) (lf 58827831894059)) (node (lf 13490512069) (lf 720650714149552136) (lf 13490512069) (lf 13490512069)) (node (lf 16175194319) (lf 7674737355146901635140) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842271574581133446) (lf 900822189115768890) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11216124835161333678096) (lf 9150566944242804670516) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901350691461298454544) (lf 7010429357724455305228) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17248952513)) (node (node (lf 10404224882845061103626) (lf 1117012562409111563) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1414164371814629402) (lf 8486529200181396406336) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794715) (lf 891794097059708948) (lf 794715) (lf 794715)) (lf 3375405)) (node (node (lf 6644097059) (lf 1035930175722176536) (lf 6644097059) (lf 6644097059)) (node (lf 5033730115) (lf 1080989262411497568) (lf 5033730115) (lf 5033730115)) (node (lf 130857387704518) (lf 7305793446681575456800) (lf 130857387704518) (lf 130857387704518)) (lf 3342687))) (node (node (node (lf 13490004101) (lf 963864884028997643) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131685) (lf 9150566939844758159404) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772278987) (lf 6494019600652427411464) (lf 15772278987) (lf 15772278987)) (lf 1657386792259289136)) (node (node (lf 10805715081) (lf 963875882433953856) (lf 10805715081) (lf 10805715081)) (node (lf 1482931) (lf 8043645209526441345082) (lf 1482931) (lf 1482931)) (node (lf 1728659) (lf 8781343810401557757964) (lf 1728659) (lf 1728659)) (lf 3227913)) (node (node (lf 12684845205) (lf 1035953265466703883) (lf 12684845205) (lf 12684845205)) (node (lf 12685107373) (lf 8412697192288196706376) (lf 12685107373) (lf 12685107373)) (node (lf 14967038111) (lf 7010510428015306260502) (lf 14967038111) (lf 14967038111)) (lf 3522869)) (node (node (lf 55528357404677) (lf 117654187327512) (lf 55528357404677) (lf 55528357404677)) (node (lf 13490495683) (lf 5534653800828964536328) (lf 13490495683) (lf 13490495683)) (node (lf 13282160193960349040712) (lf 828755801064947750) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391851))))))
set_option maxRecDepth 524288 in
private def p31401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c7e37e88370e3e04ba3b2c8190ec93d0e0768f429f830f34361863706a2087a7dfc63b053d3cbe15780f107660b6a3adcf2f0eb53ef631d849a9ed306840338f68888301c42204efd88c213ba3c7c37f06e91d5679987518fba1e3a39ec73d0ea90f6615c81a106b63bf41cb8751104a1e2a1e8c3d90d7e0f423e4c7930f913eee273849a8e6b20d439a4f1b9dfa097478d4fb9821e053409f4fb7812206dc7d84f5b835a037a744cf5b04c91c5e0498e8888d30144234422580ce0892060c71701813ed633b84dc9e4303947904f2580ce3c927d9c109097a037a7d8c1090de312fc06f409d8de202727d7c2e501bd1c8e40587229f17022c7a8471181823e2c3884f278f561bea40dc81b0f421e7c1dd471387c2030479387129f5b023c04a849e9f1b0f847c64f259e4a03027d5c2b31df93ea60848fa68f8320dc3e04fa781260afc06f4fa580c6030438888350df601e40028f0085e30bc406f4f27906e1f0423947af81823c9c0a0471581821c4438a8835104a1bec3d78077000e108a7cfc0c10e221c5441a88250df61ebc7cf8422891302542444fa380de0b0406f4f9b834202247cd4fa18cea13727cfc00700f13e762898f509f3704547a84f99806e02727cbc0ed095e3e1a7cac4a700c60f8422684249f2703b425a85cd1f0d1c6e38d80c09f23030438888350df601e27c7c06302a205027c6c60708f13e2e41a87cb09b93e2637f87ce9f0f113c374c0630dd11d760a8875c9f0b1c440604f83889a136a780cf0104493e0609b8510903f20e440f869e9eff018c7bf407d80c601f27bfc03b00e93df60a880eb055a3c327bdc0631df13de6031803d08aa01da7bbc3b305bd3c360318f330fba1d54111800f000a3c32799c0630e061cb47994f259e4a08a23c6c80b0f193c4600a80c11e221b927bac06d037614ac0a547a7904a1e9a7b9c1e305451ed63c987b48e7b1f7439e46f18de203027b8c71301813dbe1ad8f1381823c4c0af4e958182136c74a87109edb3ad41dd41c99eaa07227b5c6ff0e153da608a813e84c30d6c1304f67811609823c1c8390f051d7603180eb0332072409f87290e851c363ae87dd0e193ad641587988fab20e43ea482b905a20aa38cc71901811e0617d83168eb31d6475a82da8df31be43c04f6584720cf27b1cee906293d8617d83149ebf17ac7424f5d8982037a7a7c2fb1e9d3d6e0608f110eb53d6641a87588457076c2e8822a9eaf20943a84f558e861bfe41286fe9e87019c7a14f5382a207227a8c06501823c9c0a24f4f862a07b41af4f4d90761e027a5c10703a13d26043828501393d1e77486b29e8b1d6c79782dc9e8700e403a4eeb9dd61aca384c8370e113bee77d82dc9e0b1a7c78287ea9e831d3c79fc8370eb53c9679287509e6f019c79b4f21832e1d36060809b0de31c4441a87068ddb1ed406086f10e351b8e3a687550dc61bb437d87b31e413cf638a80c08dd3030438887150dc61ba437d87af1e433c8403c4f3b904a1eba79cc7550fba1eca79bc1db04493cd61f0851b08553cce03a8003027d3cc604c82db0e123cbe41b876a9e5b0254795c4bb01bd3ca679380c09e473c8c0604729904a1ca2793c7291e4b209438a4f238e2e3aac09f47718dda1dc2790c00708493c7e20385b88e4b20d43924f1d80ca00ec07581511df301d40608ef90df51cee405873a9e373adc16d4f099e121d3278cc19f027d3c5e41a874c8e6f20dc39b47ab906a1eaa78ac0c11e271cdc788c8370e253c3e3a081ca8e571cac40587529e1b04fc03a8f0b8e4a3c2641a86fa9e0f20dc38f4f059076207277fc0931dfd3a8e04a8ea29e071bb43aa47ff90721ffa780c75501821bb438c4eff859209da77ec1db04453bee06087691df320d43884817869e1aea37ac6f5102d3bde20a85b89deb133c24d4175812205d2410c6d70cb61b3a0f6c8210f0107ae0f581ed0d4d3b461c38ed09de702842514ef18d5217cc3584edb9db61e02777c2fb1ddb1ad4775c3171dd320a43bbc8390eed1bce41586f30f320ed2773c2d307693b961c586c28a431ab420f85209dc70bfc1924ee1824e0c5a76fcea700651be637c87949dbb07141db47798ef20edc3798798904320ec3ba473390421a7a37bc6f70e653b6e41d88268fa720ec3e94ed986e60dd418682749daf20b43bc4ed5805a00bc2d34ed383e20b2c13a4ed1839e02840c74ecf859209ca16cc2d903820eea766c2c704e93b2e31b841509353b263168ec7890a126a762c82b105a1f8a761c6d50d7507960f281e306ed3b061b983770126078c16482748523078c14882729d7f0e6c1b94ebd8a6214bc0924ebb812a130c1f684889d730b7475bc74d1d6b20d43b44eb386fe0dda758c6d9070a1b0a757c06b01fe020a756c7b11d57202c3954ea981a2035c0194ea783ca079c3534ea580e2130c21c4ea3898a1222750c06b020e11b40414e9f899a037a74ec4bf1d3706c42c04e9981fe01ac23580829d2f12fc2774e95906a1f2a749c4bd00e211741f2843a88c701ac25e8463087511a6035810308d2020a748c4bd08c610e2747c63b1d1b0e343614e8b870e1b0a30ac6151d130b2c13b4e8783d209ca742c6b30b5e3a0e41487ed90721fb2740c63b0d8539fe35586b49cfb13f427f80329cf71ad434b83149cf30b5c33f4e7785ae0a1a73ac41f08b1) (ReplayFast.packedGroup 6 0xc5a193c0890116250c4148777064e25fc83e86a505f20d8c20a88ef0a220c04093831711810c9e446894310521ffc3f6832720ee255c362905b21022632841c3f90b59420644686d713221b544ca85f50d7a211c042848509f6157430f816d0b1a168c2d285ad00660fe483fc1350a2141f683b8957108e021427d84150a221a9c09a813320f7166c2cc80329287223436a8995064e41dc4ab85751cfe250a193c32720ee255a83cc6970d6941de2af896a864f0c9c4c69075890a41ce27d8556864f223435f80890116180c27d85570ab212040b788ef06c60be417d88c10d4e04dc28883270b6e079c2d342f1811a022c30642e385c60bc2838c66101bd41be35a906d9d6a0eda835c80110561ad2834c137064d419e16b8288a0cb1d943c350638c7641661bf86c2a09f0e3c1db491184da1882446d0590112021c04586c3070e0e2c1c683811222230444688ef05f60d8c3c387650ffa0a2416982d71322413c345506184da0dc282fc2fb06c541760f18274a0b702340459050a0b31b040468087011618cc31d862d0c6e2644446898d12fe164430788050ece0a2c14481f503fa0b5c4608911065304dc1a88328a0af1ac482ac82b1001414e17383d2a09f0234045863d0caa413a828c5910c1d413e306898ca09b019c3d98f3b1e063cf40058224a097023425987e6a093023c07c80de9da33b441c380df011e063a823c3e508be10e2822c3e1089e3c9e2128f2700f1410e26481ab0a5e15442c050418362041c378503f80ca146c40c8ead028940f601e80ed08aa01e281dc59d0c3d40e679380768ae715cc81bc5010aad40d631d84a0a06719c42e3864aa063069409f4fe387ca14c47f14fe58c563f927a2c27f03ae3d12817c6fb00f140962968461204a3f7a816c0ab031d3f0e2d28fc2a0571764353502989f61572813c5a70d4d409619783ef87e20fbc35350238f6a108a810c08b056a3dba80fc38b06453a2604582b506b63a2280ecf0904493da67b4872b04450f261e783c90d85406e05582f6a03312f421d50178cbe1b3280ac5650395404e08281d0a0233c241114f399e72089a807c2ff064540362648440a0170f942968fdea01301b40dc80dea00f18b431250058b2e16e2801c629200319543114fff8e5a3c0c7d54f5b80da3d6a342c6870d0a1b0a7fec6d90d9d3fee3198ff98dae1b0a7fbc2c3037a3ec27fac6330d853a7e0de8e9e9fe7167431246578cae037a7f8c38106e93fbe0a5802f08713fb61ee86e49fd7089400984249fd30ab42e486730c953a7e1688e9e9fcf1324298843e9fcb165c3124f399e7210a27aacf5503953f8e26484389f1b3e3403a4fe185f60d727efc4bd08713f7637d8f4287830f043614fdb800e108a75cc2ad0b9219cc75c82249e1f146c0a242078fce3c3a098c131040e00ca7ecc6c90d853f5e0e587210e853f5631285970b4a087a7e9c5130b8611027e8cea7043d3f3e37f80789f9b1ed42124fcb8b9a3c7479b4fc98b9a0f742124fb985a20a8626580de853b0a84360829c9f67139c3494f4585563d141314f9b8c5a1b0a7ccc6371d153e5e37f80748e3f00e438f80749f2718bc15147218e4204ba3acc08b04fe075c3ac43e987d60fa43534f8f80ea3c2c78c4f01855a039c02082851e013e3637e870901353e16385809a9efb054478c4f778a5a10e279acf5704453cc61148f1d9e72109278dc0671e351d6615587589e03021c798409d810e027241dc0671e0120e60468f96906f0ab47c946e380d21b8a41ac1991e390f6603383d884c3022c130482d855e3dda412c08d1f19208e25c8570903b0ae47cd422b80d208aa40cc4b11e69203e0cc8fb8901b01c47d9480b83323e3a403c1991ef9200e0438f9880f3018c03c407580c601d203dc06300f501de031807682bf02240af422380ce088a131c08b04c50586044816082c702240b1442780d2109a212c06908490266043809888eb023423a442380d2108a215c069085510a60348428844f019c113422980ce08a20a2c065028905060328140828701940a1413f80ca04fa239c08d08e511de04684768137021c04d42658116099223cc08d08f11cce41687328f7320b43dc4731905a1cc23f7c82d0fdd1d8641c87608dcf20943734721904a1c823f3c8351f091b8641a86e08f7f20d440347a1906a1efa3cfc7a10f3d1e263d087888eff1e843bf47678f421d9a3f2c7e70fc91ef63f387bc8ffb206440147f790321fda3ddc8190f751fc640c87f08faf20ec3eb47f590761ff23c9c83b0fe91bbe3c986ee8ff71e4c40747f98f261fea3efc7930fbd1f463c987d08f531e4c3d447dd8fba20323edc7dd0ff11f6640587da8e8b202c3a246e5906e1b923d2c8370f491d2641b87488d3f208c34f47d7903a1a7a2b0c7d70ac11bbe3ec8560802b1bbc00a46eb8dd60052373c6e700291b9637280148dc31b8400a41c981d6018c0e44fab80ce3eaa78cc11500ca3c62769c0931da53b360498ecc9d9f024c767429181260a42748c0711d213f1e0838e9684f7024c13d4273812609ca13ac09304e909de04982769d0f024c7434279812609e230ac0930c2910ee038843a810701ac041414b80da052a21ec071087910fe038843e887301c421c4ea587da3a9274cc0511d311d663ac82629f8b18dc36141c9839201d27e1c5a30065)) (q (ReplayFast.packedGroup 6 0x16448e4d1430d6d468626b91c910d7114c22b84d5231e21cc43791a10d6e20a43f6886aa39b13e483e486b8abe217c27c8511082a21942d6858d0b22163c43588690ca6472e242861ea393135c22b918f024e21cc35b88290eee157c42f8137109a1e0442990d38aea434a794c2b91e51471e36b91bc89af01c48cc806b00de31d40368c3309a2135c221918f01a6031429e85130b1231640e883bf1956069415c881d189205e40bb8c0b183a021c0878f50a38b18ec05584a28ddb1bb421551b78b1205628cdc1d522e146668c784d52336268422586b710521fb4222844d01a603140358ca7235a32d42878c25082a260c8cc814d235607441e685ad1d1616444cc519b89a2135c36b918f2336470c035844b089a111465a8633235a143c612810f0a2601bc63e84cf0d121b0c8c991ab033205348db82b90d9632ba8e1c4430a79470631986888e27023438951bf8aea14f287ac19f21e946f6069802322ae05d28ddc39106b946e63bb8314a247448c35b47218e42026a8dbc83d0f5d46d6038806b193e112c65351b380e201ac612844b18393c9e00980051e4d46c629d8920a35f1b2c1a251ad80e201b40358c3b089630ca8d5c07100d6317c2258c58933318cc3168998a35314ec42c51a78c6216e28d2c3fd0f4a1bf28d1c4930d85468631991989a6f01b40358d36a33f143c6a9519d889a114c724519b80e201ac8cd8e6f08ae32f28cdc44d0896332a8ccc86109aa21ba6a1d08d213d34de69b8d43183601b4035814d185d350e0368d3700d6314a69bcd4302a2054c69b4d439a86053c6b75197844a1cac0a24d93829e364a8cad1910d85464e06980c5070e07428c8c0d7018a18cc2774ee58c663b92611c06d00d630e462e814d184546368c686c2a31f0d3c761518d802e009431b863b043d42861c690a0a3170e040b7818ca31307d48c3c2d3049d34e6038806f00da05440a98d351a72173469e5185925221640e288fca30701c403791818cb617928bfd17910c945f6037806d074e0c1c1a24ddd80e201b40358d91193e05446ee517b80de01b417f8340a2f301c403791778b2a178a8bac06f00da0e741a151738e021ec42268423000e01da8b8c2ad10751b8e3718224a2df1a8435281f2a2db0dfc1b9516b8a5a052a8b4c1d522cf0aec112516589b6458e7e787ce8097012c07b8082a2c3129c8afc47307f61e9c3e1515d899610ea80bc6d7202d456e06d80cb03a145662a881748f8f11d432587dd0f8d455e1c086c2a2ab15240b1515383520af41cb5151833e04540a2514f80ca069c38c469187ea1a9a346c68d0d7a1a428a6c1a5028915ce23e8572a2970714836d06d0d6d452628784a2a28f1fd43ba50a386f6428a8a2c4710c11450e41487ed0b5945061bd86c2a27f196c366513d8d521ac289dc4f90d4d44e62c885aca21b0e7488651378a02155c8498532a25f06bc85f435586aa44ba89ac485094144ce2ca85b8a117422c18b51318c7e164c3044413871a18ec05582a28807100c20980329fe702540498ff2a25f1b7435d512d8b2216bc846d08d0fe5027601b809ca03b407403c512b871e1b3a894c2851a25449e04a80910ab540063149000a24b0bcc349512390521ddc3c051218b5e447e3f8877aa23b084c14e42ef870a023c04982ef2215446e04780910321446676b8f60a22f16442d7511584ba1832889c961205302540489028a2230254048897b0abe40a44b0510f853a225a886c6d90da1442e31a82a2a21309741b1860b0ffa1e1a822c4af2089400604a80932001441e277849ea20b025404885010ab9440e0478091031d4406785813ea1ff07bc0f886a6a1fb1afc18686a703e20dda87dc08b05561c6287cc06703aa1b8287bc4b307c2174421550f5822a1eba879d09b091143c604684b10fcd43be15c81a91e7943b608281af01bd43ae08290e98362037a873c4cb087d439615f828f21c7078c13950e1876e437e3cb87990eee43764158e7aa1b7013c04150d98bf217d45ce50d78bde17cc2f58b96a1ab3a0c35950d38a02250a868c5910b65433e85f80df01220dda82ad0550c15433633d90cb8dea20ba81cd0390845432608380f919cd431e1f2849c8e431c843854f899f121372862cf970e15430e31b85b8a183181c32650bf81260b2406f50bd8c5a188285dc10f022a334285cc12102e942de37286fc8f5f01943d750b580ba00ca859c59f0d4d42c617683850c76028c151475b85560b6c3ad8f66a15f0aac0eb827f04c542b625b85c7084942ae29484c9087d424e26190929e5306647948142864b0bfc1c58324a1530db476750a7871e095c1b850a59dae1e62851c399060e0dc2850c0ab0325427e2c785ae8647083c191509d8dba1b0a84dc5010ab1426636d8ff4a12f163430750958c521b0a849c3ed087542463f78800a11f18c4349508d8efe0c52845c69b0b5942261808376a10f13ec2885085815605bc0c8508189f641f620a8510a0f31b7c179868aa0ef0e0c3614ec582de2656242855c932310542df498d8f0a25fe76b878092d709b47594957890a155a4a1c16f0ab123be76286b4918320a435a488d8dbe1b0a193c3270f0a1fbc415888d0dae264436a899511820fe420a897f0bea1ac434a85ac918322344b5855f12ae13ec193878510563b5c36a89950a22049c09b88c120f2) (ReplayFast.packedGroup 6 0x34f2376cc1b03be11642218819089e206425a80d7018a01bc0368d631a9634f424a848b092e13bc0d38d6119d602341f0803701c6200c21590f70dd9200e071808d00de352c06a8061004a1eb479d87c10e123cf423a88030566180c13e82751a9d206603584b501ae0314037806d00c2308460a8c19092a122c24b84ef183e0f8461285cd10321eb43e084730a7e152460b87bd111a064a60dc459089a112c0358c2488b301c403584590a1e35746b28c1c92bb0754111495180e201b435085328f7b034c011838102e9116622181df0ac6306c03880d7018a143c2458d5b092a13bc2858557092e354c20a84cf07f234fc4a8895d0bf21adc3de84589a7f01c42a491c71a7d354e35c86c3237a464c0c54c1b80d601c42878d5318353c0607682ad0fce1ebc37d800300e937960ed883a9a93447c2da4d3985663cda665c663207522fe0d28f0c8ed7174443446058e921daa292c385054d0c760b7830706e5077e0ef831d231e22fc69c89690a4a113422489770be6110c430850f01ae03140368e650c0a13bc8c88151194f22346f24525863a22fc69c8969083e24f48c789770be6077c22180d7018a01bc035850f194e332c63e8cb50a4a17442228d49199934e618e81df117e34e48c789770886035c062807100de01ac2f2850f193a14f42868f01196a11146a4ccc9235e13ba64ecca7088e327269cc44d1a7122fe18e918f12ee077c8bf88bf08ae17cc69c8968917f45fc45f831d0886035c06280711a9213bc8d984531cc146ce0388e6c9a932184221807100da368c730815108a637ac6a48e6ca2ff0c748c7897700e201ac65f8f018be617e44b4917912c922fe28781df83be01c40358c1d117e35746b2c4571abd22fe18e81df00e2110c06b80c51abe463c4bb84ef0be6460c4b441df863a110c06b80c500de01b40ef844d0892113c6b18d591a9634f442284ef2322122c24b8d6119d612bc8c1803701c625a42e886ed9aca1a0434186c31aa20ab445f41dfa31e01ac37691b3184107760ef81dd0fad38ee2e7897d8d620c7e3eb8826863b01ac26b831d231e0c7c61086ed8886035c06284ef0a7a4734035806f183201c460e8c25230617344be8992863f463c18e84d70886035c062807100de01ac376917f1976327c27791910a1e14f42868e3b1e020c7c2f28869234307144874fff80de01c40358c7500da30cc06a802507020e340bf8273189232147ff91509e0301ac03880d7018a110c65d84ef2322143429e850f00de01c40358c75197e0c7c2e48cc09c771b7c74546ed863a135c221918f01ae03148bf91a11c763c04277919120f247442e886eca0f318f4038806f0b8e179443481c520f2243a780c4d7063a468471d806f00d631e42e8850f19661bb271dc44301ae03140358e3b09de3c0271dc443231e01ac287853d0a1a32dc8d78e3a9967111c65951afa3220c7a65bcccd088e32da18fc07100de01b40358017004a1a0c34086c3063e0e341278533043e16e435191aea3a301bc0358c7c8ddb0aec25b863d231e135c18e917f088601c4037806d00d6018461d85e50332143c29e8869108e32d428981c307ba1bb28d0c31d00d6329c035831d088e143c64e517f8b161f8c415873102b23bc64398ef10d6e21a42fc917ea33f16542dd497d8be617e44be4f2980d6093a3dec7bd10613c062878e3b9966111c6644e0d81123c82695c06f1bc238348cc83cb030638ec1d88f011a5539be319888c9ccf412c37d4e578f821d3a20ec2b91e190c7618e84d7083a34e669c844301ae03142878e5708921f1c7324e5780e2035c06287c71cd934e60388443231e01b422a844f1cae143c6ce815122f2467a3e3d18309dd107618e84d7088610743e384551a72395e06b80c500e2143c72f8ddf1aab13bc6a4d191111934e622a918f00e201b42878d9d02a221cc2f988688f8f110c3e349878dbe45023e3c0711cda464406b80c509de01b46d18e6f231e14f44468deb02a2157c2ba885e883b0c7426b8443231e035c062806f00da0184224844f0c0a1f1c7078e651cce14f427791910a2622346f280eb02a221a441e85d1083a3ca473486cb1cad22368cc919311191f1e287831c8c0b143c6cf431d9aaa135c221918f01ae031403789870892113c6b18d4b1ab213bc8c8848b092e19bc6b08ceb011a12bc1f0803701c6460c18e8d65057617443e389930c0a1adc41484150fda16b44be431d80da34f40378d4b231e1a0c3408d510d860ab418e88bf917e464c6a448bf80c234e40cc8ef8863b01bc0358993049e1adc0fa831d105222fc6abc7770635261e26b8443231e035c06280711aba357c27784551aae261c8c1919ca33f21cc2fc8864930f17b42f98415130d46764c985f9082a25f28ccc0d3018a07426aac0712332354e6a9844f1aa94666038850f1c97392c22a84491c9d392e724844f1c9521ae342825289af01c4035919909ae327c8ce919f233201ac03884d7193e01b46c8814f024e110c8c7886b0a793f162a984910315135e26b89a18886260e8c7853c89af135c229845723321354038806d234226844c1850f1b3a05446ef4983a31e034c062919303a20f347e289829343468426b8457233201c403689a1029e368a4d0d19909ae115c0388d5e933301c40368d71029e35124c1c6c30c6626644d08983239f))) (q (q (ReplayFast.packedGroup 6 0x1ac03686eb185e043c037812d0886035c0628497181200fc2458ca1095e0f84277884718a61ae439386c9033e311c0bd886a8d73021c037806b18e2035403080250f821c2437286b908ea0754640860318ca09d413e828f0132039c64746c98dd601ac021806d185e110c24b8c09025a122c4238c53021e40c40a08c9b0a26146c6528e9d09f61574364817b2329211e01f810f033203943858729027d1bae0968071089a113c37580e31c96394c24b8d268dd7010c01c8075025a113c226804300720354038806f00da018401286fb0dfa1e843848e4b1c12365c729810f0916125c7288d27095e0f8423a80990d72180c13e82751c4d072e28d8140825b01c409681cb1c9604b4021806d00e2072c6c8814f0072393c22b8e4d092e348c0718f8c89af3ad435b41cb8886010c09681cb106a1bac26b814f108e0efc8cc484789ae01c403788471c2a39b47208e5b055a03bc45f484780e201bc22b8e131c7e396415680ed117d135e038806d09ad20f616b83ba906b035c0628d548e8720f422984551cd91bae1e59198830f061c36141cb825a010c0e5874300e200e468180e31f0a01c468180e3024e2664375474380e237ac22b84551bce125c6ef472186fe1b5436144d79b42115c6d141cb89ae072a38fc07100da368a0e5c1cb025a010c03680711b42043c0a980eb0e3d1a1e075807489af04b4021815309a3135c430429b833203ac60b41cb83960664096804300da01c40a980eb0072368c22a8d9d00ea125c37e8cf30e1203920e5c12d0086110c06b80c5232213bc0e5829b09a21a1a375c0391f2d1a1e0a980eb007201c403086c30d0a1a04343845500ea1bec37e870901ca34746998d29055a122c8258d2e8d0f054c01c8d311c8203947b58f4289a3035c062844309de464424b848d02a603ac01c807100c21b0c34286810dd60aec26884551cba399c03a44d18576054c075807100c239ac720904b1fb90a6e0968071008601bc14d8d0f092e382c22a8e14853701b4038806f1b06043c0a980eb00721c820efd0c501c9072e0e5812d0086054c075803900e201b403080750df61bf4392870901ca203c67941cb8d7e035c062844309de4644096804302a603ac01c807101aa01b40128497091a01d437d86fd1e0e072c14d915704e6077c6ce810f025d077e01c807100de01b403084551c2a368c7358e2d021e1a1a0e5c6bf01d601c406a8061004a077c175868322ae09cc0e584d10dd6412c72e84551cd51bae73184551ce1134615d82b31c5d077e0378f28839701c4037806d1b0638447008def1c2e023415b84b3106904b6035807100da30cc0218c9f03be134462c8199021e05340a087290e863aac3938443025a32ec07981cb09af161c26b412da32204b2343c3df0d7104b6783870900d601c40368c3318b20534087806f18ea049c06a8061002e009485086871816125c2468cb11972011c1ef812d0d7202343758311190a075413a8c67200a087a35cc08b03b61b92343c03f01cb039404d44d180e201ac0368c33021e110c8cc9193079a13448ca8cba89a34664035807100da30cc1df8cab034a01bc63a83cb19260ab407a84d11ea220740438c4902f2302a268c4d109a639bc4b8456b8c6616ea22cc4150b720c86350851083bf144c4d040438886035c06a80c500e201bc036806b00c200940ef84590642306427791911836211c6588c3318ea30740d3888d18b21a1c289853d0d721b0c0c4838d18160e040bf808701ca010c04d827318921c1c64281150e6a0acc0b0856b1e411a1e0358071111a316465f806f18ea1a1c612868119821724038806f0bca1a2c4b488690dbe4682343c687184b3ffc36148478886464406b80c509de01c4037806d00d612d44238c73186232d444681a70a36173462b8c2519221a0c2f28cb720f225a2612c5cd055a03c4826842b001a004c8b84847888612d406b80c5232213bc037806d00d601841ee8447184a30ec28d888d034e317c63e88470d061a0464b82ad0d860624608817f010e010c7908c4c908f01c4037806b0bca32dc03082bb0ba225a4434884708563cec0e18f3c984314f460fc4f90a21306e190845900e201ac64e8c9e98331164190807100d630646588cbb08a232fa60cc819196a1114664486f8d7a128a40cc44b19650c8660c886f10321154190844301ae031403884ef183622346f54c1b888621bc40c8455064211640ef80711c9601c46af856300e201b46d1815110c2306c35c850d0a6e1b0c42e856510be05fc2ac4c1b80e201b429e850d0a65306640c845508a60c848d94c1782a23d5403a4c158df601d2437c81908aa114c190844300e2464473648198642116440c8071107b397c22b8e60903301c422c83211c9201b46ce844301ae03142779191103205444468dde903301c47308819069e21ca40cc5f30bf617e4434886f10ca18c4899476b905e1ada190c76b089e11342248459088601b440c8d59064205446cf432181a6031441e8d2b1bc237ec0c281d1079a0c848c6483d81ae03142779191194d20660388e4a8ed7077c22c8449089a113c376851b034e12d440c8e65107a01c403780611c1e3c0471e86830bca1dac734481988b21124226844f01ae031422184ef1cc9200e3ef872e8ddb01b46cf44598a1e01ac22c81df00da1bb428d8c15089e) (ReplayFast.packedGroup 6 0xdec1838ebe9cb7447c18c4e598bd644f2729c2330bc539461fa85a69c9b12ec263868e9c970e9c3684e49808624a2720c3f302463aa42444e3f897613ba71ec55f141934a61c28d289a7f34fc35a4e2d826600ca70bcee90d6d38562fa85f9158d384e24484bb0945384601784889c1f17d42fb8ba29c17105c83f4dfb8daa1b426f7c043127123f602188fc9bd700b4017827b01ba12226afc0d901b6357a6f0c15b20bd36960ad818e9b4713a406f4da19eda1ad2408c7f51021367e2af8ae89b3b0fd42444d93874e1b4a6c8c6d90d9925f62c986a912f925fe4bf88009acb131c1658d5e9ac707c40f185ba9ac318f48954d5f84f600c42444d5d8d5241ac8984d5b8bde44f26acc40b2265355e08384ee9aab3d8c35b4d538bea19ea6a7c80110561ada6a5c4d50ffe204c33c4d4389ae0eea69fcd57105134f628286a69a6742941dd471181ea1c42698c5f51d0934be01280d504f507b682f81ed1ec134ae20f85d29a530b9c1534d2780ba128a206c40d0945348e20c821b0b7d3476273840b08dd343e0d580de9147010c4514cf584261702346c2cb0d1933ce0f482c704f5330e23085e4996f0ba41534cb38bd2350a10ac0ef22c904c610a8130995b06848104ca783423a2224ac4c7092904b62f5812c994703bc8b94c9d87be458264dc06721dd32460d3903e991f12dc8194c7d85723da241ac4cf1069077e31781de98f301047a44819889e206263ac1a322a931ce2f590d898e30b0c8764c678702421215ac6331f65098615a8260905b03c44164825895e2092411c1a9104508ae15b822a98cb17a484f480f80ca203a62dc37b1d7d315e2e8832698371b6460d4c178602305a385c1b70e150a46164829098a71b5c89f4c4d8c323b4a61dc6d50d9d30de1638e86986b30c44764c338ba21b8a618c0890116417a617c4cd0596037a613c4c90a52411a612c1fd05153076093831a983305bc37648a5860e0cf2306c8b71832229431988d10c1a1af4044808b09aa18dc31d862d117a21dc46485f705ae416c44f88050ffe1e2440986790c7a1b3c1c7839b06c2226a60cc63311a214ec46b86370c5a14d445e88c9115617d482d86ab20ad1d9e2af88ae8c1b021c045860d11a218d4314863110ee232445e905b100a1d9c144460d907e1af4042808d010e022c31688c9183a30641938c250c1a416c307863d117a163436686390bc2177c367823108e613240de80df1c4203ec68c4c25900a1d9c043808b051218ec43b4c19983a18b4464808d0c7e30648984c1d983a18dc45e4c1d8bee17d4452853b11ad306e1ce86ce98331ffc409867a982f0df41b847158e2a0004006903898231a8c2f14c0b8b2e18ac2dd4c0982a210725ffc67f173f432c35b49a181da1b8a4ccc6a50681264e7858076931f09fc7974983898e0b2c30d866c8dc73c9c37148bf8aea426a446c2e1043d21ae2fa85ef165921962fb85f10bf62fba41ac44d0e851f1e1bb828f1d811ef62f485f70bea2e7a3d0cb9921ae2e4a385c12322b11c1e0ea82b904451bb627d85588d731a9c1f486878b4200ca24ac61b21e511ce0f48ecc87fb048c2aa817486cf012422885ab07f90a5e31685a30906187a0efc26d053d057e0448115033e3c42096c6a90b1e450c35940e58ba2459a021c06d00d61254096844300860394614883503bd0396221844f00da0a5c41a8d768087039424a812d0086049c0df815f03261124227806d052e125c6cf4297889e11340368da482bf010c0af81bf01ca049c0c9415f80d61254036812d02be077e8d68c3682bf01ac036849702be30c2072c495025a01b403580e50892057e2238c3a81cb464c036806b092a04b402180d500de018401281df185630a414b8c3106ce30dc24b848b17fe30d401f84af07c2039438387350f4211cc23a853f0c061ef46138111032e3c840af82b306ae09ec6164367892a46b20efc06d089a113c6d2844f00da110c41a86ed1aee01b424b844f007203ac0a981df19e90a5e06a806d00d600940458087011230b45ff8c27052e0d9c1394495892a010c221898309a3049c60f449589a2110c35c812d008601bc03586870e16053c432918f092a1f1c62785cd23391f1e221806f00d620d463c85cd132617ec737898e892b053c221918f021e01c4037806b0b86179443587c7092a123c62d8cc3095e0f84035853d2332144c1df842b195a1ec40d28eab028921ae06b80c500d6211c62d868109dd1f1e221814f0d86035c062806b23261f1c62d48698ab21222432c06b199220d462f470ba31e1a1c268844300e201b428588610a7a3bc441887e50b16158c299468789a20fe4021810f024e110c0a68199231e14f44398ef10a2620bc0a087bb1d561c048e688650bf2116c01c868689a3010c385814d09a11c2e096844b089a1ae438591ab2326211c03586c309323042385c12d00861ae401f8017004a21a48cc9193108e0f2c361863b1f8203a4225844d00de01ac63e8c970e1631aa434c44d2355211e1e691988e1707541568f491e6a1c2a393c6f30d6d1bae29f858085230d9414846c9833203c43d746b98086049c35c8d3700d604b4221806d0d9230bc22688351b251b2603586b90086053c22181271a6e20d465186b90086053c8da46b980d61bac35c91b519451ae6096806b0d721bac64e46b98086)) (q (ReplayFast.packedGroup 6 0x178c3518344a0c30dfc83049118c5e244294ac3f92527133c2374d598c623562948c0ab2069348e31d8d229acb186c6b2528f8c7233d24c8c6371321077e1bf81de98f3039c63c51358c5a44d2936c6d5251d43d631c926c9e4701947914f1b84be3c6a78ec5d11e3a039281cc453007a01da651c7530e0201d4002822480230544651844d1d56202c008800320713b6604490f49a6734cc3c042ed87360f5c1768ed8a51f1b3416886d0a51b0134041432387120c8a945c66b0d9d4a269038820a50f16e47788402a50b0e247405283820e3d72838c65f20e14a0623e855687430b14875439f87420e7c06f507f86160c248bc85952416100c83f923ca4ff015c02d818aa4fb023c04a84a0a4f7024404a855ca033424c80c849aa4f3051c1a05277867e08ec1a25275970e157c5c852318122023c06180cd24613ffe1198ffe9e3f166478f5273845a07ca938c7370df9449686a9124a4df13ec27f8174a24b4494019526d8b36082c2dd526b835605d2934c03302d643ba281c50307ed0a1e12e8286a4cf13e435c526589f615740bf8510a28f451c30552639ec2498613f8fe0a253024404983769c371afc0c94df79a1237dc1408df29be3386c8948df0a49f0254927525f837a0dca917c16d245d49760938e16a4b70afc1628620a4b30afc139525784ba0d7292ac1b30295494e0f18278a4a306d40ba524f87ce00ca3c8c64d0ff61e42926c2c904f50c161828a40a4970d0419e92498372052a3bcc779062905960b2818d035a0492923c51b21e94916240849a82d305a42ac5125826605ac8925243a47a1a9a920c7f50c1548fe1a0811f0d4d0c16554825d15f50c0e1818305006548f6184830b00653816702851b1af53c060338f00a46748cc07c523b82da157291cc50506161a9a810c77720411c56055849e80d301a438a5237829214ca91ac30b067948ce0d8818ca46307440c54ca783b6329a917c5090ab148b6317826d071a02ac915c213054934c62fa859103fa34c434b912c9da707f47694d499a920c528f4c6a51c1605bc8f452298bd617d457a522782de1572912ca9503fa2bda8f4c6a5205247a42ae522395fa17dc56452218b22182290fc5ed17f148761fc812ca43717dc33f4d2b8c7e34aa90cca9903fa2bf2782cf0518c9485e1c083ab02ce0dca90ac5930c1543461c0816f1f2d396e0fe8e5b21a13d7e7af85aea4271a9c343c59f0d0d3eee31984091f75484627e8f34a41f05bc1b9520da40a16ba75ac63309ce3ad2733c6df1ccd423684690d0a3e30b5c73c858907751fbe3f78ed706360c54093869b23e2144286bce7d1e6b10142884d9387023cd486b84f90a56364a905c2330b3e10b42f152098c66128a8cac5f52329481e36b865b18a61a2c7fb8688a40b1fc43b5520384fe47b28fdd1fb0d6d480612b863d0c1547fe32f8580a3fb1ac48fdce83222d47e62389050a3ef14ec55f51f5814e064a8f9c2d7235547c61fc85b2a3df012464e51ed8b22182a8f5c55f15b547a624090d4a3cf157c5e651e583fa44b28f1c2d71037206c33f51e185ae39e48e8d1d10769429676e90a5062d477e26686d0a3bb13142c051db898e1a442444da389c2368a150c071054147662f6909ea3af05bc89251d586a63b0a8e9c3ef0881474637a879aa38f13342c04ef588e23bd28dec47107f2126a8dcc2d70cf53b661cd8ed8a36b20bc3fb85d4a36716542de51af8c6217028d6c4310bc546ae0e283baa3431654353519d843217028cac2d70de5464620385bea0ab4154359431f8d52164c18f8d5aa31b102c2dc517f8c6e007c05384191c2545ce23e849aa20f023c04a80c301a2441a8b3d0d506e145960838ef2a2c3157c50a5159826614428aac4c5098e2e828a1c5930c7e182a89fc55f15b944ae2af8abca24b0e0407c8373035e0632890caf90bf62b12877c37306ea024c86a50ed8122024c1ba50d9818603340e89102a1af0e047cb816b07023e5c79a816702954356186830f00653b661ba80931db1431626a8e7881f306340c880f903a1384e70984a0a10b0b5c1da507f843216f276cc6d907363b641ba82cb0d9d41e61fb80329e6b0c1c1d38f35068941ae06e85809b270c1c6c983a706e23134353503f8db20e6c368503b8c623fe2819c2330b2a1782770c4f10d3a3b82810c2f906293ffe2f185e11fbb132c21c4fc18c6e3562770cee10a213ece31b8faf882a17027cbc307074e0dca7c6c2571f0b0c1c1d383709edb0b5c7b5c4d50bf62ffa7b4c12d15252e8636a86cc972b2e842fa85fb17292e865f885f91741385e70b831a9ec73a14414869b23713d7e34b908c9eab18d482c4f498c66455a7a1c5a10d4d3cde5e7855f17c13cd623983709e5f029c20b84a29e530ddc1b982c904e93c9e56b855f15c13c8631986d722ad3c1e183913a930f18cc4c34ee99dae1fbc18c8ee90b653bc62cd82090b753ba61fc81270a213b4e890831a9d9b13ec760c05d1d7f01642884eb58dbe4492379c6f30d653a7686a91389cc30b4c7304e8997d2157c5eb4e8789d63bca452c23311491f6e3ed87b28ba7107c2f985d30d691e4e3c988268ba720bc3fb85d29ce3163c3548f5e9cdf0bd43494e6b95e217b457b4e69871e3b9a733c2f307a5394e2ca8e529cc71b6c40b4e61837e0eea72fc2f51f5d1a461f986909cbb) (ReplayFast.packedGroup 6 0x246c38e88da825f01c403581c5025e235473f88310fca162c267840908dd04be0e2807100de01b4035812f11ee102428881270f021df43f292930b1504be0e28e7f0d5620a44198da10eee1e7c1698edd071e0d1417c8971062904a606980d7002a16048c7853d109a21cc8be86ab0a3e214a030c34b22e90056886812f002e161400b812f09ea031406981d1101e04a447e917d11b6018429d801480c301c4036806b1852146c62c401591fa210c00b85651206031406981d11082159c021807100da018448d8e7f0d561c8c17e8829029e103c3bb8d7112163d8428a81f9002904a609780c501a60744420801709ea203c2b28569008601c403581290a3a146c09d8c591bba053c6a2850f1bbe00f41a7917d03ba03b46d08d3311ed0776038806b18b2035401280790df61bf439a8f170e1205847d58da91baa05f41398d0304fa0262094c12f018a034c0e8807100da35c428a851900d630a46b7801709ea203c42085670086018441f8edd0f321e5439881dd02aa04ac09483e300f21bec78b8223044e02dc21090b687c701b40ee806b185201c46b88061016202b407682231ada1d3c12286e51ad20f8c18987d6907f01ac03680c501a6074461480711ae2010c06a838f05721b4436b883f0dc603b40718d6d203633ba41fc5cd1aed203e2b38569008601c4037806d00d620fc44e917d038a226442088491ae230a440785190a2a0edc1dd838f072220dc0768dfb068a1b8c46a82f91c7521260e2883f0ace15a4021807100d6018428d8c59029e203c6a283b70776143c1c880ed1bbe3cf401e8fce908301c4037806d1ad6146c6e7480f91461e644158e7f0a762352391c6ab1ddd13d600b917d10a604bc2b2885f0086216442684f510e61c76355851f88120bf227ac04323510bf67778127210d04be021801701a60314036806b231e0bf4439884d0d5639fc886917d1052209c0e8885710a61ddc3e9896d1dde3d8427a8045025e1c7439187250e0201dc62e880f18710efe1c883b485fb463c021801701a60314038806f00da01ac0308c5f05fa2124886917d1236074461588f7038a049c2878d331aea31746e88de91bc61e0407685170276147c01e83dd0eea077485b42fd98be39fc35588290eee005c02180d3018a01c4037806b221a45f40e88c23024e143c77788db108207144b68317063631746e88de91bc60bf41ee83be98bf005c8c780d3018a01c4037806d00d6018446a883f1cfe1aac886917d104e20c4419889d03a222643f2879f038a308c6d083b71aea162c62e8dd11bd2143c15780ed0726145c09d84a91bc63dc40ee803d1fd9239e4738eee9223167448845cf89f6173a611c06d1846317c6a381511a75317e0a781531ae930ae00b80d3018a01b40e8891b184607146a3814f1ae925de2af801692e307d4127496d90661e7c41887e5038e162c07a83ba89eb043c27a852292d30e041b94965896e075478e493d8f06241a494c04312420fe4207812d127d241e17d835e91cf049c2e7c4090a2100563bb82fb1ec21e0440f803b0252173c1f18fcd002922d62248e649107103c8d3486187f2010c20a812d1259211e36f8ff4807301c403685010071005e0218929002e14d449e40398aea14ca00bc017007222d20ecd0cb0d6500e61a4917a802f005c4b48039254225dc355807100de178c94b8845071e21841a589070d6a07644198eed0f3e05341db41c18b2e18ac8c64017a54225dc02189290382005c2f5929912c9005e0e08017254225dc430834b069222d40218929018a034c0e8803900de01ac4238e1703ea093c1758883253207f44b241c1802e4a844bb88611cfe20a43bb834b069222d406280d303a200e403589710bde211c3c081c0908f053c0a68c5e802f4a844bb86ab00de01b4035825306860b4c1c79175120e005c4b885ef0de5005e037806b04a2094c00b802505d6211c8bd821e908f4a64724484580de01b435183408e3f0bec3eb45438eee0bec77087d6807300e42a1896880734a844bb8039008624a4038806b0bd617bc4b28d1d12e1150e01c92a112ee45e44b285f5230625c21dfc03b21f240ba01cd2a112ee1aac358882f0dea20a43ff8777008601c4037806d007225a48c185e50bc6365c4b8863d22f216342ce834912ca25b445a81d91d0a3a749108679103e0c5c0228543193900e695089770d561ac4414882700721c7c2e783bf108a0d2445a81d9103d2116037806d06820be43eb43bf80721c7c2e8806f00da14541df83431b2a1b2c6cc43bfa54225dc35586b110521ddc0218929069222d4770840f243a25920ecc2fb038345f4473403980da01ac0378c2b254225dc355851301ae034c00b802510c214f42218d7d038200e409381531b0e35ac2c088472332464c27d835107961b0c2888d7b08ce103c6c4824f1b0a087c33b863512e100e6036807100de360c25a8513254225dc430853d088601ac61586ab108a01840e0803902a635ac8cc83bf079635fc70281a901da0abc7c841c180de01b40388d8300d630ac69a850f1b020f7401e81c1026e22d20e0c86100da01ac0378c2b254225dc42280d3018a01841a5890703a235ac69f8eed0382076417e90b7a16e01e2950c0430a7624a294fc51b00214a7636b86cea53747b40fa8257053d4a66038806b1a394a5e038806f00da)))) (q (q (q (ReplayFast.packedGroup 6 0x23c0488c41180208ec11f8c3f18f23112609c095012602446218c890a9232e24d0c08f0126179411d823f053a225c4d08c130c0e30166028c61050a31fa609cc1319320a1463649a1812a023c0498c0d0f2a321a2efc59d1b09008664f918f012231240498c85019e030c4d085df0d8a1b2c32d8cab004226941ad86c111f6450482c891f05ee225c16b8c92934302446248095134132e62ad8960804302446248093190a00840158019195643bc1ad88fa8bbf024c6428095197233042ef86070b3a267a64fcc9f231e3bde4c585ed0bd224ec4d28095011e139c319849e9343156c4d08960993f265c1a78c9e9ddb0e1c81d4321882a0c844c84d2f854a0a9c6978fa69dc717e43558e9c9d63101424090349b3b024c04a8fe48b7710548e2929109763ac46ce85ba9d6310548e280ab06fe18e460c816f031e06c47588f4a9d0715d43664e499d06319271dc5f50bde2882702c5531d3537de0ea822694331a6c18a435186a228626f4c2eb0569378e0de90be9bbf04141534ddd83c620fa6eac57d202d37464e981fd144d3606330868a9adf0e8434449f38a6614d48ae49e785f609741b147f58b2618fc2f7905486a31fd44f98a1b0b3a198c6c089e706a21afc36783311add36061a587f486a31fd41d883491afe285c6c08a1d231e287c2fa89c91ba227cc50d86631afe285c6c08a1d0fea463c50f83510b3a188412b8dd5136624444ed82fb0eee1e0c3c08fe106c6049c1c7815b24661b4a6eac5f51b2a0d244e449f38fea0d244f94d3184ae375430749f39afe285c2c88d81143a463c50f85f5139227cc4ed876b0fe216b41fc86b71052209c3bb8781024e150c28886ab09f227fa4f9c9c91afe285c8c78a1f1b0228742fa89f31a6226cc35f86b71f0a095c6bf8a170b22360450e918f143e17d441487ed0ffe16b430783f91bab11c494849f39afe285c6c08a1d231e287c3fa83510692272469889f29ba320a435b4dcf88ca10e24f9ce8d13651fd63fa89f29b1314a475243f387e6153c24447f58fea286c505c2330cc621223facd890fea27244ed8d7f142e360450e8a0b046637442fa913907f237543508dce9bab0cf41a081b9247e44ec0a54dd18bea44e41fc89db0d4a373e2888127224536a636c8385073a414a505cd7f142e360450e85f524091fd63fa89b305fe0c8a3facda91afe285c2c88d81143a17d46e789db04ba374434b86ab13fe1fd43f585af03ea07f44e4838b201d1fd67a687f5141537461fc8d7f142e16446c08a1d0bea0d4435891fd105220bc0fe87ff0dea272430784710936133c73c89e70db241da6e7c27d1b7f180c6c94da99afe285c6c08a1d0bea473a6c4c3a71149282e12e83630c1e056c2a388bf14150d4636083511b5227246df8a1f1b1207d48074dbf86a23b0a6d4c3510c7626cc6bf8a1703fa36244f9cec3143d0d4631d89b30c5a286c6c08a1d1afe285c1a889c91b5247944f985f5143d27ce6bf8a171b02287431d89b30c5a286c1a889c91b5247942fb853b13e536a631d862d05f6364c4ed4d99a1fe09d21a8c35106a6287a1a8cd7f142e18ec4d986bd1b0228742fa86b7105e20cc37a879f06a2279c16b8d531b2f35841da4d9583fa21ca6c4cd7f142e360450e85f50c5a47ec50d4d8784d23aca6c2c6630bbd360e31e8c1a9b0318cc00b8863251135fe2ca8d7d8c6e3bda6bdc6631835149610986390a4916ee10986390b750e8626683a09aeb15fc3684d71836e497a6b7c6630bc134ae2f88d2a9adb00dc2b44d6b8d82063a012c0310052009400e838122cd043e08781991fad35a631b85c09a8f0d248074d4581260b2c9414d3b857208a269ac5cd1151340e2e682b91e6133ee04580891b7d30ce25b8c3299df00f41ef91a5197b038c03c4ca5833603cc38d4c9da3be19b262fc2cb04f5317625e843e83b3076433f4c599316225c0fe88d898730e1c0c74c2ba1fe09ca614c5491949268665e8549197125c687f8ece92db28fc3c08a4e9293022c0448cfa928316dc42e493d83ae09fc3ad475999b633543ac8cd89253053466e40f981f206b40c648f782364952470c0ff03a1236e26183ed088123562e491690eae1fe42ff48a9a09a109444ec00d1133004c41d44218c561082328c4b90ca121ce43986951ebd21ce7b186b290bf129c26e485d80ba087a2cfc59f086a178a42cc1370649214e316909c909316742f0432987060ca2421c3471dc521062c887f10ffa4a6c2d7483f80ba493a407c575206d1e5612b82831bed1cc62e885c91c9d1c7615689a08dfb09bc1338d928de306ac04881071e551b9607a8fa08ad3018c7c8451f820601ac0de86f08a3b024c16380de8a3312bc1f0842288bb11747f1451584ee09cc0f8861e89eb069c78744218b2e18821f1c6550d150d7e49e879685fb1954310401580c2005c00a885d05fa252445488ff22fa238417d835f024e3bbc85286a907c50d7e8be88e105f623fc42e8017038a0314069894901aa01bc0358421071e0edc87087970f3207d43c1882b049e0d7c35a815b0d5203e44a0838d23060bda210c06f00da0d1494b86a5128224a428843e3871e4a5c4a042fd802a010c8d841f980de01ac12841dd8c6a3ac209dc21f049d04be382812981da01e200ac12901a6035c00a85810ac6463c00b806109f614f48be812f113a) (ReplayFast.packedGroup 6 0x1b962e3844b09521dcc2128f3b0dc91dce22584a90ee61b963e786e48ee7004c0038675056203d43b982dd04fa171c22584a90dfe3d5c03c822517fa335c11e8cd504fe33642398603191e1efc3e586e48ee7112c254894b0ee525ce66d82b101ea11346198cd712e6262e11d8cdc92e7336c22684a901ea335401d80790e0a252e3e886e4926b1b2c67640e581ca338a495c5d107ba12dc2154927871a027c0c9491f8dae037c8389017097e1a3a424c4f913e5200e29386a68f2b03ac7a947898a02255a3afc6d71ae91d167c480788e8703bc8b1885e8e670aec7d24141833e3aac39d8745028240540b04653856e4302300c6531091177e08383c70b8b06c40e8457182064a322a5c44d088a32d2292c23304a5096e31b825a86fb0df4814892686fb157c495425b882a49f2010c021011e02446b5818b0a1e49f2010d02906fa008412d895a80430df481480210bea17ec2f7854b0a4a157c4b3454b8a9635fc49a454b8c6e177a292c02112b617d44aa437d819a030c0e883238dbe0bbe1c38ff4842f0064014821685130e2c09b911a84b7157c4b94259811e024c7c940218042444210bc2eb043d057e36b84e7238104ee35f90d88043034401580210a7614dc21c4021827600848ea89971dee04ec1a482ff042e407a010c13b23aa04ec010807306fa23ec1a482ff04660c8c2f285e304a6094444b863d0b1a167416981f5133e0a1c12e92410ebd04ee399813b123e0d2c0af839d0f59057e399813b123e0d2c0af839d070e399a0afc0210e66265c0af8897012604ec48f90a311f603440678095011e26942f485f1131624ec6ce899f0cda18fc12e8e351a3633bc2058e2882bf0084399813b123e0d2c039808f05ce0bbc2928253134a262c11985e9132d04ee399813b02be0bac31a87950ae21afc4c5868b0d26196c4cb85ed09ce24ea0afc13b02be08cc8c0415f80421ccc44b813b0cde024c4cb854b0b5236740af8289133e0b4c08a88fb04ba171412c868304b6113c22b8e2a8a971ccc09d80190052316410f88030e66225c04a8093012236fc47d825d1b5a37cc2a3911285131ccc4cb88970b5236744cf815f05a608fc144825d1b2623ea144c13b0cde0084049825904b6113c712425b806e180465e87f90e0909662c9808f01260a2468a875f0b8e49020afc0210e66265c6ce899f0b2604ec31883b111b20334061808f0126045447d825d180618f43058801100a3b5c3c48fe107260e440af83b31ec20a140e88d0082bf025404780850126387c70e8d11089e1d0a09dc3b100421ccc031807301a2033c0618095011e024c04889a51296225c17b82d70276265c2f4898b1b3a267c336863f1c8a390c7118dc51a42152c25783e104ba096412d80e3006e057c47d8d8f06763fc209dc019005208cc8bb813a92971ccc4d283b11296262c2f489970466178c350927b12c2157c4bd494b8c72084c2b8919f1295200e800899e8f2b023c049910a8e8712bc0718d6c8e671ccc88186bf102d1cce1aa80cd0186074219cc44f0e8500860108339102e398c35e91070bbf102c93e45cb860e44a22e2c9a10b92171c70043398042200c2b885df1b3a024c4cf8997112e0ce408a88fb04ba172c60086310dae1a4c399824908d2170219cc021100615c444b8d9d133e045447d825d0672171411d87948673023c04982430671300e36b868a9803177c4cb80211b3a267c06880cf012619b44d2863f1343268471748038bbe00846ce80d1019e024c048880306aa397417982e7133e265c47d866d134a225c12e863f191a38bc12089a18b9a380a401c9a10042200c2ef894b05d6225c4cb8d9d133e024c11c82470b96097408a88fa934300842ef894b0c623eba4a5c803132e033c06182f7134a18e410985f10b82102c49d4803819e030c0478093102e398c35e86bf24560bda399cdff0b9a38922efce530041172e64285cd18dd17160478093180a1714601827f180d1716140828318c516ae31b919e8ae3023c049911c8a97381c2e68e42804300840618095011e0064041846d08d6127228bc27f19b50d6666a85ab19c10ce611e8df0822b024c04881148043024c0488021022b0e9c7f840218bbe00840158093005226842e585cd0b8e17148c7898b11f617b42f4893b134a1b5c80085a7133e145c19c835918de02540498c8719063234257833b0d9630b46448115033e146c2a48571100613d219cc3391801145e049809118860d6612e8de9112d0ce604a809306b60d6464391ed10021ccc278854b0d4e258419c9105185a145c4a54c0181260244637835b188126868c789968f2b024c64045df8bbe463c3ca87ad8466178c351833c8f2b0334061809301220d2c48f823310ea25ec0e881c518a230f462a83d9189d1e3e04980910f1d1c261bd83748bbf177c3848ec3133e02540498c8119421e543038ca88f2b1c2404a8ca10122311c76186cb224e30a44b0437d812602441be90888e130d3c2ef85c3004202540478085012602444c5899f0b22268431e86cb0cb626942fb8709189630346438609198a1ffc0d184b510261e5463b82b303b620ec07380e90cf91e5604a808f012608ec11f8795221d1c262ef899f13421b2c89389610b86023c25783e1084a1eb43d987091e06304c69c8c010a92303c63d823b047e31a463c8c949803)) (q (ReplayFast.packedGroup 6 0x1d5607a8bfd007603b403a86fb0e4a312c66e8335199e3e3c3aa8c2d19a1312e0d781b9036a334c68a8cce982b30a466f45ff895615a215bcd8519d6065406d80c7056e335c15d85c90bfe333c0a88cd3035606c466890bb19d202241148f250ea61d5c0778eab0ff6339c27a864f19c619bc77e45ff857606540d68cd301d635b439942b780c601cc0ca85ff056e30546678cdf036606b46688cd3011203ac3f38cdd0ed2312a6c2c4b7097212b42598ce319d2339c67284611b1135b6221844f08aa115c6718ce12016339a607c51b085117fe2ff81af19a6303c0a88d2181ea2ff22ffc0f517fa17fc0448cd10356334c0a887548bff2ff466f82bd032a17fc0a88cdd19a608fc11d81b119b633ac66a8ce901da19cc01d84b9229e15a43ee844f08aa115c3278ce319c2339c2e18e928bff2ff466f82bd0eaa334c0d581b119a233a425c8d210076335411c85ff01da336a690c1b119d212e415e8065032a3be40768d1b990a336a607c0f5037a33a425c81b519a202240ca80db17fa03ac15b8c0e8eab32143aa4d159efa33423aacbfd19be065466d82af0ea933be7bf8cd4998b022c66c4c85847e33723aac0eb07661d541ca4c4b847e336c1d9867305bd17fe04481950bfe3dea60ac19501b606bc0dc81b5037a334c6678cd119d203ac0a88089181f491c6078ce2856f036c06380d317fa02c415b82bd0562336466f8cdb225e06e40da8cd3199e33440a8823919aa00ec7c74c0f81123b647bd8513007a411c67048d580c60aec2e4883b0fce001460a464980e2008406f90bf05520b341618cd919ae336c04581db198a089407691710eae19243fd84571fd2339c3038c0f19c91fe615d84a50c9d1ec685e83f28c0b132c22045ff8076321228bc2af057a336c676810909823e8a222c1051eb5109667083dd0bfd089e1208c4519b503fe02780f584863372027cceb01fe335c0278e9901ea338c2328cef1d5e436c66c801f006a33541ac81db0a2d03d62228ce91d3233840278cd719d6008407f806b0b9a111c1ee84b5084a1ecc79d8f030f9e34e466c82cb044e333c0d68f5b2506131c6738ce5188e336c07a867710bd089e66b8ceb0b9a3a64670844707ba111467484b5084a1ecc78187b11d56089c00784f48bfb076c1598ce119aa0d64024827f05ba18141014517a2ba170c69c874f0e923374101824b0a2d013e74c8ced1a2a33ac66b85c9009e33541ac88d522d2110c3ab87f90bfa1abc610404f99d603fc02790db1d4211946738c4b19c5345667586731891235666a835911a93446221845508760f946704cef899603fc0358093225e0b2c66f80df1eb60ae40d58ccf19a233bc3968f0312ba3202677d1510a261194757801f1fb9331601085cd0b92338c7dc8cec99830d6c0b14cb999da19d425680f50b860aa406e8513086232e46678065034a31ec66b82c719b243ec3ee864e98f706940328cbd1e7a3d447ab8c7a997b00240059196981b19d407a82a9059a0b2466b8cd9181a335469c8eb705b932e621a8f7699570aa41608cd703b632a6112872b22a11c4633a8710994333b425b84b919c6327e2948ce899270664649433b8676333a64cc51b192b1b2c6744c93999e066c19dc33b19bd323e7848078991b113c6754c8988c2339a643c36d0e16132419b86a70bb614a48e94c8599ba08ec66a4c838c0609ea640cc0719a924ae87b892b18ff252c6724c7b801e089263cc06b0202037a63bc4a9094e12ac2568ce319ca33a4676809511b60e844cf8cda98df0ab41598cdb1f523362636c3ed1d2131a61f490b498c701bc7bf807519aa00d40f0803d00660fa46704c6199ba0cd4667444580d603fc74c81b119c223841c38c6118c6338c67383dd0952111467580211896133406f82a905960b3c66c8fcb19ad318e2368e9721323082630c4650a520d5429e4c59889633aa62ac5cd19d5314607f90c917fa310401d8c4e8a3f12d428f8ce8989f03bc03c4c4b9d3233841ee8ced0dca19c466d82470bfd312666d8c478496337226fc0f50cee137a622c6e519d53106226844517fa3a646704c3f8dae3d5216ec27f05b91f6e19a8cdc8bff171c6708359088e42b43ed85fe987b13141f94c2d8356334a614c33119b9304e0458de4981b3034602c0f505761134619451f895e12a46728ce7012a147a4a5c48b19c1192605785c91a721d5c3fd86490c06181c672894b1d75192633985c9055a1922325c6730b920ab4602808b0112002c66c8cd11d7208941b682c904fa1d5c13b87fb0c06192a602c2ad00ce20ec38c919b1df6074c0ed87dd19aa09f466c864b052242a4767860306d23ca2399c5c913e61cca4a5c1951296133c60790c919a6065c0ce8c04981f130c03885c9217e33640ed8d391d723c5c13f86fb19aa122c670903d181b2ff4603c24919b93016674855319a1252e67385c9017a0ab4114894b0ead300e3fd864e98030ccc66e442d99ce170c15689f3004201cc1698fa5095212b42558ce319da33a4038899f19a6042c74f8cdf100e333c0dd8531085a3a924f9c001001640724cfc1b1099201c467580210cd6267c06f49a1811a129c7d2499f99d603fc5fe85dd19ae170c3658cdf184e338469d8f09207910b62168431004217642e180711a763c5c37d8079006a052c08f92428ee70694667853111ed) (ReplayFast.packedGroup 6 0xf946728ce919c243c43d18170832b0ab4078819903aa08943a787531e061e943ec819519d212ac8a785871826023466c8ce50c363a9475d85130a7e15b20cac4cb0a52309c21c8ce107b605c61b38cea82830b147ae404f8d96337a008cf031a71003e0278bfd0022110c0078ce7018e020c0288ce108a233aa027c011001e339c009c45719d500460078ce701de004c2558ce9002230245fe4011801e339c00984a719ca12ac674801119c611946c4401382822ff40088ce308ca003c673804f19a606e466f81bd19d2161c077801303661d5466b819501b6031c86d808319aa007c02881d50872338441d82bb19da33ac0e581708373003c67380ef002605045fe875519ae003c67380ef0366065415c8f248367003c67380ef0022338c3aa8cd701b6023404480b719ca33441f681b3036a333c66f8c7b0a26373a0a0c04f19a6003c67380ef02820224000800919a206cc0da8ccf19be05444c990308283013c669800f19ce03bc009875519ae06546048fa519d20ae466f81b9036a37a46678cd1217601f40a08700809f003c67380ef00261d5466b8195009e06ac0d78bfd19a2337c04482b91f4903be07780f31a2901ee07f8cd28027170c0088ce300262ff4232807a8397004467183ed0eaa335c15c82b319be33640da81bd092905c60078ce70eaa335c033819501b233941ef84db0f9e1f343e587a70f821f9c1b3847505660ab466a860319b2336c0f1828f04e901ee0088ce3001e036c21d9093218d004e2e1801119c6065406d817100f610ec84983e519ca3384046801282e31d5466b82b919be37a40b88c4a80f7170c0088ce30eaa335c0ca845f19d63384399803d19da15a4045808d011233646728cd111b6260c0da875e802700f42b44011801e339c0088ccf035a334c07984a90366334404481950eaa335c03381b919be0ae43f387cb037633a42c380131f062ff2009c75519ae019c0078ce70022333c0d68cd301e612a40d98cd1011206540dc8cdf05723cf47ab8013001e339c2548011199e06cc6688089032a1d5466b8067035a334c07981b919be0ae479e8f3b039500460078ce709521d5466b8067032a01ec66980f30022146c67481bd036e337c66890bb0572022479e8f231e763d5c0a88bfd0026072e221846b19d63f2467040138eaa335c06390db002500460078ce700f6334c07984a90eaa335c0338195056e337c0da8cd101120d640088f3d1e76316421440118eaa335c1568cdb001e339c03d8cd3095203cc00881ca86b31d5462a8cd6856f003c673807b19a612a4079875519ae0ae462a8c7a80f7003c67384a90eaa335c02781ab036206bc5fe8cd119d2337c077851b1039003e03d8cdb001e072e6238bfc80f7003c5fe846d018e01ec3aa8cd7055a33ac0078bfd01b211a404190db06b235a400e801f006a33540ea81cb044a1d3c3a4820304fa09fc66c82750c5a128430d861d19da17843398bec8397170c2e682b680f7003c5fe80ff19a603c43aa8cd7055a33ac0338195018e19bc6038cd500f60754234808306b246bc00f892f03961db43b48f570fce08946d685c3056f118c67141cb99a620b466f81b5031501ee337800f17fa11a467583590eaa335c66a81d5001e2ff407f8cd301e20ab467580c719c217f4024844719b2338c041801d003e118c2e182250e9e3d5c3a4876d040620b413e8cdf074a3b3a009c70719a9003e675875519ae003c0758cd3035a06ac0d78ccf19a2337c0098c2d18fa1cb475580051e061c0403d85c31a75004e3aa8cd71b1e003c0758cd3035a333c0d88ce9035e337c0098ce301da336c06d80c7056e33b42308dc480271734227851b1a06004c79c400f9b1e1d5466b8195001e338c2e6844f11520ae466f8de9039605c6785807c801f1d5466b8c0919d2363c0ca817119ca023423088d5056e33b46f48cdf19363d5c0078ccf204a3372007c2b91e4a088c2e1800f1f3a439a6f4c1af0372334c0a88cce91ab11840b88ce5011a1d5466b8c0919d2363c0ca80db01a6033446a8ced1bd23de47bf807519c2335401a8005208e0f9474985270b861764353883b22e243541598cdb21ca33626f4c75519ae019c0ca80db018e1bec87882ad19b6371634184ee82e311840b8473385761cca0b8c3ed0eaa335c60480db01b2424c75285c30916338401e845500f21bec78b8d3919b2371475d90f30a0205c46f2d0ff04f537162ce861b0bc1363e0598c0919d212c46728d8f08aa252a6c7c0b3181233a425a8ce31b1e1bec2588ce500f200f44a54c098eaa335c0ca81bb037a06c46678c0919bd36b605f875519ae17341144d8f9e2e02fc3aa8cd71b1e170c1144d8f8e4a02cc3aa8cd7032a36b466f8d8f19d206ec0d88ccf181330246694dad835e06e40da81bd19a6333c85d8ce9101612c428988db19c9363e2588dbf19c91d560ca87551b1e334c07f81ab036206bc5fe8cd119d2337c15b808919da337411f823b19d6336c66a80ed055e00ec2ff8ce71b5a15a425a84b119c633942ee8dbf88c2424a6d6c455089e338467185dd1d2517fe22b85fe9b1f34843aa8d6d82a2318268dc0f101da345666980ff17f9072e0ca81b9036a06f466790bb039633a23aac98b0ea901ee03a807b01de11542278ce719c23a4c671475599aa1d5468d4c2d835a06ac6678f1919a1))) (q (q (ReplayFast.packedGroup 6 0x337c06e811b19a2047c08e807b0b8640ac67186190e7a0892072c359047a336c15f82c119b2335c24a874f01ca170c69c40e5892a1d3c1ac823d19b60b0466b82bf19b2076c0728359047a336c08d82c3023a18f406e802f08823af43694495823633441ac823d19b60b0c66f82bf19b20d6c1608cd703b6065c06e807b021a00bc79f873704ca058c301860708bb14fc2448ce4847b08f4671845d19ae0d6406e802f046214b4220423d88ba335c11e8bfd00c6046c6688359059a337c1638cd91a36043425b8cac847b046c668835908ba335c1668cdf058e33641ad8cdf01fe334c1d98d1b127a08f466a445d9a36065c08d8cd10112117467484b9092a2ff42b68d1b2336320224ac19702363344044807b0dd2065c1ac80dd001e1254221852d1fdd12563998cea88bb01ec32484ad096e12cc24a8ce719c633942e1853108ba31b46708bfd19d640f437d8f17045119260338d1b032e046c668808900f61c643b8864919be19445fe80ff19a620b43398cea8ca3065c08d8cd1011201ec1ac80dd005e1944374cce30dcf174479246518a62110421c85c308863e92324cd1b0c9633aa0cbc35901ba032408d8cd100f6008c01380af017a068c0cb81a119d2334c66f8e9f01fe0b346768bfd19ae15bc6718c8d186515be00785498c9233aa28bcc4118662ff2231cfab19b10d661ac84479802337a17ac4a5021a00b426584cd098e338c6748ce50a9231d41f082f486b31f6c66b806702363344044811d00f60434016838f0342118c239856f0e760d6425284cb099a131c38d8ce319d233943e4854918ea0f841ad851708f10d662b7873b08c611cc08d8cd1071e1f6c66b811f023a00b422385c32056338c1ac8619834201ec086802f03b60d6c6098d3902c612bc3a7853f19ca3cfc244860304c9111e0138023001e037c2b7873b08c611cc08d8cd103420e3c3ed8cd7023e0474086802f005a194439f861919ca1ba42238ea319b214fc6604619805e118c239811b19a206843ed8cd7023a047c0138023001e037c328856f0e760e3c086802d0c32111c66c835b0a8e058a30cc0670c061a9c30c86e68e7f118c239811b19a21f6c66b802f023a047c0138023001e037c328856f0e760e3c086802d19d21cfc6728c7506b60d6666c8359088d1cfe66888690dd3019c301861b0dcf329c66c46518ca233a425a84b119c6339415bc605056e1a9a328c5db19c612a46738651095e3392328c4eb0ca1176e29886048adf118c239811b19a206843ed8cd700ce022408f811d00f600bc06085db19d215bc25484a719c63394298902b11b515be017811d023e118c08d8cd10342022403d87db19ae019c23980c1004e008c00784a501be176c674876f0ea60e3c0168ce721923ec46698cdb07660b7c337856f19c612bc67286510b8634e466c861b088d194633685fd8c2e1a9a2edc4ab096a338c2b7d02b19124572239c023004e003c07080ef01be13046734463823633440d0838f0fb6335c08e807b021a008c013802d001e33b423180e101de037c67384bd097e12ec6718ce919ca17442a4847310121f1432888250a2f180c2238cd888e703bc67384bf19d212ec67285490e760582231cced023633440d087db19ae019c044807b08e6125479e8f3b08c6144c2968ce30ba22264215446382363344044807b03421f6c66b8067092a1c643ee851719d2118c2b6c5c919d5118e03d86510c06118a28bc495005e403467187db19ae174408d8cd1011201ec0d08f24892b047408d84b9096e12cc6748ce319ca3af446d4463823633440d0838f0fb6335c08e807b005a118a239c5c319da046c66881a1071e1f6c66b811f023a01ec01686a70b3a118e2238cd91826047408d802f0046009c00784b9095a12dc6748ce719c6368c75e8fde888f09ec8b68274872b12dc1138bfd089a1ba41bcc5c719d50d962ed86a685eb11e41ab8c8280f701ec6428cdb055e305205dc02f0bba185c1858d3d0c0902e60a28ead0a3102de17a866c816345b4239837880f702c4154810d005e006c0118027005a003c66b82bb05720ab41598ced19be336c66c836719ce01ec6388c7919a62ff405b835721aa0db41b28cd1017209d43e382e319aa1b2c336803b19d2161c05d811f0a12333c244815119ca3dfc9388c74817702fc8158ce3089a085205cccd70572337c15d8ced192a335c1598cd9057633b430d8ce50c060ae466f80b706da33441ab80bf021a152463a873f0f9211da05bccd7055a336c0078027055201ec63c8bfd0572337c0118c7119a60d9c67382b319b20aec67680bf016200bc016827b0c320c2c69e86cb06b2198c674811f0c0a333c94f8ce280f7335c15d8ced098e33942658ce307c21334674802306ce339c1598cd9055a336c15c8cdf017e02ec05c80b705520434016866504ea09ec147835706da335466881d50a9231d439c873f0dce1f7c01d856f17fa161c03d4367857633b400784c118dd0d6630c86a6856f131c30b90f2839706a41998cde8393172415d82250eae1fec3fc41b98576146c2e88ca8836712b425b84b319ce338c672809510190656669819901c2030c66d800f00e605440858cdd0662337c28b83b3072a1e2c37f823b19dd05c60a8819900060722078c2ad01fe334c07884cb0332019c23281950b8610ec84990ab07b6) (ReplayFast.packedGroup 6 0x410425f8cd301be06640818bfd02a201a428985810a7e154c3898ce480d302dc67180e5199e01ec08687af00d202342248c7e847b008c013800f01c203bc06f84bf19cd08ae1158cd7047a0b340728ccf034e02dc671851b01823344091812100f604341bc8f510116023466c8ce506da33cc30e86a686f302dc671847319da0de41e3423d847a03940608cd102420cfa11ec0b719c604340728ccf09ea1cbc3da822b19ae069c28d807b047e08f466d84231a3600347a8423d848633ac2278bfc845708f466d80b719c60f8467685d108f20f1c1154479816e338c0728ccf021a0afc66c849509e90f8611e8cdb01ca333c0d380b719c6146c03d810d058a11cc7a8816381823344017802d0116023466c816319c90d6630d8c5e85eb174408e423d9a3608ae0728ccf034e02dc671851b00f606e662a811c82c7131c30d827b02e6122208ed04d113a10aa060c0c1037233b40728ccf033e022405b8ce300f604340118027001e0b14239811d01be31e4082810917fa334c673815109523c8a08ec1b919da0394667819f011202dc671806500f6129426384cd09821c6c6728ce919ce1ed41f0851b18b2108a060ccdb023a030466b80b719c603946678023004e003c1158cdf047a1294254851f02c6037a11eccdb0456337c68d81b919da0394667819f011202dc671807b021a32647a8422b823a346c0dc8ced0182335c0728ccf033e022405b8ce300ca01ec016800f04563dc440e823d06b21cdc3e085130a3633641ab8ce905ea09ec301861b19ca0f843758478845702dc67180e5199e008c013800f094a12a406f8ce70206058e8648bfd100e334a08ecd1b037233b40608cd701ca333c0cf80b719c601ec086802f01ba0b441658cdf19b20d6c08e823d02c612bc29f8ce50cce12220dcc1b919b6346c30c41b989ba037405b8ce30182335c2e880e5199e067c086800f057e0b0c66c8cdf03b632ac1ad81b90a2608ac674874f0e6e1bac0b14619816e338c25b80e5199e067c03d808901821b9c66b44dd816e338c25b80c119ae17440728ccf033e022403d8f25078f02dc67180e5199e04340118027001e038407780df19ce12fc25d8ce919223392060c0b719c60394667810d0046009c00780c101c203bc68d8ce719b60b047d181411f6212ec6768ce919ca33ac2e38c9081830f1c0728ccf033e022405b8ce300f603046768cdd048633ac5fe85c71f0d030604480e5199e067c03d806502b60f1c0608eab016e338c086800f06163d4427a81250a2633a428491c6878f02dc67180e5199e008c013800f094a12dc25a84a919da33a467382cf25063ec406f8103032a2ff21acc0e5199e02240cf810d00f60194789423d81ca333c044819f021a01ec0328f6e81eb03d466b41b38cea24d20cbc0ef09b902de0728ccf00ca01ec086802f016e129426484c3097a132c6748ce519ce33b40d3808d01de1c6c7a887d10a26065c21e844319d619c442f4197816e132467480e5199e12940d384bd19ce03bc03d84c319ca023403287190fba132c67685c319d619c432740b7803602dc0cb8ce703662ff40818082836706cc66d819719ce00bc05b84390a0a144c21d80e5199e0434007852919d2069c0a28eab047a054466e8cd321923d2c27783c7079a3fd211ecd1b0b860394667807b1946335c1b285dd024233b466884b91db106ce0cb8ce7005e02dc21c8023004e003c11e8109028232820cbc02f016e10e464f80ef005e02dc21d85c30872141428980e5199e01ec08681a709563d440448cbd19a2335c0908364816f0d64755870108ca2ff430c8cd7016e336c22f819719c102de013800f047a0b047d1880d036602dc673461988ca2ff41ac8eab0e021cb4781844300f6176c30c8cdb016608f230cc44300f6110403c45db82521106002822286b30394667802f001e176c66f8619017a069c0cc819f19d2334c66880ff0242048c5fe835919ae14a42208649205643242a4c54919d9192611e8cdb00f600bc22085c3205608a467687570cea300a30cc5db19be110c0728ccf00f604340178023028a04fc289846508822ff42e1815108c2334c66e8ce701de31dc22e833119ad176e22180e5199e01ec086802f004606948a6813f0a2611042e1846517fa05442308cd319ce31dc077845d0466335a22ec9f31e4908f60728ccf00ca01ec086802f08ba0b0416182bf19ae337c66c81a5011608f479e80ef19ce118421c843b0a26170c8a684958e5634e222ec0e5199e01ec0868023004e003c06f880d18f203840828ce717fa334c0a88199027e3c8c75580010e02004c03b435981ca333c01781a70332067c6748cd319a2410c09083650a52110205dcc8519ad02de2538ced19ca177405d80b6856f041466981511e1908f63948f57028a3f4c69c4197a07a33aa08ec7391eae076c11140e580f60434017811b023a047c668808906b2065c0728ced058a0b4416582cf19b6337c66c8cd71a360d6c033823d08ba338c2ed8ce9056e339463a84b11e2911761ac80e519da0b3c66b845d059633640ed807b18aa089222ec35901ca33b41678cd700ce046c66882d119be0b2c66c835b03b60b1466d8d1b032e0374044807b021a00bc3a78f571e7e1cdc79e826502c612bc301845c847b0d640728ced059e335c1658cd903b60b1466d8d1b05a2)) (q (ReplayFast.packedGroup 6 0x1294008843301de00d411a8ea881df019c5fe82c10042003c4068ce708ae19c407787448347068c05d41c980ce2ff4227803b094a411403c8ce50df613143d58ce9181e31820d1c0f519da019c5fe800f057603fc7d38cd901ca34e478b86fb0346338c25b82268347019c5fe8d1100ce2ff403c803d19c20f9422f843a81ff0aec010806717fa003c06e84a501fe089c671880d0992130c6738ce919ca19c422b89a10392068c0d481db19a2337c66c836d21ca075466a4227889e1b8a07fc06701c903d6010806717fa003c03d82c519ce037c07784a50996131c2668ce319ca33a47ca808d0f663cec78190450076335411c8cd7193634e466f8cd90cca4394148836d06d21f1a078c03307ca0fb46708ce508a2217a033cc49180e33ac1138ced004201ac0338ce70206003c07884bd01be335407a8ceb0ce60aa468d80ff19a617240ea82251d723d5c13f876d19b220b41648cde844f33ac010806b00ce339c081800f01e212f406f8d1b05a603fc66982cf05960b4466b8cd919be0ecc6038cd50eb23c6c49e40f180ce339c0818ceb004203fc669806b001e338c078822719da130406f82cf05960b4466b8cd919be34e47ab876d131e3202113cce300ce339c6758673180e11a421240f1820633ac010806b001e17342e38cd719da0b3c7ae406781ea33ac008800f00ce333c11380f122d6338a078c2ad0952112c2e684df0f9e3cec7ab8fea80cf0ab468d8ceb01fe334c0cc806719c612a42258d3480cf03fc6698199055a019c67586771a3608a4232822b0e321dc44168cdf19ba192c1248ced01e23352115c4a7095633946c48ce88453023467280ff19a6066415684651d4a424c28985c31979089e07f8cd30022161c7ba8ce8832b0674669416399b6130c67284c919d2132c67681711a42115c0b14171834e06a419d416380c6023415884a50e21051661380130a52338446d803d19ca33ac6428cdb0cee1d0a0a0cd6d1926336c68d80111852337c1d9814119ba0cd41968ccf18c605c4880414199be33640488cd11fe20d6c42a4123899e0ab468d85c3134233942168cea8243165c2df411d811a3392075c5130295039605b8bfc81830044007814b0a2614c4674915310460f641ab853f016502de0758cd31a36336c0778ce7001e33741e58f4a816705d466840af801e01bc28e8cd90df61efc01080df1f460b3c66d8ced0ce612cc329407b82120502032ccd317fa0544032804f016602f4037841d19ad0196034800f00ca0b147d84069804233aa032ccd317fa336c03284a5001e037c403819519ad0196167880719ad004601780b719c6030466881210246004425284b7096a12bc6768ce919ca154c2fe84888023030466880e5199e01ec0868023004e003c1158ce9045200440578ced02c6133406f806519ce43247db810319a6336c5fe81510d910196008822b19d208f4114806919ae02dc67180e5199e01ec0328cd3033206e2032c0b719c631040578ced045633a407f8bfd01ca333c03d80650452004411e8163044e3e7a057c011045633a401180c119a202bc66d8fb719ce02dc671806919ae174411e822901ca333c03d811d0332334c07f8516815f02dc671806919ae17441158ce9002208f411480e5199e01ec0118027023a066466980ff20822ff46028ce6802308a40348cd7016e338c0728ccf00f600441bc8ced0ba231ec66f82c30592336c66c8c0d1a72339c3ab87b512550046114806919ae02dc67180e5199e04340578d1b19b60b1415f814519da336439685d100210de611480e5199e01ec08682d10596337c66c81a51f1508a60348cd7045633a405b8ce3001e144c1148d1b047a336c06e82c5057e16046768cd90ba234e472b8394845302dc67180e5199e144c0348cd7045633a40608cd10046009c1148199034a334c66f80ff0d962ff467683792082339c6028cdb21d60f0c8ad437981ba05b474d4229816e338c0348cd704520de4676816318aa01ec0348f2519ad0de60348cd7016e338c03d85d11e4a02dc671806919ae174431e822b19d20304668802f011602341938cd919ca13142a984890c3a179a114c06919ae08ac67480c119a202dc671802f01ba08a4045808d19b233941658553091233b430e85d10bce0c9a114c06919ae0394667806500f63cf47ab822919da0b2c2314229816e338c03d85d1045101a61158ce900d20b1c66c82cf19da022c03d82c119b6346c0728ccf00ca0b3466f81a50e361f241ca8f3d0e520374086800f06f2334c1f087af101624a41218bfc87c3144c2c043958182334405b8ce30a7e154c4128ce486f301a416682cf0192003c7fe81d080d308ac67480e5199e01ec086823d06f201a467681631ea2089e0d2804e80d301a41138bfd016e338c642897286f301a41158ce9047a030466880b719c60394667807b0a260de409e83e119da089c5fe815119a60f1c672808d07290f860728ccf06f204f403484cf045633a411e80c119a2048405b8ce300ca01ec0118027001e058c26687e701be1bec3659277067e335411f824318a2042a113c0b7044e338a1bcc0e5199e144c1158ce9047a01ec08683791e46069460a43c7898a38121bcc22b19d20304668800f011a339426285530b0101a61158ce9047a030466880b719c60394667806500f6008c013800f19ce) (q (ReplayFast.packedGroup 6 0x1eac00180e100ce2ff403184290856113400690c9032a1f9a001c00319c601a402784c901ca33a2027c00319c6019c5fe8069009e333c0d28cdf0172003c0cf8cd1012201c40d38ce91d3e152205bc011001e052a059c52d19c501a60598ce7017202dc0348cd7055a019c5fe8d1b01ea338407fc03d08a603ac2b486fb00163c5c11140f581fe336404980b319ce02e40018ce300e202dc0348cd7055a019c5fe8d1b00c6003c1f280f51e7a023467284c3217e037c66f82cb19da048c2e18cb913e6110c752412380d2335c2b6832681eb03fc66c80930166339c0018ce300e202dc00780f5024610ec85f80df0872337c1658cb8824703d40018ce3098633940468123087a170c09e4123816e01a466b82ad1a36019c5fe80630172000c67184c319ca023438d87fb0166339c2658ced0cea3bec13e80dd01fe336432686030a4e366207fc0b319ce02e40018ce3016e01a466b82ad00ce2ff468d80630116304c87d8f3d0b861f7437f80eb19c20f9407a909322ba339467686070cea193207ac06717fa02cc67386ff01d63384001845f19c503ae01e8453189d02ce05c800319c601c405b806919ae0ab40338bfd1a36018c00784bd016633ac01080df0596336404580eb1e7a304c37f85c3207a3a4c67040eb8166000c6718071097a003c675802101be0b4466f81a9034233a43b98cd08167000c67184bd00e201a466b800f01ea03fc09190bf19b202cc3e18f571f5502ce07a800319c612f405985c308760f6c0758ce519da003c03880ff024642fc66c8607017211d2059c0eb19ca33b40018ce3097a003c03880f501fe048c85f8cd90c0e01a466b81db017202dc15680111a721d3c79f87c104ca0d5c23b853f02ba02ca07fc0eb19ca023409e80b700d2335c1568d1b01d63394046806717fa018c05c871b0f9233b482587690006338c25e80f5001e170c749843b18ba33841ed803d0a5a3be4667815101fe334a09ec0b9016e01a466b82ad1a363c92091ccdf034a06a40cd8ccf19d2334c7f388211f8d03d6001846119c503ae0018ce31b7e01a42e18cc300d2000c67180b719da03ac66f80b919ae0ab468d8ea50a2631ec2968cce81d7000c67184bd0172019c2b78bfc817312940018ce300e2003c6c28ced017233a425584b119ce33942308f2d2126197427740b99b0a33b40278ccf0006338c05b8067184e14a467080b919ce1184032899f21cd02e60338bfd017a000c67180b700d2335c253845319ca048c46d404f8006338c008800f22d5000e008800f009e02f400140af8022003c289813d015d013e0348cd718aa019c5fe80b7055a346c1138cea8007000c075800300da02e4257804f19c902e605b806919ae0ab468d81b8809f03d4673806717fa003c796804f0892252a027c0b700d2335c156806717fa346c6198ced19d60b2c2e68cd91a721d5c78b87b50df6109c0038128800703d467380b700d2335c156806717fa346c6678cdd0172170c0b18ced19d6113c1138839096a3394674806502e2013c69d87531e2e3aac37d914d000604a20b8c0f519ce144c1e385df0321058e05c85c300ce2ff405b806919ae333c07a8ce7055a346c0078c33096e0bd422180431826146c66c8ce9097e3a5c85f8820817302dc0348cd7055a346c05c8ced0ba212dc1938f248173333c07a8ce7016e01a466b82ad00ce2ff4169800f19d6173422783270e3a20e441b8ce519d201940b18cd91a723c5c37d80b882c735144c189330d020ad207ac0b700d2335c156806717fa346c22684a918aa1b8a078c0631e7a15a47ab8440815f052c6674069816e0b4c0338bfd00d20b3c67680f519ce02bc4b98ce2815f03c403482cf19da02dc07a8ce7059a337c1638cd90552346c0338bfd19d6115c077823119aa424c05740f180d20b3c67680b701ea339c33a84ad058e336404582cd19be0aa4067806f1a36019c5fe844301de33540f08c4519c633ac0788ce9046e0512078c06717fa018c00881a90bfe1f9c01a87cb01e103be0458063007609fc0eb80790df61c0c7ac8771215e3d9c07782db072619043f340f580d20b1c66c82cf19da02dc68d806717fa33ac339898b19aa3d1407786070eda339437f80b9891640f467040af83c202dc0338bfd00d20b1c66c82cf19da0374067806f0022339430380af207a338402e803307ca0fac6718627089e171c1188b9a80d301bc00780b919ce3cb4672806901ea338a034c0b919ce01bc00784bd00d103d605c8ce700de003c07a8ce9097e01a603480de81ff0ac47a583b105be18fc23a40f58172339c0378ceb016e019c5fe800f0042037c2608ced0b8e0ac441c80e581ca337205cc06f016e0b4c0338bfd001e33ac010845701be058c67186e519da13342638ce919ca05c4630851b0172146400187b50e0a0302077c2ab05b903960e581a7199d02de05b8cda8183113462740b799d602ec05b8021001e17242e68ced19c60b1415040b78182019c5fe807119c6113c0378cd7016e039466a824519b903966fb803b191d030607a8ced0042019c5fe800f034603bc66b85e5057603fc7d380df19b20394161808b1a72337c3a98f570f1a1f640e480c1199e06946c2845c8393019c5fe845519c2309c6c28c9b19d103be0d180f519da00840338bfd001e3e8c0778ce30472335405b81c881df) (ReplayFast.packedGroup 6 0x3ac07a80ff0cd619a432d8bc5178605140a086bd0d7e1b645a7813d0ed505164a780170d2e1a541d7839d01be2d3c0a282d305ae29d40088bbf0146050c56a912d03ea0a7412b8d4f0c1505161ce8b4f071e474433d414181d603d407f865b178a2f0c31e86950282051433d88130ffe182c12b8c17163a09749428a74828b050c53a814505ae2d3a0a1c389041e351a0a0c0ff0cd603ac07a865b178a253c00b86690d562e9c6ba80df178618f434b8ad502862d3c5cf86790cf6133c16982d714ea028c0088bbf028218ec14e82a706fe359424f41438d562e9c6ba81430ed505161c182ff06520d1c7b283d28287253c00b80df0d2a1ff4305825721462c7412e90b114e905060fa912c827f0f9c244413d8dea19ec16982d714ea21040088bbe8247093c0fa920c823b0e041b8410b973e19e207fc6a9178103d635480f5178a196c5e040f58d561aa42fa85fb17822df45d38bbf01e310c472940eb8d52198c5e040e58afe48da070c095098a43a2007c00f1a3e342c13f8d188183102429e40bf836e477205ec1b702e902ee18390b88173102425140b78822017a05aca670abe2992059caf30bde2be2057c1091d2d01f62b98501058a19b42ba895680f318f42104077871641a203ac62b04e2100c802406988ce1442033c0330b4a09c4242900680cb435c0194063818a4594083883f093d013e316863b1b2500d605384170941004e31d8714802318e4109919e801f003c71082831bf1003e14282811be90026162868305ed001e1c18842800b1e8463987bd1749000e00380bb19ba001415c8cdf057633b400180c506ce339c0338bfd0012334c05f800f19aa00ec67584570d9633a42c38214801f0014156824519b500260018105000f336c00282af19be0ab46148cd6800b001405e8007199e000c070806717fa003c66b82b7000a003c66b8011095633a4267800919c6000c0628067021614a463b4011800e333c001806717fa339c864810919a6201c66d400f8012338c05e8007199e000c070806717fa262c66a800f19ce43240848cd302a23dfc0348f3302821bec85d87710e4a050c2898ceb002233b42ee846121cd0046001800f19ce042466d90c919a600246718673097220b46748c8719bd003e0048ce300ce2ff425584ad19d233b42ee81448013001c667800300ce12a425b84b519ce4324676806519d100160028cd718520022002c00519aa0754808800519aa019c5fe803b000e333c00180e100ea01e40a88cd300264322002c007199e000c062806717fa0044007815119a6432401a86fb01d6338400287571eae3c0c3da804f0116023466c8ddd19c9013e0338bfd0006001c667815119a643240758ce101c2018c79e914f015e33a46138ce3089a3f6c06040058006001c667806717fa003c0a88cd3219200d437d80eb19c20174111806717fa03ac6708003018a030c00881d3000a00cc06083e519c500d6004806717fa001c667800301c2018c78b80350fce067c0d382231f56334467481d319b242a414882951fb100d60058222801f003c66d8009000e333c001806717fa00d402781a7033233a466990c900ee1c143e8807d19c6301449a407d8006001c667819919a643240d38ce9001201f40d9819680fb000c0038ccf0332334c86481a719d2019c5fe8453184e338203bc003000e333c0cc8cd32192069c67480e100ce2ff481c807d19c231046138ce2809f003c66d8007199e000c07080cb00ce2ff403187e71e7a3be478086fb1eae0014289807d044a110c20f85c3087e338a01ac007199e000c070806717fa02d4786400f800e333c00180e100ce2ff40828cd303323c32004c007199e337c0d2800301c203140338bfd0022003c66b8035011602340048cd919ca07a40278ce1107e335403b90c919a605440344077811a3394001808919a200240008007199e032c03384cf190a042c03b86fb0e4a4534289904719c613d41e38ce880ef019c5fe800301c2004c03c4069827e3c2c7bf404f806a00240008007199e069400180e100ce2ff40278cdb021204146738cd308a605448808076809f00d40048007199e000c0338bfd009e432466983b30eb9013e00180e100ce2ff4229804f0e0a1f447da8cea809f019c0758bfc806b001c66781a5000603840338bfd00c61f9c37d8741009e00d40758ce0809f001c66781a50006019c5fe8ce7219204246698cdb07661e5201ac007199e06940338bfd0006038406280c300223374196803519aa00ec0098568806b0784634400f800e333c66f81a5000603840338bfd083a001c6678cdf034a000c07080cb00ce2ff40a88cd32192041466d800f01fe33848238ce3089a03c4000800b202204a2007c06717fa000c0038ccf02a2334c1108cdf034a038406480c5018600440078513103a31ec1a28cd10b861a941838175009e14a42ab913707da110c22f923d006a017c108856918563312027c06717fa000c864800701c2338c299844d01e2154c08e4007800e02ec0018007020a334c0848ce7016e144c296852b19c633a4254819d00d20ae42234007816e02cc00386fb19b61f6c66b82ad016e144c62a852b009e33a2003ccdb0fb6335c05b8513000e14ac6744007855a019c5fe8003096a01a40ce8cd32192310406085db000e408c3ab4069800603840dc404f896a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcdc36743a18cc642f21cac23d06b50e46225854a858f0b1c41042b78c760ada004c109001106b60d68f4a87130d2c6d4438383ce25021bcc62b20090da6043894885fb0e0493442db861648fa166c6ab0ba50b1e8c1920685870c247a142c18aaa390205fc553017d0abe02c8ede85530e041c69258832f04d40998686815f00f457c82a9015e2bec57288c71196157c56d819718a62bcc2f585f315da2b14318922f02c5065e57280af15f60b0456882af1cfe20c43f2855f15b600f457c86d70ac6162c7fa819709f6133c360855306d10b0657291eb05fa2ad40578afb007a2be436b82af0aea314c3688af3071e1aa483742a995ca02bc57d82a915a21aac358855f15b620a43f6803d15f21b5c7fa84fb032e05fc28883f9082a2bb42d6858f058202bc57d82a915a20bf455a86ab0d6220cc3cf803d15f21b5c1c78633055e231c46583b905a60ebc1d6891f057713ac34942a9855e02bc57d82fd156a0aa401e8af90dae0b6a157cae505fa0b0c55a40b385aa191c33d409d8c7a40ca01ec66f015e2bec46388cb007a02cc89085f515da165420791b30412086473e907f0d4d00f64e7803d15a202bc57d8ae505fa2ad40e286b7105e20c437a87e50a6a2b1426a858b0ac6452c33c838f00d318f4369403d815e2bec3558ae50d6220cc3cf82fd156a027457280af15f61aac358882900d22bcc2af8adb105e1bd43f682fd156a231c46582af1cf219fc51e82d3071a3a3c05582bb00220a9c5528aed03ea00f42da4069858e2a940578afb0d562b9435888330f3e0bf455a8069013b133c26a8ac50812471416689ce80d30bf455a80af15f61aac57286b110661e7c41887e5105e1bd43dd88c51cf228f4055803d1cea2b1420491c5139e11b40e2914b05b232d42c581a9072234b42b3809c807b02bc57d86ab15ca1ac441786f505fa2ad473c8a3d10661e7c41887e50dee144c46483f9238a157c56d84fb0a7a01a422189cf024e07148a582d902b2162c0d48391007a0d9e2b38568858f02bc57d86ab0d6220bc37a88290fda0e046c9863b015616ec576858f213e16b40fa83f9054e0b1c1aec2d3099e19fa15dcc67015605bc27d8eb1026a43f489240af8daa02ba142c6351d1902be46388cb015e2bb429d8ac506ba2be431982850bda0de2142c35d15f23fd43198ae50abe2b6c27d853b158a0d9c15d87e30f720e0c0bf82850ab10e0e46388cb0a2214dc1fc8ad11cea0de69448af2850b158c29d8ae50abe2b6c1ae8af91fea0d9c15d87e90f3e0bf455a89cf038a231c465828509d615ec838904f18750d9e7fa8ae50abe2b6c2678583050b13ec319836915ca0bf455a89cf038a0d9c142818922910a1631984fb118e232c28882851f890da62ae8181093d0d9e376817b1bd90aee57282fd156a13ec4e781c50576158c376907302fe05ec23e84810a2214dc21c848b15a223dc6f3851b1ae50d765728e8f147a0bf455a89cf038a14ec56280af15da13542fb91e286b7418c6c940af8a76231c46580af15f2061631b84151e3e469c350859b0a22382c71640af939e18dc0578e8d147902be57282fd156a07143378ac50c6e0b5c2af8adb082a13ec3618537226614440c2926502fe2b4457981891d4a156420f84a3015e376219dc415251d0c66352903f0aa2316a17ec8c711960e1c17ac39d0696072a176cd830cf10b9636c837b05d90b7e2ba910c85b72b9416d86d085bb13e429941cb8db2072a16dc57523d50b460f18c5e859f15e480b42cda3e628f2163d1c51b25065e37688bf0dae231c7fa86c1032e0b1c562419789ce10240cb42c78d5e470a161c1c5139d0b064108af285772b942c58323038a2ad211ac23503e50ae686686b2856f102c67a42af8c7618dc51e8aed0bea39e2154c38f20d90a86354812d07f239644148543104d09962d7911f04c90a7631b8481080e128214ac4850d7a189431186a10d8a155a148c57702d10a166b78692850309c40f9426585f60c620e5c1cb0da108f63169156846f0e6c0e5903e824318ac09042318aea1e22115c6f50ef508a60fe87ed0eee28642d74227a3da44644004225826a143c83c42238b1e1ab434f421585f635220f4c6690d9907862058d6883971b641ea83d307421b3a0e4c655183506e602c8055032106ce12e9142834b195494e4005800a21940d285f90be62fb20d2c865034a2fd20d3c62d239506962d48865243d068e018827304f20b2c14b41978dae1b0c251849b1de6062426285110d420fcc0cb8de305f9067e2429002833b0db438541998c5e09b41bf82a4832f1954367419589f213f47ff41718dae0b946c04163a50e3bc483d84032339057632c8656828b105c288414387060ca402c884281d71aac5d386a9178203ac0a18821178a40cc5df85f50d9e1afc34b86950d6e483441481f50fda1ddc6a385ad15aa0fe426883168287050c53a86a9178203ac8198bbf0d562e9c07f8b7d0bf21a546ca8ad505fe0d2490681f5203d050e3548bc101d640cc5df86ab174e03fc5be85f909ae03ac60d8b4f02862b543548bc120662efc1d38b1d0d562e9c07f8b7d0bf221cc0fa8697071e05141ae8257076a0b4c055829c828b03ac60d8b4f02862b541d38b1d071e1e143c18ed70f2e1e041db8127028306fc850413d85d2093a07fc43101eb08cc2f240eb8c7a) (ReplayFast.packedGroup 6 0x542274439802a10e208ec015023911ce00a8472889700542254449802a112211bc015046d0f6600a83d887e700541f942af802a0aba1f0c01507c1065e00a8196839700540e54185802a061230cc0151cbd089600a822480eb005403a40e1802a03822ffc0150d0d17f600a921282bb00540ae45df802a31a22eec015107d01ee00a807a80cb005403245db802a247a2e9c0152485174600a907a8b9300548b3439f802a0e7a2e3c015250516d600a907082c700540b142fd802a0bf22d7c01524cd166e00a91248b0f00549274303802a0c0a2c1c015247915de00a91e88ae700546d1456f802a43522b6c0150d71159e00a912e8acb005485f4561802a433a2aac01518e10b8e00a82e28aa30054824454b802a3b422a4c015208104c600a81308a7300547d840df802a037a019c015006514c600a8e7c8a571b5c1d38e4b00d647fc36745278daa0e5225bd139222e0fe40fa84b6867f3e5c47b833e833f18cc32a8485033e145416481a48a3f163c3568f048a3b08a4409451b83fa099228cc015015642848e292910de2064228bc3b504ae0b4c20944f58c7a48820b0c1610e6a158226fc6d71d1d13763168cca85eb005417a44d7961e17d458944d18eca1fc473b85af04ae163431044cb8c7602ac15244c984ba39da261cb430bea2d1225bd1c5252203140848e3e896b083c34480150d9e3fdc36644a980a61442252d25b01f60bda1f1c4fb1d890f7640991b882e7270c0fe89f480cf00544ca817300cd0d4e317826d052a416218ec6a7050700547e142618cc6244203cc25700f1083e31483e283af49ac0c940998c6e128a020c0410506075c04c870d04c107e608b814a80c3164c695401580c20052094c5f51b29048e1ee896481ab1b7c84740d383ea0312037c13700dd01c684a8d9280db18fc8dc406b87020c72021cf170df604a200bc5ef0949005600a806d0692034a00ac06d00860054499801706a604dc035406f80ee1a942884017802a010c49988a301aa005c093804312721aa435a882710521ddc3f6917d11be3d8417d81f506421aa4021892d0bd6163c3eb90831dc101ae02189390a7a13e44308510802f010c00a893301aa24e435486b510521ddc451878122fa237a00ac06d002e00546f7835301a9005629a801503f212a201cc20f00ed005e00b918300de01c402185e30b1a45e401c892d0a6a24fa01cc03900de01c42f2863d00d614d44a3406b8bea1adc414882f0fda1bd425b40398086248401c89771249005e021807100de01ac73f882f0dea179431e8017230624dc8bc85e3125a16346a985f505a6048a00bc06f00e2179431e806d1cfe20cc3cf882f0dea20a43bb87ed230645e42f1858d252e0e3c8be801703ea12d425b88f306923d8446744b591d60d247b088ba802f005c037806b096912de038806b0bea16b494a8678896b3b9c12744b18d5e14f2257c1c50b15129635484a4895718fc05744a58c7e0ae223bc63d237110ce7758253824e0c820fcc6a100e201bc2f140d785a603161c680ab0c760a9a036c06d0a6a031400a831122f62132062c0c500da034e29a8014818b034c06281d1026e34da036c0171d8637bc021918500de01b41a18845071e010c038806f076e1e6441585e30d6a1aa449940d58a6e005200bc01701aa3b0c48d40d581ae245c219890f002e0354062806f00d607e412981f505ee084c4858c650fe220bc6ad4433802e01c4037806d18220d0206bc0d72306243a0fcc01703f1035e23b801701ae01c40378432892b163c8da4477802e01c4037806d0686266423b86cb0a66005223bc01722f5035e47e80d700e201ac2f58d1d1215035e48d86db0d76005e47e8017122e460c48784a511fa01c403580d7121611dc90e846e88ef005c23b891681af005c48b929911f9005e24a88fd002e035c27d8015095310247c040d781ae034c2c044a78c7e19e200bc017092a23fa00bc513002e466442b8015026e308a00bc8fd002e129648d853906a6005200bc017121e12942b1807100de01ac2f291770bc618f4485858d12a223fc3558e8523120ae2252c07100de17d48bb890a802f158c00b849511fe159448184fb20e6255c2388d5d1225125629a88fc88f3163c2f485ac88ef139c47e423786f60e6c876823688eb2e442fb8bea88e70e7c0e543918722332445a8e6c88c7187c31282cb18550e4641a8391197d116631b845888bf1904269867888bb0ebc3af4457874e0692011c02f00460c940988d4688ab2f7412e8b2488a72e545f98e0f17f504760488d0e817704642a980bb023a05d2227ce7d0a2111366bb8d9b07663632225c6a7089314242838032888f1b0435e83a71f0a480436742b38d6620a43ff82b904fe182a131c6a90fe9076e0ed82b304c50f661278255066a0f62220c62f0b4a09ac310443f86fe09b47c9443b8a12049221cc093185d036e06380db09dd10ce72a87311c1110b6256871087ff0ffc922442b821213ba1f1c6d707c50c961a48324885302ac31d8e12884f07d47b0442584d61694939442382b60d7a20ec5a503e5100e2af89c687e748f401985a522750d7e1af83b687d7051c09243e1840a084401943d9a47a04921eacb290bde2c9a1e5ce1524450f1e6da8da71b62359c4038c4287871a946f243b98d461a9487f8cf318be178219bc6a30bc2)) (q (ReplayFast.packedGroup 6 0xebc1d6855505a643940fa80df05d200f43278b02807b1974551803d1472272c12e86488cbb437c1da40d381a63d82328c23306860cf491a87ad0042482c2188583029601fc06c80c70a4a09441f082f68c9f2ac452c8b6104ba0a1c8328fe0827b17bc3278381060e17ec01082330072282c07a8f851f2e485c9058d930dfa05ac1f080df010204f2327c3a700d6157c5e4439987320d2c4524649838a374a217c0f5241608cc03f80810b060cf41a083ad201103d6217866901e9191e16d924a8c4f08cc8d645db971217ec5ef45b397be17bc5058bda821f0534087454b83ea035a243c4870c3d0a6e1c6902c837700ec14d419fa1fe09e2058c307037606dc058834480e300e4731807082e7152c349407180e20c8c01c407180e2067c4fe407182e600e436b8071187e00e22a5c4eb0bb5130e31982c68543163c15041738986067c01c89d702e6137c4d641739386216c4fa803902e63d84738877513ee3d3441082c7071e18a47f0825d13f1130e26180388a8f195434443378a7a15d4368419f80721b5c26182850a96067c038c38100e1067e36b8285066e2d14535862715922e4458a8f6105f607142af877b0ef22e1c3fe838f033e1b3c5d1863d06fb09748f643378a7a1b5c14285470c8e13e432481fd1b2a3d8473887ef09ba1dec3bf88010fe220cc19b851107f21ad434a85b2866f13e41be86d7026604d4327880f1d060cdc238863d24422e6a327c66f066f1b5c32d83370bf9192636b82850a8e2aac55f8681038a067c4078e830aea22fc31986c3015e120438b865b0da205ec12e88490666374a323c6d7153a2c340fe855f1ce22c2c588865b1d05151e5298a3314ce290c0e2855f0a8e29922a5c03909861b5c5a08b89158207142af8b7f072a2c3c29e85478aea22fc34f86d08a833d8412e877b03da1ff42a3905089bb008425ac6d70caa18a425a44c38dae3b9224cc63d091f3a0c29e447b993a1b3a239c4f90bf90f5e27985410a45073e17082e901bd073635f86ce80fb073c0e68e9b087205bc3844039807201f41cfc6d907290b162be80de80fb00e41aa807c83d30bec8f2407d858a00e41cf8c3903d204cc36c853d05be01f21cfc03903d214f40e782c5070e143c886857d1f8e127404a834b08e50b1601c81e9070e1b64050818302fa023c29e910d0afe15f42a5839f0d9e0b141eb41e9870e1b64361862d223611ec288853d0932123c0c88193101e073c0e6926b21721a9c76a81e901be0e7c94541e98afa07a223dc3870db21b0c27d84ff03ae126461041d783ae0642180c38705e901f69288d7502e900e603e8527007102d60fa8570807301f401c80b51b262e3c2af83e3170902d603e8039016a2d045a284c314a636541808aaa816b01f401c8d9307c6364c23d92750bea0c0405a447b973227d45348b8905ae07146d086a90d562e4c5b9859d1e0d0c06180807703ea48342c6864f0d4d00e603e8039089f2e3c1d3806b09b900e603e83810072113c1d38f8500d609b423d4641880a00ca23dd2750bea21cc32881f507f2031421491c5252211ec21545e3905e0fe425bc0c50dea0d761ae91c4889f0e045c48307074e483c22743cb906607d4093879f0ae100e603e85e300722b241e586b710521fb405584b7015e066413081f50c91178e5608039860200e22d7c59104ba0a1c339860a89af097431f9143102246e2231c16d0506118a23ac7ef0f31065636a8e8e80fb463c03e8021127624c486c8289114e0e34323407d80fa065426b85af08ea157c8df8b868b5f17d45c7853d0aea13762af8b848977121426e41958b5e192c03e819509f649d438584fb016a0e3491981270c810656325807d0b5e065409981270a1e14f42ba84bb0d0d065628883f90a7a15d493a853d0aea02d43388651071a16740ca86a68b5f192c32e44d7971214f42ba844e832b48cc29e81b70aea42e203ec64b00fa001426b8233032a16bc26183cb0586382c2f1847513fa071409281330066167c29e45e39c160b0c2fa89fb171e071409281270266065c39180330bc610d45bc45af96822b045c48b99058627d40e28e0b024a049c09981970e4600cc2f1843516e5049629e8c2109f2167c20b85830b5e051c09283450d3f056c1c7835e8c831a048918b0b0abe2c3205ac6b710521a0411480b48ae3428473080c480fb192c29e84f90cba382c32081270266143c25d8fd10d0e04cc27c8e0b213640dc240817d0b0600cc2fe81eb226e193419986d10da61af403e84a30ae2093a343d2750d0236548918a428d0344ac55f44bb871a02ac8e2929101b612ec7a584ef0856063c06480c5082605d4753823104f5190627c8e0b1e6a160c353858d0a220fe432085ad071a428405587eb0fe206447a6882f02b606ac35b81d1162a2b2408282fb06c619de12b84128ce304b4337cb8b0abe2e0232ecb0f17322e5c5a08b8913ea2b0435b81c505f620cc6aa879f03ea20f41dd80d714d1196638b8eff0da5195e8fd80ae8ca7198c38b46518d6e20a43f69139171a157c5c146278c4e2b22265c38d0995193e27c853c8c9b09441268101010503e647b80f889af135c58a464b826e0c92324cac91ce22b0a0cac6a10329191e6ca887c8c83144435383f90b1a16b43f987f10efe20bc35b8b1515923d84313c1fd14d5113e2af8b7e802b) (ReplayFast.packedGroup 6 0x44ea2ffc3211322137609a84dc8bbf47142c3801286bb0d7406245db87f2049c8454459824e11622bfc4d5094d0b162bf82c485b30b6434945998b22166489c45c58b22166221ecf1f087910b620f8e4e81630e940584289898a1ec2106c28904190aae08385c4844b143411240638142018a077c2ab01dd0ac6158842c80eb024c03a418584b606122e4d0ed0b91018635680608b9f1aac2a145b589fe14422d9c5912272167e88b859987f207d469884ca8acf18ec0518cb684f70a9c15282e104f513be03991868607029c02f40779426157c50e406f851201bc1818076893b13bc24e456190661e7c41786f505ae365c8dc4555964a157c58f452587560ea42b0421d85f23d0a106c13700de144410e820c8a47103c8d7451591de162a280c5eb140113b636b8d750b6a4a72200c6a122b21742181c41108020c0a206c0a70819114622882a6878b0e340b582fd03223acc0c6809f078a456c2b34245882a0912106c20d0a611146025824e86730ce440c8cb108a232ea272c04b04a9137609985d08987036483544078b32101a23dc6ab0d522b3a1e8c54907a110ee302900d0d99101e20390c280ab015402c8192800b001420a843a888b0d14117847a887709140024431875a198494e4379882a0de2122c63708b235a40998244885f13f427f82ba87b3116409981628783049c00a43bd8892155a15dc219041200ca142c3bd0781091678f80210b721a8412242758b2e48e2123c275057e1a32035c4eb09c6037a002c00509ba1b5c03582bb1e9214d436b82850042139c0af86331f7610247fa82b51e5e1c5c46d84a308de062412382410a2245bc00a42bb800a1abc15d853c87af18f48a243a38c7a4a7215dc63302e21b5c010845d1baa186415d80de87172edc5388b1913ce2b32148c50105210e0e28a862286cf14c43534349875e0eb416c433d89f61a9a192c5310ba50b6627284ed01bd05361d680de827b0e8c1d280de81030e34152406b800a0084261403988e23eea011c4fb0101001601c85f900e214d401c85eb0bea008c5de8be3004228a4002830116cd001601c80050c9648a2002c0390bd617d473f855f17a220cc3cf86ab0d5e001476e838f09f601ac4738b34804700e42fc802300e103d61a38858804700841808023007217d41198a0b027a03d45a68ab716d62c143558e7f0b2204ae41488270812150a07ac023007217d4905802102562b9c2af80f515b904ae01c85f502562ec45f38b290d5639fc2c882fb0e4620a4093881f0b9e13cc5e2412ba41600e42fa8021025605342af80f51755055e2178250829b1aac73f882910661ddc3cf855f1dba0e3c0ab81f51a7e3d8409385cf164104ae4f18a070e46049c2af85cf142500e601c85db0a6a00e4010812b06022d6a095c039175a1aac5ef85ef17b6008c57082330bb616cc5ee8a171cfe20a441388330eee1e0c3e9879f02562c9409ec30707023e5c1d3813191ee0d12095cf610f0207d409385cf177e15c4540883d13ce05341eb40398c9600e2092c16d0875008e1c582ff00420c9401183491a8e08cc098833d0682167c924403980722bbc0928039144a0084095830116c504ae5f686a90d6a20a43bb812b16623d840fa8eef024e1abc0028021038a36842af82d3179a13ec2888411080211ac127822d006605b41ec412b87023e5c0b791e6824b00e45778021060208cc01c86af00422d8c51281c50256167c27c82c30a6a382c2e9859b032e0494598412b807228943578bb91cfe20a441987770f3e157c76e8bcd071e01ac5988f6103ea055c29e41058cd619a406f40398c9600e207ac40909f60b0c28880d39c1600f60998032807300f401c40819d9a3f4201ec38700420bd201cc13d0bde00e44358aeb16be28840e2803d176a1abc29a8004807b17bc3558e7f1b4220a416982d70eee034c5454039827a17ec01082330072282c07a803d020a2c0c5588b6102562d24313843101fe1a84351866b01ca037c04083450d9614ca040c08101fe18f431385a10d461634350843105f6482c1198021028e17fc16c824f088a0ba40848a5908de44240ad927e85b3177c122c2af0a2104ae391855f024e173c5a841058bf600e407a8233027a0084095838f075e0eb406f8105139607141db8799105639fc16c4105810209140fa824f05a603ec08283b50f2e1e643bb8783105639fc35a8697062e049c0c5815b120e14d458c4245a1c219740df81c505ae27744da8f4f071a027c6d2412b8bf600e409e812b13960714122815705b314d456642459416482c0108249048a0b645668627086203fc35085a10cd6317c07284130ae60e0c23742d98d56368479382d714723b3420483e1040a06a60998014825717ec01c8a0b0a6a04ac0d48a011632071420482d905a60b5c0628a7085b334cc2af8127210e2ea20d4c15713ba1c8c09381a882af39fc41886f70d56482c1198021038a3684169824f00e601fc0ab858302720d120d4c55f0b9e2832095c2330bf607d4122812b14022c645db81c51ec21dec3bf87770ffa20cc3cb86b5077620f434a867314e219dc305412b8d5639fc69f8829104e20c441987770fa61bdc3cf83151ec21a7417c88ed13ba0d140e282d91dba04ac09c8da10a46055c16a81a906cd00f62fd803901ea282c1198021085e19442928251071e))) (q (q (ReplayFast.packedGroup 6 0x1acc41788330dea1e7c8f88b7086f310d41bc8b7287bb08a41ee45058c962aea203c40700e110d62d48070839b3e141d381cc855b0ab44ae4273800a09ca1fbc8730cad0aa62e5850484ef364c13b42738c6609cc35082a924fa065c28842a987f209cc2c691c884e708cc32d85e0848f10141fb84350a79083e705874e82e3078c1548629041e05c4139420f85521bf41c081e30126091c035820f02ce06e438e42a99b26494a107d03b0552083a123c63303c6151c123471d83c6192c10f421b87c61214948871c841b103c10640d381560a7427d821b21ea034a3dac6790f6a18223e5c1fd05f616440ad926f13ce3ba43c247c9937a09744f2442b871a0a9c342842a8877001435943ef87de10ea3e3c44d0766054464b47c59d8614f23e1c6bf1c3606440d588e0860704d418147c19e8e0c6a235c46b00291efe6e889bc847308e415147bd8d42348c29847bba3b61b321f5c30b07d51c7631b85970242121438e43d18d6220bc37a870c81ab10c4179839d221a0f4406a41cb870e072a35dc6ab0d522eba203c595080e3ffa268c6e700660aec20c812087cb2ac40e289ca85b71aec35e9133233e1654119917705b60f9415d433f860e0cfa21fc21f10ba3afa1d2c06b24110e161bf8f9683330e140e5415d89a246e2052c30705d618d421f906112d609b404f83a5014a057207cc1f901f102962d1816b05060f8405281988f730c2c93c434186120d0220ec309045a3a9c87f841c8a37163c28d4411826a10423dac4cf08e23ef2323c6a10d4a191a3d9ce0b0b350d260d286290692151a3d8cafd0bd22bda132c58f04c91ebe18390608c0308cc3004425860e0e9c8304341840a1092181c4170605045e1a081172495134631e84d089bb0c1c26e4505860e17f21f5c50507d51eb6049808f05451eae13480248f4f10c40d285470f4b0ebc035401b814a006a149c6e9080a120c14984a08d6b1b5c32a86b5034a1b340de806a8f4700b4184822d24951e861c0862d1e5e1c0431684050906126a2a3c6d70a8d156e0538d26890f087c0f18fd4852b1a84141816d132909ae2418032806b12143168e8d006a41cc2ad82950d8a05b413584868353081410881a907c11e5606d8f4a88c718b427d83e3090a382c23189948f2713a4779478d8c5a1cf23b7c4fb0edd1306316847f0982126a3c5ce1102e9040e08180828ee704d48fa47718a620c723b7c5792501040e0818ef28edb037c2b991728ed30a5c85e827100651c063b482fc8ccb0a8454945259c9244f2051c62d06fe09b40cc80a901461ba4047856f0b921c04292866508fe188a3b5c1990ea602a42b7476984e217223afc65502bd1d7675a8070861b1b5c35a4281861a0a023acc2330b4d1d5e1d786188eab3b6c72c4753a0c239a40ef474f8b3a174a313c59d0c4d1d2632582c715651d164d482a1136d16ee3548708850316941404519871a1462266d22d0b7508d62d08234874316741d042898d420a221e2c02d078901f6266807c844b04cc11240ef8c963f4205dc1b7017503b607680ee8e8718f490a4741a05213ec2e945b587023e121dec587077904c6183813106e51376116828083af1a8426e85108037006c09a81d6829716d40a54235861208d239fc345028e14f20e5c39d03951cf636c8e8a8e7715bc019850f07891ce6138859a8e6f06fc04b8e1a8e6b15d481f410182020a9a210c65508411cce0db80de88df1a449484339867211bc038472f87d2199a38ac38f2539196639786a684f31c5413c44c384ee130c32c4731850618b493e472f83e614c20a6c3af0299076e7d58f4103b5199e75390268ccb199c33280de8ab712144ca855b0d421b140d3472d9b9a35e40a88c6a8ce719cc143472b8abe2a02394c2c505b9193e31986d70caa4004035864e8e4b10642df405180a2093a37dc6fb17e51c76312861f0cce438a38dc7171dfe1b3a38ac2731d9e036406e86670b021b4a208c411210d1c4e31e8d528e1f15ec0b446ef80d6126a0aec15d0c41068e14181a2890f12f40498283090e00ca04dc09b0dde1c3a388c6ab0d522ed2337d1050cdd1c362538ef51ab91c262c785d48e07198c38147058c66139c05c4099899e026237fc46b0dfd1c0e2ce90bd186e1782380c371036a0dda234c63b04f50906232824080a301442348e6f01051bfe23684a285ef496c17b41a3834600ca37dcb3304ba2a42378ce3f09411b9e2d181a383461b9a374c5a30dcf120c80346e589060fda371c55f17d51b6e2af8bd28da3157c4d846c989aa162a24ec08f012a030c068849c8d731244151861d1bd51ad63148692823b09bc08e46ad8936424c19c42418482304234fc2cb04e512f63108623012a0a0a1c8c4bd08550ce619c83908d2b331c645860719991a362af8a128803096c20a84008d131e4c35946878fda1ffc89c91bd2441114631a84508d0303142658677857e37921efd05123da0f7c259915e8ce31aa43558b4a8cdf203c45f848102da00ca335c0c1210d0f9e0628413238a004c0f1809300ba0f9c2ee82fd245e37aa12fc25f2375055e119815688a30bac11984508cd307d4145466183ea21ca32ec1f50641086e190841521ea086c00a42a58126023c152464987f219222cfc5910b3e3a72328c6d70da1193e30c868e819f030c06782f68c9307d41ae46058b2a) (ReplayFast.packedGroup 6 0x364c553825d0abe2b741459087012e04cc14e82ba81a72b9c36c80050d6e20cc3cf88290ffe2adc14a8207034e2b7456984fb0aea27440e2914b07760e3c16980d2852b2b9c868913e8437105410d8add040f157c57341a78db22adc0d3838f2296079a0d3c6d9156e069c0e281e6834f144c36c8ab70d6e20cc3cf88310fca20a43ff88d30abe0eec8368add05a613ec8688e0b154e0e4c06985630d8a162c1038295034d081e26786bd0d5e233446888d3015e081c577868723860ac2069caa70da6155c4ab863d01a611c40579115147d067e257800513a6067c4e885f70a76270a257c6bf0d820e1c74791571382269c4df837d0ffe204c8dc81e793a2067e7318851033e10c435a80af05e6196c4e685930c7a1b5c31989d30d260ad403589c308ba079a179c4310dae18cc34787a50d9d079e16689c4833f398c4e9863310a20b1c4e686a9000a1acc41488330f3e0bcc4e0863310a21e9c05782d3076a0e3c94e863d0d061a1c0c289ca806b21442af89c709f6382c0cf819501560cec75880350b06434419e868103ce169c0cb866f0cd5067e0cf918f13a5067e60d855f138e054427d885108c6067c70584af1396008c07486ab0d5227144e682350cdd12be4288637040f10540eb85b881d3001435988290ffe02bc2c889a7095e18f4074860f04ae09740e689be81d3270405780051d3a1acc41487ff105e1bd4419879f134e12bc31e876107f2213c425885108e212cc30384ed13a24654833883d1cf247c432180e90336081a276c431253a18cc1d786ee895f16441be860b137e095c2da43db8d4216dc288421f871a02ac1ed84ca80531aa434485d4803300a40498019012a087c317862482630e9c098449586da493223dc61b0e2d119e29f8488889b280c2808a0888930aac36f8fc687bb17a41ee43f18dae4a74734868a87df0a1c88c876287c700146ca40e181c2152400943db8322095c6f043cb90e6152c1bb438385f61adc89183cb1aa90dde5ff85891a850cd63c087751e9a0bec1c684cb018a095c16983631a66056c0df902c85a3112491d8032847f05b4284899482a30f8c6c940d3818a0b4420940bb8922157204cc099166e02ec0698d92817705445f2809901762cda069cbe501322cdc2af83e317a502ee1c089970156157c5e9816f09f615dc758837704d21eca04cc09906ae02ac05d899717ca157c5e980d31d6213ec70586810b06199a04fc6bd071a027c6ef8926829f053c09387810eea1ddc7a687970a2e3f820a7c0ab071a42840c881bf084502ee04c8be5006a1b6a04cc64b15ee05445b48a9501322fbc9128f610ef61ddc3b286f50f2e053c5fc82d71cee20f4143828d076a095c0df8bf7012e0e3c05d863d0cfa16245f240bb8d9e1b4c35e86bf1c36188c05d818e829f192c57b809917de48947b087751e9a2a5436b823f17ee09740a78d611fc108fe21886d706ae1954113c629038f06941c186cd075e13143274099813206145fc4099952a05445b482d7082a192c57b8997048a075c4c881f51ec21dec3b286f5051a39e404b8098837718ec2b9840d0bbd05464cb8300829f2a5412e8af7244a089a07ed08f08ce35a2020c23b1f660102071caaf15ce0b5c51b40418082192c07180fd029e2bac57785f102a1053e0a781518a7601c20a7c5f70bda2bd2097c80307dd03f63d88af081c7010411f864b0dae205c73582b515910106002864b06960cd4198823f048608ec1108fb3089a010436b929d0ca218cc349863d0ac6133c27580e311861d244e68ae309da06ec23d851481c71aa424a8e588083088411d8243047e0d2c3258331066a3ecc2268041109e27344e089d10d52163c72c8e85105e20cc09687f70dea1e7c0248709016619144e480c5134e20f416b9195218a066c0e38569192d0106110823b048608fc1a5864b06620cd47d9844d0d6e20bc41987f70dea1e7c02086cf0c7a038c2dd8af5018a2acc16b8a3a81c7325c6c68d5302a20eec55b40418476090c11f8331066a1afc07e8e39192e37e46c68151029e376c6a8818302ee031468f8f971b86038c61b80411c4103f635b88290fda0d2c11d8243047e1abc198832d066a08b41178fb3089a04ec18185310d4e16342d6920d07f2012400a86bd24fa192c062813306061cc401980af04ee39441ed83f10936128407e87290a7a110c27083fb0cda1ea40978694889b192c5588aeb13961aa40dd86b310621f942268aef0dae1944319869315c2158c26784ae889b1aa43258ab10d6620cc3cf883d018a28e20ddc1bf0f8e0714396844d037632ba2e8cd9d060112e63168382889f0af425c879122a5101e09084068867463c5d28005231e2e943258ac7089e2c4c17d843303ea3552219d18f174a01c43258ac7089e2c4c17d85ab173a1aa42194547a4c21bca282c27104d2364a266c071086b1b647cc4419899a364a090c419024245fa203c6370ba2464417e434d869a072a129c5051246094c1808b3c81ab0d2c06a437984ba451c3c0425384a61b5c40b853c84a72de4129854714c5094e2038b7504a61dfc419874f16f61aa421d4253886a2dcc31c837916ee101c5ba825316120dfc3e6872116f51f367c6826284a710d45b9821304a61e023a7c43516e618e436a8e8c8dfb07d460545478a8e463c5bd454796f2101c5ba86a9000a)) (q (ReplayFast.packedGroup 6 0x3fec7978189002a144403b8309187a1eea0a7c55f09be14ec32586d71e9200e45e3896115be29fc1778b2302162d6417d8bcf038a07f43bc8315071e1dec36781a50ffa18f409bc37d17ad01de4bd8348807300e426f80350a76287c8b0853b006a00e432588750216289c27d8ffb0d820e0438780770812139c7638a2c807300d429d8875081200e451381d7218500e629d80390812192c01a8a1f22c2069c516857b026e364c03b41378af60e3494891c5071202ac2a98f4b031d01de00b89e505f6164427d85a9137a1f243df87cb1dd2157440091f8807300d429d8039145a01dc83a8a1480ef14ec01a806f8abe287a01cc53b006a287c01c847120e6458201cc53b0a6a00d450f80390abe285460c866b024e01ba01cc53b006a28bc89880990c96005c01c8fc1071e289c91090510c7a36444f8807713ca053c3e440778a7600d450f8c1922c101be325801712fe279201cd13101323f0436984f5144d00d60cf8035007201bc5128005081e21c410681d7002e26440fa925d210e1a32037c06f073e01bc1838035033e00e403b813723ae1a3203bc035033e27bc03783070a6a281c35580050d6220cc3cf88290ffe1fb400b8d9513761aac43981f50ea6167c515406f8a6a00d40cf8a070d56079c51288c10fda067c01a89e30a6a281c3558409000a1adc03b88271456164488b854300dd01de0cf803510e20a742318076853b102401a819f0072157c94884851425079e0cf803513c600e420780050abe284c843812722460a720cfc005033e148c0fa88830c96005c70b812707b5067e191819f0a6a28044f486ab10ce1adc41487ff0f061ddc32586d709be005c7a489b513ba3d842a38349071e288c41086cf04ba1d0c510419f89ce10243af86b7105209cc8e28d93053a08a43a2406f802e07d40374039800a14d44ff8e7f105200d450e8039033e285c38280ab136608a414e419f8b2e220a01cc035143a00e450b8863021718c41ec403986a2286c002853513fe1aac35888290ffe00d450e80392442414431e82570c96073400b82a113b500d629a803513fe39fc414882f0dea042c0028a1b06a2192c31f85931aba129c00b8029099e08840cf8a1704520a844d989db06fe04c20cfc4711d95042e01a85350382285c1a885f513fe39fc414852503ea192c00b8229054226cc05189da806b14d429d80350216067c0e0864b03ce20a441788330eee1bd43cf8e3b002e3d8443989dd084a0e7c4da91f113d1067e29d810b006a14d40fa8c0b033e079e35b8e7f0899067e0fa819f006a302c20481a71c79067e0fa84090a76192c01a8017021614d40cf81e71406277c391855f0731079e01a864b033e17d400b882904520a844d481df896e20ba0cfc5f50c96005c4148229073e067c05189aa833f17d43258017105208a40cf81a70da1067e2fa81df05a60dda085ca0b006b14d4002810b140a00d45018fc1140247ec0fa8233033e133c236918717fd067e0858535006a280c3258017000a3f042048a011b2a47144d740358a6a042c3258017140a00143548d5b1aba20a441784710fda1bd425384cf006a10247de8a01135e07f488b410b8a76042c00286ab0d6220bc37a819f0c96005c2af8679099e0d6c41487770a6a1024158831f1b260014358882f0dea20a44ef870d0c6e079a18fc2fb1dc21c8c18f8399824e19ac507435b8a6a14ec50884090cd647140a881270e462782158c40923890a763258016833f042c00286ab0d6220cc3cf882f0dea157c0cf91f106ee0b4c14e886d142226e42049291018a12040d4429d800a1aac35888290216157c0cf864b002e20bc37a88330f3e47c431f8a0f136e102486883830676079a0cfc63d033e18fc60d89ea833f306c4f6410b8a6a3f0420480050d561ac4414864b002e067c511822913720e2408589ed070627820cfc64b002e001435586b1105e1bd44138829033e079c39185430abe049c2c890871419079e00b87ed000a277488b822903ea0d744d4419f9b26042e1bf80e9846604c201ac40f0a6a281431b8fc107a2280a00bc017040e272a00bc01713a600d44e440178d5e079c0028017139a0a744e4819f0c7a196c4e880e90d56271429a89c309aa042a14ec3870561079e0f384bb053a2732158c85105e90a7609683f9034e079e4e3855f1391069e89a84fb210e05f44ca403590a200d4057855f138e065423140359392180c0d381e70c7a00d20f3c9c90daa26fc14e89c1056247b440287ff0f3e204c0f38e8f0a76269c4e185f723e10ac612e8195134d0a76428834c834f069c36a835a834f005c4e68399074e005c4e6882113a227244e9819f0c7a03a435589c521a6100a074c0af0b2200140d386b301d20fe4414882f0ffe1bd43da419f806a272200bc9d3053a02bc2c880050d523a140fa80e903ce005c131863f05a6095c0cf8fbe853b274c05785911cb220a43ff8c1b0c7a182c12b90a3137e0df41c489a6852b16a414a84cb08260844102888d03750a56282821b84ce06ea103cd7d082a096c0eb41a7815e001474e40d395ce069c46980d31d1e118c89f41a7840e2b740d38aef015e00140698e8f147e0e54553825d0b221abc35b920d105207fc3f687ff22720df41ef863d0886123a0d3c21b15ce105400286b710521d8446981d7132207d419d8a3f015e) (q (ReplayFast.packedGroup 6 0x88c01a89dd000a36544d4829103ea0e34002885509be031426585670602278c16982bf13aa0b1435b8727105e0e3c37a87130da50a4e6ea845d0862037a148c00510e500d64f2803510560a1e00286b6806b00d419d89a8806b088c13089d90aea426c16f89d5016a279400288150f3221548f889e3082a00d4148817d08620e92130c55f0169088e01c853c806b105401a8c2083930b240ef41c78c760a4a0d5c5a509b9040e2f8857e81fb034c57e40e7804e0f12028c63b0d71010e89383bc807700ec02182ac808314c418d812720f9006e09e87ae8023006c1118ae700822b8c071801115c217dc55f85f501cd006e081822315ce071c570804115c6038c45c86b7105e1bd441487ed003602bc89c864923f5006e25d838d0cc606ac130820f0882006c2984041839201040028ae88083072476186d50b86038c0208287251e014457385f108162afa028d28f042618e417580fd00a10a1e57085ed23ed07260e48ae70447137c07141df834a39a435a41c981c6072419d8ae0839307243f8882f03be44f457441df832a038a0e4c0e3032a11e41fc8c6503ea038c57481df1cb1071e19d80e381c6040e8c78ae881cf14ec57440e381c62b8c51b88b903922b842f580e7025a396455783f9105220bc3ff86f5020602bc6c9806d016a2b9c12e837d20a218f423884ec8207038c0e48ae101ce2abc51b81030dae19543148f490862071a081cae315c23964419879f105e1bd409683f90bd61aa445988b715ce465405991b91cf220f432284cf194a03cc3e8862d1e5e136c22181030d5907260718ae30d5228dc0e485970c56264439e81f5155e05c457385ef03cf1acc414882f0ec21bd403cce7700f246e20b8c171084107260718ae30d5228dc05780051b26164c35980b5105220cc12e87ff0f3e098c3058ae70c7a3bb431883f1155d039e071839f01cd038e6bf8ae1141609cc6c98d7f15c202bc5738a37000a07240718aaf016a097435b8bff1052158426787ed0ec244e483383f9012e21ba0e4c8b9060106ae33182968343174405740e7816a2b8c3548005183618f41c48a3701ce0724057905706f9039e51b858f0d520014573878d1ce20acc057404783fa164417d825d1ec207b4846877b0eea011c3b287fd1e9a3094143860b0c1e3f8407382bd096606843a6410b86fa358492b40b5829e06a4474810b016a2c041aa8b2b000a192c5508873016a2c040d4864b154207f40ee8a46816b192c550814f035214ec59580b503ce2c9400281aa83cf053c0d4853b165600143258aa11ab2148c59381f50d521f0205ac1a9029e23a405a810b82162c9205ac127029e14ec59580050c962a8443981f5016906a60d48b2b0a76053a0d4cb290c962a840a7800503522c040f3853508122c5c35586b3105220bc3bb86f5063607d40f08b251b2a0d7452340b5829e14d458b86ab0d6620cc3cf83210169079e0028127029e14d458b86ab0d6620cc3cf8207016b2c943258aa11b2a21cc05a8a46835323a4180414f833e35fc0cf8b27029e2cac00286a90d6220a43bb8fb303ea192c55084590635053e0cf8b0d11d2398c40b834f0d7a0b6c29b843d164e053c2168b16833f192c592819f16562c342fc8aa103522c046ca86b7148e20a441788330fda1ddc37a879f03ce2ca4106c87303ea07a61ae85db0ae1079e5868b250c962a840cf8b2b0bf206ae6ca84df148d06a60cf8b2b161a192c59285f915423654523863b06960b9c43981f509ca34a20cfc34f0a6e1f120a7cb2716520f542f88b2b0a762c3208eca970c7e2a6203bc4ab15f9013e29d864b007201dc08e8bc715be2f640a781bf038a2d6436c83870e7a18ec0278435072a3e6c53f877b179e2c8c5eb819f0eca1ff40d4419f8a762b7c0fa81fd052a2f3a0a7c53b023a192c56f814f14fe067c03b8bd9009e1dec3bb87650ffa1e5c41e8b590db210d41c38395179e3e6c5918bd7035316bc0f4404f8a76192c56f8a7f033e10244b08f61062a0c6c59182f9024e0e046c9804f242e16d41cf92110f2607443b98738833f07d40fe81e1179d053e29d8077023a2f643258409029e067c4b0864b067610a45e7802f03ce0e120cfc53b15be18ec2048b2305f60cec8e292910f2610a45e784e1033e07d4659820c833f02ac1c6863b0996357c697414f8c962b7c1c48b5912c21094591814f03ea0d041c6801b07820cd20a7c9611ec21ddc3cb92910776120c16981a90189047608e83890abe047411180770a762d743258ae9033e102431d91c501564a441c68f4b055603640d781ab0a32049c0a787770f2e0eec16980c505460e1410283590da5053e3258ae90f020e14595411d80ee14ec3258d9f053a157c0cf814f0812013c8b2915b0702364c2da811d1f2d0a7636c853b0c96367c03b855f072a053a111c53b0c96367c2af8222852b103c2e085bd0d82440c0eb4223837e01dc0cfc5350a762ecc279897b0c96067c1c68389067642848168b5d17c2049c286813303ce2cac17d8781066a1dfc11182af041b482c04c41e782ce0a520cfc53b081225ec0a783811b261dcc1d387a10e02118427e85a30dc9063e0e08d92829f14ec5f5814f040e3cda0a7c53b16560bec5448535176613cc0fe851f0132053c3818be8829f07f42a040778a761b5c0a7897b0c6610243828fbb09ce) (ReplayFast.packedGroup 6 0x25c42b2854f0142160467c8cff0a5e179c62b8cfc815b02f436a8195015a1c6c30d8ba1187606744b840ad81ce02f407286d5015a0004043808b0d8605fc0bd80030a6e340405f8dfb1a2e16140878d13066633c2073c0bd01ca039c29b80be81cf1b048aa8085010e022c6fd8ba124da06d430983fd0f1605b4689832b2132382c2fe866c81cb1b540c091a2817b06540568001011a022c05e80e7020206040be8179036a14dc937851101f225c424b8d8b1a9a03946eb410181ce065436a8089011a022c6dd871b059212e40468089011636ec0ca80e71d9e07c40f78c371b66194c19386d5011202340978dc90b9a372a073c195017a1b543258089011a022c61d80e71b76371c38d869f0c2a31340d281e3030e12946d78dab1b820ecc43d889f03fa358c48640e7987637ec0ca80bd0daa02b4000808d011606040be8179036e1c2c36186151a9a375c29b851101f2125c6c580e59c62162408740bd810e02341a78d24812b192c44f407d812a01f405e80dd8abe257a05ec64b0abe02f2064c98d186102f64578089011602f44728c3103da1e143c381f51dae1ff43c08127070e214c190895920b6254a05ec6dd072901f61aa864b11ae01f447c8c310f0e1d94043808b086a26246128389112901f636c837b07360c6439a816f244e250c38783750d9e10e403e861b05c9027e3068e8a812b0d544bc405b87c6001402d864b0d6e20a441788330fda1ffc37a879f0abe02548f880d30dae3d24218809f2002077a04fc64b015e0a5c89c83f9013e11c4828922104fe18f438a83b4813f18cc93e8ffb0c9613b4932863d06fa2a7a04ac05b0abe0204325827d0d5e2284556815108c62a6c057829704ba44e40ff83df20a2110c238880f0a79020e316849b0946029c04a4081800a1adc60d864b0c7a00146ca88290fda1ffc357832301fa20bc37a8d530f1a02bc901829680b7192c1f1801080b3005c3c0829080af0ab4008405381561bc48e2405189f201448698e0b0d023a9c337405189be14d41c4805122b61e5431d80ab093e04fc8e2405180a2014c02b84df0a6a13e406d90a10536104c0628133055e05d4202836f08dd015e26f853500a6042431d80ab2142143c3784053a142143c8e24051871a0e2486c404d8c6a3fe2025cf73054d007e019856f1b0d007629a801f003a0cec02c801909f244ec753872f1ca24a4200fc01d042208cc27c805921660074753913b071a18ec740801f028e1ee41a28285028e18ec02c813301ce0494028401f871a18ec02c84731f5a1eb43429106803b14d431d84f9003a14441c682a5003e016400e801909f2013414f82a700ae43fc2b682330095013605584f9003a0e34152801f00b20064040913b0d860afc6f2804d04661794296805a809b1764072809f0209012e0a383eb092a0d1200fc4f9003a484400c833b00b244ec2d390ff0995007631d833b00b200641c684f9054a020c025801d003e014c153827b1e0e169c026836500b710dc1a282e902790136025801d00320cec1c6805304f60a9c0408267009a016c04182a505ba02c429c833880970cec02c801909f244ec05e804b03d61d62025c0bd00b244ec1c6804b0a1e0cec00c80c901ba169c22880592276006419d85a7086e0e3415280330232040427c849b0a5221a2080c391049d03760648059227602f428785a1203103260418059068a0e347ec82dc817b0164348850f2521020e2878135252202ac0a3833b00320e3427c8081054e19dc78382a904d2394202ec24f065a095202cc019060e0c2418580bd00ba18ec93e805900660fb4948405d817a01741858309060e1a8c00c84f90c7649f402c80330a060a6c2408082817b02f4184830b0192023c32040c9861202f418382ff00320e3429a850f08d218ec8e692110b06441c10b87ac817b0c24183801900b1017600c83070612017402cc38d09f218ec054814500b209ea02ec38d1d021af41c6805d0b061eb41e790d880bb484435e805d07920c2429a86df06160c1c00c838d09f2060c1518de501ba355c2ef405d80ba1af41838019071a02f49088183019203640a481af078608e41a140c983a2404c064825a817b0c1c00c84f90d0101761858309060e00641c684f9079a43640198681017a0c2429a8249065e0c2c27c858707da14cc22482130671006602e86a306120c2c00c862f012a18940498033017b10149484095812a09aa00cc0190c5e016c02c80530a6a1284251847f0855006627c81450031020e1858307017a48dc0ba401980ba0c24185838d0c5e006415280648097012c080808280330174351864b02ca367400c416580ba0c2418581c70065017621282db0712096489d85a50c5e13e4288805d0462014627c8511071a02ac91890a100ca05947a5901300a2127a16dc38904b218bc1c684f9054a0b6c18e90a1018a059480942db84b213e40a24259a27604cc12c850f05ce168c2d2862f071a0b6c02c80530102187481a42dba1b200ca12cc38d09f2096409a831c84b70f0c151406b84b610c422e806b1baa186416d42ef8f56364a16dc6d7211d0ace3258ace8563192c07e42ad8f0202d205dc4fb0176421a155c409210e013a14ecf6101690a5e0578005222d08f60b586e9047a0a0c31685c90d8e188214ac2290f2e204c8f84291a31e00d64f2864b002e))))) (q (q (q (ReplayFast.packedGroup 6 0x5c44c840018c96002c00080030ec2001c043808b10ee419c468887700fa016c06488bc80170004001806b0c9600441a987668003192c01680030f0601ac04280890116226c1b182f9000202542cb89911a461a9c105853080030224045878306c20d8c34b869b000601f4002806b1d0a1fb42d6801d115609f441787f7001a002c0008a0b04020c9c3a3874b1e2e1ea438385d7083e0fea016c0030f061d8403580070112021c045864b10ee226c833836111a20e3c0d240038f061d84035808701160c446188003005a21e461280d50b2e02f44c8402d800601ac03e86af0032030403587831862069c13088e48007027403e831100d6021c045862d000600b420b8415090e1c7424880051a3100b63bb800303ea0c6c0938085013e027428886a1040e01ac016862d08fe130430f402d805a1c742da402d870201ac3168007076202142ad8773020e06b409e9276800701ac31680070762000c8ab8135014e1f0c1814003810a1ddc04f806b000600c4017877080070214003807d013a1e0c61887d50ec21fb4035860301120234043808b014a1a6c34e802d04e214c401e8321002a0fe40028067017e000c18985b11a1233dc44489530c360db4833854d1a1a113c68340bf810a01ac0168271002a022404680bf092235041898dae807b0214035802d04e200f2016c69b01ba0214016803c81bb1a6c04280dd01ca1244016801481cb02340458df30626353206ec087011634141898002805b01f4002806b010a00b414085a5046a1da411083270c7a00a2052c06b010a02940d58530814b1ddc03e8317024e021403586af0a2210240528271006602fc1f5853c817f0214035827102d600ca052c777062e049c288808500d602941b483810479029603580850112023404584911b76401c0b58282813f1a9417c8317024e48440a2856e813b001c419879f0eee01ac042826d0dd21dac035800703ea0c6c18a812705f241841c78141076d025632580d480d701ac03e8005012a353c82d409580d601f404a899b00b6137c447409592de01f4002806b0c9602bc6ca888f00fa001403583cb000d01ae046808b0c96039c41487830ffe0254193806b074e0272035c095064e039c41487ff0f06192c046808b00d6027604f80a480d7027404a832701ce20a43ff876100fa001c043808b00d6419c131833b111d01ae035808d0116266c04fc5930c1d01ae328806b016214aa04ec095064e039c41487ff0f06192c03e808d0116260406a82630b260e9c4c283a30c21025607388290ffe1f543c1864b01120234045809f1302035418383a705e218f4307809d0da61a6404a8952813f027c05f8307234202146c982ef0f7902fe03e8005011a022c05f91a1206616ac10c820918be38cc1608cfa817f0ee403e830b000a0214046808b017e0cb42d582bb18220fb471940bf80fa00140458e26813f01f4002808b074e0eb404f91a11bca0cac713409f8b2a02142178990813b039c41487ff011a022c27d833d234216343078980812b158c2a6400780fa0a1c04a88290f06027404f80bf0c961e0c0ee80dd0f0601f402d800681bb261c06acc35117902fe03e86af073e23d461882b0813f027c41487ff0ec217444c3899b017e0cec44940bf811a021c045860f0516164c0fa85ab064d027e04f88f5010a035205ec8790ec2021c0458668813f192c4148783186201f435780fd10521e0c61886df013d02b6043808b0515027603e8095013a016c04a834b012a20a43c1809d000e02140cc40a5815e30c447840078b520224043808b073e21e4618887702860d1c19480070e3a344c0be8db6813b192c41480a5013a068441480a50f0630c405685d111e102b6042837b05e902763ff807d0116098c178809d064d02963c1864b117a30c41cf88ec812b02540528919017a21ec03e8005010e022c6ca890d015a20a43b0828b03ea16ac193826318162452056c0ad060e01f400286b30d561aa44808605064d02b605e887b11ba192c05640bd817e20a43ff8783071a029448c807d010a192c05e8307084a16d448a87cd04d2416c193890d0f7a468205fc07d000a1acc355801d1201029603e80dd01ca1bf4486805b10f6192c37e890d00fa02140528601017d039648a80e710521e0c3ff905b01ee243206ec07d01ba245400280e5121a039c414878301ef106432580bc81cf0a1c03e40e5a22e424482d40dd8112022c325889f03da115c46e40c9870240ea05fc3270eaa02f644f8c3111b9028636a906280fb02844bc80dd014201f486888f880fb01f4050891d0c96235c05e88950112022c61880c903da1e0c09381f50f2e15c205ec0a112f20374050807d123a022404680870116192c46b80bd11f230c40f6878703ea07f43b287fd1312419c4d18c0b0ad6425c4ce40bd84fa0542050c07d0a4e0282056c89f0112022c06481ed03fa049c0fa8321121902860ca86d5017a455405680a11bf62e8493680e5075e02fa072c61b0e3502fe04280df0112022c1b48db70aa203dc07d833306620f1a050c0ad017a065436a80a101ca30ec05f808b011236e41b48613034a185c0c3848d094a369c6de8db50766162448440bf86d230f405f40e5815a065405e80a106d21b2c14486d5017f124c24886c303121442050d1550daa02240438c370e36187430d8c3b037a) (ReplayFast.packedGroup 6 0x264143800510521fb43ff80a50b662eea052d18f01320a1c4148777015a2d2c3258acf013e029458d80b19ec21e040fa8081824e0202052c09f231e026414388330f3e00140568b4b0c962b3c18386610ea5027e15980a5177a027c5da8a730252026436a80a5177a027c5da8a730252205c04c40a59cc6027c5da8a7300b6026204fca73013e29cc73180a4813f026404f82b2815b0d540568bb501320cec539809f01ea2b3a056c09900b60e2453940a5928a02941a68b4a814b2ef45d782d70a76280c12980470bee028e1038bb4813f09f44a2828710521ddc2ff81f51ec22c6c0418d92813b00445f48a8907de02d2038c75100e1021e442805b12cd020e0fa807d0ec609f404182570516025c0f185971b3a086404382bb0b0609d422586a704f2047c1d39276810f18ac04380898d220fa42504087805e367418384d081073f942cb862b1b3a082410c85b90bba0c2c1b3407d9dae4372000c0011e2101d600086e080e3000438c406b803a14f2026c63302e50086010804d040e013c038404d80d60134776875c80d701344ad8300809b0134325806b00e201d431984e7000a01f44588aad15ae0b1c56c84311cb220a4419879f03be02bc343863d02bd01f600284e70a6a3eec03e8b51163e2ea45df8e7f010e20cc169879f235600e203ec63309ce3eb402d82c70dae1b0c7dd8705000a020c043829900f9021e31986d7061a39342449123024e4842041c05b09be291203ac64b010a00145ab864b15ba0e0c590406b809a192c0c28add164210cc17d8fc117a200143548eeb0d66049c41487770cba3d82026c08306fe0134041806b056e10ca035c08306fe01c4035895b00e9020e325808300e2021436b875f074e045494e86510cbe02c430c82b4810b001403740839e42063c219406f95ba29f46ca8bcc80d70dfc7c28267022a0c1c1d386d70c6a4a74328865f1ae20b8c16c402180420cec010806b00e20e24037808316a202141bf895500e9021658f82fb003a2ea473f87231052049c3bb831503ea0202041c0710bea01bc43981f50d6e20bc37a840906b901d67c28307070a09a413380748103087c37c857080d701ac0278b8680eb485c0b581ba804301ac010808100ea2e1c0c7806b16b202040378bcf14fe07f416b8083039a095c73b8bc70eca1e6c8d5800c810729fc31e83dd0132198c6c940758042020403780830252021c044863d00ea2d44002808480eb078418383a724ee16d462682cb0d4e417408f80748113045418383a70d9e1af435f8f97011a07840b1811b24ed021e0028b3f05ae0ddc5be408585ae021415c4083804202040378a65010629dc00281e1043208240fa80890d6620a43bb831b024e220420780148107008452a8081010e0e9c18385f514ca0224359882f0dea01bc43981f514ea027453c812d07f2364c0d5896902d6020c04f81c51361027e31e86d30ac619d428a40838cf2133c041409d9416364a044c6ab0d5229b453c86271b25021e2fa837714e90206035806f010202240438a7f179e2c8c5ac81fd05f60b5c1f78cb3012b2f5c5058098811301ac0378081010e0224046c12916a20b5c0028b5106ee2efa044ca77148a0224045c2a1141629e2044c5f514f6164429a8a6d0d6e1aac095408783c207d40438a7f16462d6416b83ef03822f5a043c1f50112021c522408981122bfc16b800506ee02d2044c1f5010f3d843bf8833050d0206035806f170e01c45328b3f16160b5c04081f507de2e0c00281e7010b0ddc0754081807a01c2010c06f00d6133421a802112aa0c02010c081004222046ca89608103306c31e834b046e020453f8b2303fa0bec7b08cb30ef602643fe8d7b026d02062fa88731b2a07d4522815700fb0a8453c406f80d6192c56f806f071228d421a808115ad01be325806b15be2af403e8aad00de0b5c51a807d010a192c15b8ad7010e2b6472c85e30259021e03e864b056e2b5c9058a0b015e1adc41487ed22720fe421440858c960adc56b81f51ce22b64505865680fb192c2fa85ef15ae3f0456c406f80d6192c55e8adf00de1aac3548acb15b203c407f8ad70c7a2e7c6a9406f8002192c0358adf0d6620cc3cf81d9057212b455688ad07760ed4079819b057a162474a406b8a76019e1038070808f13540e2881a807b0484200899080670fb41fa85e6806314f403f846a805b12fc39940198ce60de200bc001008d0036006806f1429003600690d1006900360068a270c96005c84081270f021dd47a6864b002e10540d38223145a22fc00e815b13ce26f2006c64b002e4344148876f09f621d4705870f001a41cc4ab86ed245e120451687cb006626f41c6863b0156073c025400d8aea088a005c127043d001e6b5927c800301f4000800390520a1a000c64b000e07d40018001014601aa000c00300021e0c03e843b0d56002c618801d11c5002e03580191155001e0038003084a01aa003c00100fa002c21d40038c9600b400180010f061d84035807d001a001c43b8893111230c42fa8e5910f21acc19386ab0b3a3c1c43f4007800e021c045906711a207f44c2400d8ec20032016c76100d6165c4c881f50c96003605680010eee01f473d887680171e0c3bb808901161a5c1b183151135000e00180010f0601ac00584570129002e03e8e5904e60c9a001c06b0b2e)) (q (ReplayFast.packedGroup 6 0xa1c419879f10621bdc41487ff0812110c2af802107be421c01c8127038a46ac8a58159007603b4014407994b619c452e8a5914ae297c2c78e9d241a157c6ae91ef094d01b614388271052016c388806d16be2ac45b085930a86364c581406d80b61c4414388330f3e20bc37a8827105201e403680e523e22fb2036c59300da03f42a18395166101e602d828710661e7c41786f500ef2fc48f88bdc80df192c0608077023a18fc05f8b6d052a2fca003c4090a6a024406180d12052001c2c0910d03a1001e047800680bf07e40a540598a6a0d2c02c90870a221a84352807f0496090c0628d932462130c32c40598c9614d4039828710621bdc4148777000a110c093824300f201f4098805900de11b4232805e80f3090c125807900fb1b040c486fe80f3049c325853500e60a1c41886f710521ddc002813100ae01640ac81c50386031438b806f08da38646fe8e471c6e075413f81db1e361d6a038c55f00ad01be8db805680bf39b470c8e651ce6048c6fe40418abe118c010403d9d8203ba012c55f0043463c012803d030a008414388330f3e20a43ff8783086203d45a884df14ee25543258ad700be1b5c319915703be2c7c5e5825d0b263f846b0860a80430084012805f0be600f426f864b01ea010452a8d9515590106012803d09be061432580eb00be008401286a90be61acc419879f007a137c0c28d9511020104030c43103bd017e01e802509be192c010805f0bf209cc53c8d9515b1017e01e802509be061432580f515ae2d4453b8bc9050e20844148833071e0e9c3bb87830f3e0ed49318b1e807f168c3d9403d807a0cec01f803d004a017c14388290ffe1fb4002864b015e01e42cc8ad6807f00f401280f500be0a1c41487ff0fda001400e803f16a22d545a386ab0b3d00fe012806f007a017c14388330f3e20bc37a88290eee1fb4002803f004a01bc01e801d00420e34143882f0fee00140388ba900c22f241c180e9163d01c6012803d050e20cc3cf882f0dea20a43bb87ed000a0832037c02500be00f400e8021050e20a43ff800517aa2f345d58ee30b8a47ea01fc20d1795002e7b0878103ea002a01ec05f00de01c401e803f008329ec012828710521fb40028a7722720fe42c88777104e3b846c98a450f021c7c09386ab183e03c201fc02501ea023201ec07100de009407a828710521ddc0738021007a00fc10c807d05ae2414020407d807a08644408040807f00941438829105e1bd4002867f1ed6136453a87770ec20a3418d803f013501c603881f5007a009432580ea80f30a5c56b407180e201bc01280f500be0a1c41487610c962ab40578a3509922a7a038c06f004a03d414388330f3e20a43b08381060e192c55680c9146901be037864b15b901be02f8025050e20a43bb8005062201bc6c98b21084e00f202fc0250c9601e402f80850c96017c56e80f516ae0094143842510522c843bb80b080bf01f401280790c96008402f80eb0c96009400880d71ed5017e0128071010603d46ca805f14aa109457f82a114162d4a02fc02500e2020c6ca807d01ea0354440808107020c1c0d58f97242e05ac3b8841700be1dca040c02501162912038c07d004a01e432580f516a22b5c0108071163e020453b82d71ed62efa038c0f516a200941ab842500e229da041c083004901f6012807d010717ec010407d83ea009403c80f5010601f44398b5080fb009403c8873050e01f441487630f321ddc7b08315163e0be41c0842514ee032673b90a72109020e0fa802500f2192c07a8ad7155a22c47388ad90b3a18b4143882f0106081410881c70649020e37a8ad702ba28d203cc64b01ea009419d8079155a2954041803c80f300f40128079050e20a43bb864b15ba18ac2cb80c91b3a03ca03cc0250c56165c0648d9d00f200f40fa82090a620a1c41490210d4d01e619d864b146a0a1c0028829105e1d8437a80e700f103d605e802481e707d4020c2090081039e0fa803c812b0e04183813d06e225a4137816701bd00960108443004a01ac53f4025804202547908bd9072a2f1c26a86d916b2192c35e8adf12c20b5c0738bcf048a10540eb90c523c2206c2df8813071e06fc0fa87610eee307401240e78bee147490d40958c962b7c0108b2305f602545ec86d7030a137c3198bcf14fe1cf40fe8b591ec21dec3ba87770fe21ff47a6879723b20264073810b17ad02563258adf16460bec01080f3179e17dc07a8a7f07122d6404081f5196644b404a408181020cd207ac02101e62f3c2fb8bc70c962b7c59182fb052a47945ac878d17ad03ce5e38b230c962b7c01089610676091420a8637086a075c53f85bf16b207d4862822b1ec103c65d4805b14d901c6010828710661e7c41786f5000a39e48dc883d210a431425684d9057a066c1cb894d00e103ae51a805b15ad039e1d0862d1fe6072441040e597b6016c54140dd811210a206ac287105220cc3cf882f0dea1ddc3f681e8804b0e040c9818d2316025c0b59067051a095c0fa8025080d032610c872480bf05e40bb88e100bd03065fa80fd1676486413240bf97c202d428d8010817b10d4143882f0dea306c31e839d000a0e1c05e86d907120d2c17a8e6707a6021c169867b0abe256a05ec38720520bd2056cb31165a44c459740a5853a0042051c57b0ca1027e051809f231e) (ReplayFast.packedGroup 6 0x49c00e828710521ddc3258d9300ae009409a812709f2081c45f880f0cde05fc23882c31ff6014a030c41d063a0c1c0d1405f8d5e016202dc28710521ddc3258d93004a0292029c003050e20a43ff80050c9602b489180d3015e44c45754017850e20a43bb864b0d5e005a027c0bd050e20cc3cf882f0dea00140018a8d00ee2d82025cd931491010e0a680a301bd00ee48383b702b606fc01d403f8f120082014c0c50c7641641bf84cb04d200a48e281090d0a014a014c405005100f60b3816b01560e3431d84130096086a011c64b0029000e00186af0045000e05e805b000500ae16a83be80071abc01f802b016a157c010804f00061abc325803f016a0a1c2af802109f628c4527882f0dea20a43bb87ed000a2934003804300ce049c705853d02060c5c337821d149500ae143882f0dea20a43bb87ed000a192c001803f0d5e00ac01e802109f6017c00380670086049c4b6912309aa02bc33c8e0b0c7e28ec29e82c30cdd010e27d9029210e48440a283f90b06010c2d6405f8d5e013e00382310a7900f62af802b850e20a43bb87ed104e0014325803f0022015c05282a1024e2a0c5058a85009e16441fc8543183e1aac537400380be001400187ed007a40a4047802b0c66384c02d83f92272224201ec43100be001400187ed007e16a4003805b007a067c52691390abe0fe40398020807b017c001805b0c6609cc21886d70c960a1c41380050fda16a403083f900da01cc01e8e87052501ce7fd84fb210e1c3c0c483a480db19940574061a2723da200bc01700ad017e01f86d70caa10c4113405d850e20cc3cf8060807f16a46c9805d010e001435780070c96038c43981f5035614f427c803f1e0d01762af90d10041005e0718d93016a0bec093853f002e001405e8287210e20a41fc87ed0eee1e0c7b0804f15022f745ad89e724ae0e4c0888160809f07f489c8a84807320cc3cf88290ec2364c5408b5b17be115441e85610e6e419a00bcd93016a038c4ba8be91512005c01bcf3700b2013c5b2864b15e214fc8698575117e2f84599815b00720e3c3288bf5003a2a44006803723e500e601c835e80b3001c29e404f800e0b7c29e40438b1a0cf201dc0bb031500de5f08021006e00e60e28a26806f00dc3258af0806f1e743f287970f062f84599827d05f613ec00380670d92158c376895702b61bec1b140318142008a014c4170e75008e003806a8037157c5d64019a45e010a00ac55f0021001e00d85350812001c011828710521e0c3bb801924fa192c008802900ae029405a812703ea421c2889211043e1a843528e13014e005411681f304ee3bfc06c805f068900a61838d930156434406e40198abe0064010401b80460a1c41487770812001c93e853b005213a427081a7006e00841a0801b0abe192c204853500ae029409381f5002a00c405480b6806f00a427084e90812001c93e80950c9610240d38021000e49f418080230052139c274828710521ddc03881270a2211b435084ff05ee157c05281f5049e08b418180648053192c29a8409000e49f418091c5093611fc3c98095006e02e424180291416025c0e08023050e20a43bb8761104e00e400886bb00ae029407280b51dc2049c0fa871f002a16342c7822d15022d6c32c825708f6419c0af8bde807310247648024806f001c20640298d4a12a42c14023809e006600384090f2649f429a908709f61044387805f0eda08bc1d683450d460c242c183ff0902118411240078c9614ec35e86370c7618b431980070052049c01c800d20520c0401d84430032290400880af01fa2ae42c881c5107a1e5c1ca87ff060a2aa40d9860b013218f411981970bc100668148301001a364c27d812700921e043bb879700322fec5f48a9723e62db200cc1270f021df437b877b0ffa1d9417d853f00322a645f58b6f04ba396c0e28c2507be00dc0ac4019824e1e043bb87970efa1bdc00c8a611512192c0e28edd235605640aa838f05a601cc09c802300ba1114119824e803316443c0877b0eca0bec0fe801923c9012659d80b5160e294416b81fd08ea46aa01dcaf115222fd45f08b6505ae07146998395166500e629d80070c6e3cdc003862d0a760084325863b0d7a18cc371855f151200444bd839503fa0c0404e82d716b900a615580078c6e18cc2048005050e20bc37a80290466001c01c805b0076421c28880210d42157c2f08bdf08ee2d6a01cc63b0c5a1af43258029050e209c4148637081214d401c803d0076421a01ec0210abe0e540088a8114de02d42c885ce807700ec31b863b0c6600a400382332416143401e82c30092093c0678303032e0c92024c62d0812016201dc029046614d431d86370c9610243d18647087e1444128824d0482045a003c301019a001a01cc891151a0c045428233050e20cc3cf88310dee00143258a5d07ee157c0fa8021210e26e409381c5235613bc0ac40298c7618b4002864b0c6e00e405e8028807318b4002863b0d7a18cc31b853b0c96102429a80bd00d900a601480af15262a341508d93149900a622185350c6e18ec3168633050e20bc37a8079104e20a43ff86c1081200a404f8a8b14761aac2c88543088e292a014c287104e20a420486a90b2600a45478a3904c6150c12b85b5149100a60148011150e0a843e680b48053164c906812d0092))) (q (q (ReplayFast.packedGroup 6 0xdd40b3878f05c2073c174802d0da6131c03d8012805b00b42628012807b1094002401f899602241f04003801e000c01e801e8013012c004800080b7116c033404d89aa019a021c5f700cd00862408020808305bc010403d8a0e008201dc091007900a60038028805b0244016403589fa091a008c03504fa004401d8040806b03f400280350c7e012c008855f00b6008201ac27d008e001407e80110086157c01a80208087004421a8043000e00040338d4b23d900d6002827d0062008c07e8035008613ec26b804b05860134010855f01c5016e27d82c3009b13ec0038e0b0cde14f2021c00700ce09142fb80008047398c02180211e42098436b804d000a081c000805b0046010c010805d0abe009a011c04300460082026d0010969010e16790290086031c30c86d72052010c06384310099010e16784310085005632580050002009400a803b00bb07f47b0877b0eea1ff47a682fb0215016e36b82eb00b60ad4033405b803a470a01bc16d004100060008036809300040244053800201ba028c0010181013e000811c801b0004006404b80020262023c0010609011600092188077000446c40398002269201ac001157100c60008aa88057000454c402780022a22012c001112d006e0008bea80330004528401780022cea00ac00111f5002e0008a40801317b403340058002002c5b680090009002e00086d9070e2fa40048b390c9602bc21a8e8f1ff600dc54b8bfb03fa3d843bd855f0dea001c010806708a6135424c8678801300048688e88800b00140008be9030a2fec003833b048a019c54b82d7008e0032002c0011672192c057803717d200142af838f0042001c00486d717f6114c14a8a9700a214f2004c007066d00160008be90c9602bc02c80010abe008400688bf038a108a001c559004100060008025080a105c103800700ce02f40018009001609f46c980050abe00848148583067a163400a8b031eda2cc43198207000640a400380670aea15ec2bc82c716321864596805b0599005600a800b040e000c0038287000a157c0108025082e10148148583067a163427d80670012158c41387d310521ffc3c1864b04ba183c238855d05a2056c161905f06c62bac34e880f0a422b32002c015000e0a1c41480bd040e000c005800104fa364c3c18777000a192c4b38011033e015c4f382fb024e00e400b8633058e00840138bda801702f41038003000e0014325800b16b6004454083830062053a005c207050e20a43c18777017a192c001801900362ac40058a58803700640038067002a081c0018001004a101420b8287105e1fdc41487830eee0014325801b111628e444385831ec20bec891825f008a00ac31982c715161aa42c9897d09e2044c35385a703a6080c3a38f1700ea257420d85d68057081c0018019000e0014033864b003628e489181270012158c14388330f3e20c43f288290f062a3c2af86c906ee00841d9803a8037001c03380090ac602f41038003050e20c43f280050c960e0c26f80d307ca1b2200cc001040e02f4001804b071a436400a80090ac600942028417040e001c14388310fca20bc37a8067000600c426f8b3102061b2459681bf00a61d040cb90a0802b001c0048015004215d42584015840e000400180188013081c00180010012008400a80198abe2f7200ac001003200746c9820700060024010802b050e20a43c180050c96006c2af80150aaa2f6c17d89e7004f15144be401b80320074004802700410066004801b004100260048001004a105c103828710521e0c325800309f63064376801902b63a9c340838b1832081c003828710661e7c05e80030d5e013c02e80351606053c76e838f0ca1017627d855708fa40a40b4804f0c32009420b84050b060cf42c68c1900020064753868108e21bb40ad828710521ffc02e80bd040e000c000828710661e7c41487830eee192c5b080af17ba2a345118f6120be09fc8d5405d8c12016e31e82f2809f001c0159137004a105c20290290b060cf42c68c1909f6000400c8ea70d0208b42ab8471040e0a1c41487ff0c9a013c304833300d100ae0128417005613ec1618018805702f410380030002001c14388330f3e20bc37a88290f061d8400280670042006c00e8d9300b6314c011855f0aaa013c5ad896317be2a0422f802b03f6279c12e883d1c1a419a00dc009040e000c00d4053840e000c00085550062364a007d22f00410026289805e8003000428580248003001c357806b083a00942028417040e192c42e800f00c2160c107823f0d4e00842c68009021a00942028417040e001c14388330f3e20bc37a88290eee209c0028067017a192c001859b004e157c0528b5b0022258c5ef81a900ae2f6c02281f7016639e484282fb0d52134c26c83930fae13dc0004027840e000c3954009804a105c3258207083a21740078061017a000c013805314b20024801830d034a11fc3ab4053804a105c3258207083a2174007805c804f105c325820710ba003c0038417080a160c05e86af0b36009a004c4170c96081c42e800f000e10142c1862d000a02f4357848b092e13ac27180950012009e61b8ecf0e7d00260048622801f18b41038005017a000c0498027011e222c7d684bd00130024007402580be007460f84f9026a04cc012862d24fa0182012c05f183e) (ReplayFast.packedGroup 4 0x10c00683f90022002c0128027009a000c00c80170f6e1f84409805b0cf2382c90885830d4e16342d687f30abe1dfc3c081530b16158c01f800f009e15b402540178fda11e489c804b000a484410740118c96007400b8003002200c200bc001002614d402181fd0452204c0018001002614d402184f90a220fe400e8215001a02d4024804d05d9004e00e800109f200e400983eb0a6a144432583f901fa0114705806500060b0c00b80090429004e00d855f02b600740158039000213e432580fd008a1fbc3c28003006e382c908801707e6279c002401180160d5c008400387023e5c0018d930b6a09c42e5816b060e1dc400983a702620cfc121823b0605004e27c8e0a8007000c31d80ab002602440b5836d06d6007a009c3810156064414d863b00060eac1d4839b00264364014813301be079403140138536000c1cd915a8007004c001828f0f1e00a2001c01304d2099c3c7803d0c0618ec05580c5000600ec020802d0afa00bc1624041815618ec134878f07020a6c02a836f01120bf2017c54900c6127c01784668077031400182670f1e00f4301803b005a03840d880cb0dd500b601683e680770a6c01d853c805b099c3c780230da6171c00380da800718ec13482670f1e0e040208373053606e4187806301c2000a009c4130702)) (q (ReplayFast.packedGroup 2 0x4640087ff1dae204c0088056802f001c09a8127032e08cc2e98017006a20040108ed700e1005609d8014802f001c09a81970ba600d41eb803280270004002859100960024769805300a2009c008c04d0cf1003e007834b0a6a0e1c423849d0395003e287800b8a6e008c009801d000213e429a85110c96) (q (ReplayFast.packedGroup 1 0x4d40998003003a13e401180010dce18b488383f28003008c003800d0002049c0028591002a005c025800900a60144008860b008e01243c0822b0025) (ReplayFast.packedGroup 0 0x463c02c82070c9614dc003800f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31401 : (runProg 6 (evenMask 217) (s31401,get4 s31401 0) p31401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h76 h78 h84 h91 h102 h106 h108 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31401 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3805,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z885 u20 20),(R Z4870 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u106 Z1740 106),Z6715,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2692 u20 20),Z7571,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u84 Z186 84),Z4224,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1079,(R Z5292 u112 112),Z1079,Z1079⟩,⟨(R u102 Z1902 102),(R Z6819 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z2912⟩,⟨⟨(R u71 Z366 71),Z4435,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1268 121),(R Z5514 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2121 121),Z6934,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3355⟩,⟨⟨(R u78 Z686 78),Z4679,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5682,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R Z2449 u112 112),Z7219,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3837,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,(R Z4889 u76 76),Z917,Z917⟩,⟨Z1779,Z6743,Z1779,Z1779⟩,⟨(R Z2767 u125 125),(R Z7641 u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4264,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1125,(R Z5333 u112 112),Z1125,Z1125⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6842 u28 28),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z430 65),Z4478,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1328,Z5563,Z1328,Z1328⟩,⟨(R Z2210 u44 44),Z6991,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3415⟩,⟨⟨(R u7 Z719 7),Z4722,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1589 127),Z5702,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u121 Z2548 121),Z7273,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3919,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1002 84),Z5206,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1817,Z6766,Z1817,Z1817⟩,⟨Z2828,(R Z7716 u116 116),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z317 7),Z4295,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z5357,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),Z6868,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3208 126)⟩,⟨⟨Z515,Z4602,Z515,Z515⟩,⟨(R (R u91 Z1391 91) u123 123),Z5592,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u46 Z2299 46),Z7062,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3469⟩,⟨⟨Z775,(R Z4786 u76 76),Z775,Z775⟩,⟨Z1639,(R Z5818 u112 112),Z1639,Z1639⟩,⟨(R (R Z2612 u116 116) u122 122),Z7347,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3663⟩⟩,⟨⟨⟨Z88,(R (R Z4022 u76 76) u112 112),Z88,Z88⟩,⟨Z1044,Z5245,Z1044,Z1044⟩,⟨(R u108 Z1849 108),Z6794,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u127 Z2860 127),(R Z7801 u116 116),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z334,Z4386,Z334,Z334⟩,⟨(R u84 Z1209 84),(R Z5397 u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u102 Z2057 102),Z6893,(R u102 Z2057 102),(R u102 Z2057 102)⟩,Z3317⟩,⟨⟨(R Z621 u14 14),Z4644,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5639,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),(R Z7161 u116 116),(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46)⟩,Z3528⟩,⟨⟨(R u65 Z840 65),(R Z4822 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),(R Z5841 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2661 u116 116) u123 123),Z7463,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3822,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z894 84),(R Z4874 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z6721 u28 28),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7595 u28 28) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4231,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5296 u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1923,Z6826,Z1923,Z1923⟩,(R Z2925 u116 116)⟩,⟨⟨(R u71 Z370 71),(R Z4443 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5523,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2128 121),Z6953,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3373⟩,⟨⟨(R u78 Z695 78),Z4687,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u126 Z1544 126),(R Z5687 u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u46 Z2469 46),(R Z7225 u116 116),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z4895 u76 76),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1790,Z6749,Z1790,Z1790⟩,⟨(R u126 Z2800 126),Z7666,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u102 Z292 102),Z4278,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1129,Z5338,Z1129,Z1129⟩,⟨(R u7 Z1984 7),(R Z6847 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z443,(R Z4486 u112 112),Z443,Z443⟩,⟨(R Z1340 u122 122),(R Z5569 u112 112),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u108 Z2220 108),Z7009,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3425⟩,⟨⟨(R u7 Z725 7),(R Z4770 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1594 127),Z5790,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2560,Z7300,Z2560,Z2560⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3967,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1010 84),Z5229,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1822,Z6772,Z1822,Z1822⟩,⟨(R Z2847 u63 63),(R Z7741 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4299,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z5361,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),(R Z6876 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 Z3247 127)⟩,⟨⟨(R u91 Z538 91),Z4614,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5619,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2310,(R Z7080 u116 116),Z2310,Z2310⟩,Z3489⟩,⟨⟨(R Z779 u14 14),(R (R Z4792 u76 76) u112 112),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1646,Z5823,Z1646,Z1646⟩,⟨Z2620,Z7377,Z2620,Z2620⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4030 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,Z5252,Z1054,Z1054⟩,⟨Z1857,Z6803,Z1857,Z1857⟩,⟨(R u127 Z2868 127),(R Z7817 u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4396 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1220 84),(R Z5401 u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u102 Z2069 102),Z6898,(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3322⟩,⟨⟨(R u78 Z629 78),(R Z4654 u112 112),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1484,Z5645,Z1484,Z1484⟩,⟨Z2408,Z7188,Z2408,Z2408⟩,Z3545⟩,⟨⟨(R u65 Z849 65),(R Z4832 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R Z5848 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2667,Z7471,Z2667,Z2667⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3826,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z902 84),(R Z4879 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u106 Z1753 106),(R Z6729 u116 116),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2745 u61 61),Z7612,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4240,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,Z5301,Z1107,Z1107⟩,⟨(R u102 Z1957 102),Z6831,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R Z2929 u116 116)⟩,⟨⟨(R u1 Z392 1),Z4451,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,Z5527,Z1288,Z1288⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6971,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3382⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4699,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1555,(R Z5691 u112 112),Z1555,Z1555⟩,⟨(R u57 Z2512 57),(R Z7250 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3612⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z950 84),Z5194,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1799,Z6756,Z1799,Z1799⟩,⟨(R u126 Z2809 126),Z7673,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4284,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),Z5346,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z6856,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u78 Z472 78),Z4492,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1372 91),Z5574,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2233,(R Z7020 u116 116),Z2233,Z2233⟩,Z3434⟩,⟨⟨(R u71 Z740 71),(R Z4776 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1606,(R Z5799 u112 112),Z1606,Z1606⟩,⟨(R Z2584 u58 58),Z7320,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3988 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5233,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1830,Z6781,Z1830,Z1830⟩,⟨(R Z2851 u63 63),(R (R Z7757 u28 28) u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z326 71),Z4303,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z5386,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2035,Z6885,Z2035,Z2035⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨Z551,Z4626,Z551,Z551⟩,⟨(R u84 Z1431 84),Z5626,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2334,(R Z7126 u116 116),Z2334,Z2334⟩,Z3501⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z4796 u76 76),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1653,Z5829,Z1653,Z1653⟩,⟨Z2632,Z7420,Z2632,Z2632⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4040 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1067,Z5279,Z1067,Z1067⟩,⟨Z1871,(R Z6808 u28 28),Z1871,Z1871⟩,⟨Z2884,(R Z7832 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z342 7),Z4407,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1224,Z5406,Z1224,Z1224⟩,⟨Z2083,Z6905,Z2083,Z2083⟩,Z3328⟩,⟨⟨Z641,(R Z4662 u112 112),Z641,Z641⟩,⟨(R Z1495 u125 125),(R Z5673 u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2427 u63 63),Z7195,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3550⟩,⟨⟨(R u65 Z856 65),(R Z4836 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),Z5857,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2672,(R Z7502 u28 28),Z2672,Z2672⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z906 84),(R (R Z4884 u76 76) u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1757 102),Z6735,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2758,(R Z7625 u116 116),Z2758,Z2758⟩⟩,⟨⟨(R Z268 u14 14),Z4258,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1116,Z5310,Z1116,Z1116⟩,⟨(R u102 Z1969 102),Z6838,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u65 Z418 65),Z4459,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5553,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2206,(R Z6980 u116 116),Z2206,Z2206⟩,Z3388⟩,⟨⟨(R u7 Z710 7),Z4710,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u91 Z1580 91),Z5696,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2541 121),(R Z7256 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z997 84),Z5202,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1813,Z6761,Z1813,Z1813⟩,⟨(R u126 Z2816 126),(R Z7703 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4288 u112 112),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1146 7),Z5350,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z6863,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u108 Z3116 108)⟩,⟨⟨Z493,Z4506,Z493,Z493⟩,⟨(R u91 Z1381 91),Z5582,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2276 108),Z7046,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3445⟩,⟨⟨(R u71 Z748 71),(R Z4780 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5804,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7334,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4002 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1027,Z5241,Z1027,Z1027⟩,⟨(R Z1839 u44 44),Z6786,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2855,Z7777,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z330 71),Z4308,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1202,Z5392,Z1202,Z1202⟩,⟨Z2049,Z6889,Z2049,Z2049⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4635,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1459,Z5630,Z1459,Z1459⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7150 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3517⟩,⟨⟨(R u1 Z819 1),(R Z4818 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1657,Z5835,Z1657,Z1657⟩,⟨Z2651,Z7437,Z2651,Z2651⟩,Z3749⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4199,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1074,Z5287,Z1074,Z1074⟩,⟨Z1897,Z6813,Z1897,Z1897⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u71 Z362 71),Z4415,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,Z5412,Z1235,Z1235⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6919,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3341⟩,⟨⟨(R u78 Z680 78),(R Z4667 u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1499 u125 125),Z5677,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2441 127),(R Z7213 u116 116),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3566⟩,⟨⟨Z873,(R Z4845 u76 76),Z873,Z873⟩,⟨Z1712,Z5866,Z1712,Z1712⟩,⟨Z2680,(R Z7520 u116 116),Z2680,Z2680⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),(R Z4871 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1741,Z6717,Z1741,Z1741⟩,⟨Z2719,Z7577,Z2719,Z2719⟩⟩,⟨⟨(R Z189 u76 76),(R Z4226 u112 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1082,(R Z5293 u112 112),Z1082,Z1082⟩,⟨(R u102 Z1903 102),Z6820,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z2914⟩,⟨⟨(R u71 Z367 71),Z4438,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1270 121),Z5515,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z6939,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3357⟩,⟨⟨(R u78 Z689 78),Z4682,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u126 Z1539 126),Z5683,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u46 Z2456 46),Z7220,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z4890 u76 76),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1787,Z6745,Z1787,Z1787⟩,⟨(R Z2769 u125 125),Z7642,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u102 Z289 102),Z4266,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1126,Z5334,Z1126,Z1126⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6843 u28 28),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z431 65),Z4480,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1336 u122 122),Z5564,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2212 u44 44),(R Z6994 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3417⟩,⟨⟨(R u7 Z720 7),Z4723,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u91 Z1590 91),Z5703,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2550 121),(R Z7276 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3923,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1004 84),Z5223,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1818,Z6767,Z1818,Z1818⟩,⟨Z2829,Z7717,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z318 71),Z4296,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),Z5358,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z6869,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R Z518 u27 27),Z4603,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5595,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u46 Z2300 46),(R Z7072 u28 28),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3471⟩,⟨⟨Z776,(R Z4787 u76 76),Z776,Z776⟩,⟨Z1640,(R Z5819 u112 112),Z1640,Z1640⟩,⟨Z2613,(R Z7351 u116 116),Z2613,Z2613⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4024 u76 76) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,Z5249,Z1046,Z1046⟩,⟨Z1851,Z6795,Z1851,Z1851⟩,⟨(R u127 Z2862 127),Z7802,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4387,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1212,(R Z5398 u112 112),Z1212,Z1212⟩,⟨(R u102 Z2059 102),Z6894,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3318⟩,⟨⟨Z625,(R Z4649 u112 112),Z625,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),Z5640,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,(R Z7165 u116 116),Z2401,Z2401⟩,Z3530⟩,⟨⟨(R u65 Z843 65),(R Z4823 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1675 1),(R Z5844 u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2663 u116 116) u123 123),Z7465,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R (R Z4876 u76 76) u112 112),Z897,Z897⟩,⟨(R u102 Z1750 102),Z6724,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7605,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4232,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5298,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z1951 102),(R Z6827 u116 116),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R Z2926 u116 116)⟩,⟨⟨Z386,Z4446,Z386,Z386⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5524,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6957 u116 116),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3375⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4688,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5688 u112 112),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7232,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z943 u27 27),(R Z4898 u76 76),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1791,Z6751,Z1791,Z1791⟩,⟨(R u126 Z2803 126),Z7668,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4279,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u7 Z1132 7),Z5340,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z6849,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3021 57)⟩,⟨⟨Z454,(R Z4488 u112 112),Z454,Z454⟩,⟨(R u91 Z1368 91),(R Z5570 u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u108 Z2222 108),Z7011,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3427⟩,⟨⟨(R u71 Z733 71),(R Z4771 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1595 127),Z5793,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2576,Z7301,Z2576,Z2576⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3985 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1013 84),Z5230,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1824,Z6773,Z1824,Z1824⟩,⟨Z2848,(R (R Z7746 u28 28) u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z322 71),Z4300,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z5382,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),(R Z6881 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z541 u76 76),Z4616,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5620,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2313,(R Z7105 u116 116),Z2313,Z2313⟩,Z3496⟩,⟨⟨(R Z780 u14 14),(R Z4793 u76 76),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1649,Z5824,Z1649,Z1649⟩,⟨Z2621,(R Z7386 u116 116),Z2621,Z2621⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4034 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1056,Z5256,Z1056,Z1056⟩,⟨(R u108 Z1859 108),(R Z6804 u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u127 Z2869 127),(R Z7821 u116 116),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4398,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1221 84),Z5403,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u102 Z2072 102),(R Z6899 u116 116),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3323⟩,⟨⟨(R u78 Z631 78),(R Z4655 u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1485,Z5647,Z1485,Z1485⟩,⟨Z2412,Z7189,Z2412,Z2412⟩,Z3546⟩,⟨⟨(R u65 Z851 65),(R Z4833 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),(R Z5850 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2668,(R Z7472 u116 116),Z2668,Z2668⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3827,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z903 84),(R Z4880 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1754,Z6730,Z1754,Z1754⟩,⟨Z2748,Z7613,Z2748,Z2748⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4243,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z5303,Z1108,Z1108⟩,⟨(R u102 Z1960 102),Z6832,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R Z2930 u116 116)⟩,⟨⟨(R u1 Z396 1),Z4454,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1296,Z5529,Z1296,Z1296⟩,⟨Z2189,(R Z6972 u28 28),Z2189,Z2189⟩,Z3384⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4702,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1556,Z5693,Z1556,Z1556⟩,⟨(R u57 Z2518 57),(R Z7252 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5196,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1803,Z6757,Z1803,Z1803⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7676 u116 116),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4285 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),Z5347,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z6858,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4494,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 Z1373 91),Z5575,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2241 u123 123),Z7021,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3437⟩,⟨⟨(R u71 Z742 71),(R (R Z4777 u76 76) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1614,(R Z5800 u112 112),Z1614,Z1614⟩,⟨(R (R Z2585 u54 54) u58 58),Z7326,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3994 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5235,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1831,(R Z6783 u28 28),Z1831,Z1831⟩,⟨Z2852,(R (R Z7761 u28 28) u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z327 71),Z4304,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,Z5387,Z1182,Z1182⟩,⟨Z2036,Z6886,Z2036,Z2036⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z557,Z4627,Z557,Z557⟩,⟨(R u84 Z1435 84),Z5627,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2336,(R Z7130 u28 28),Z2336,Z2336⟩,Z3503⟩,⟨⟨Z811,(R Z4797 u76 76),Z811,Z811⟩,⟨Z1654,Z5830,Z1654,Z1654⟩,⟨Z2634,(R Z7424 u28 28),Z2634,Z2634⟩,Z3716⟩⟩,⟨⟨⟨Z141,(R Z4042 u76 76),Z141,Z141⟩,⟨Z1070,Z5280,Z1070,Z1070⟩,⟨(R Z1893 u38 38),Z6810,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2885,(R Z7848 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z343 7),Z4410,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1226 84),Z5408,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2095 57),Z6910,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3333⟩,⟨⟨Z644,(R Z4664 u112 112),Z644,Z644⟩,⟨(R Z1496 u125 125),Z5674,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2438,Z7197,Z2438,Z2438⟩,Z3551⟩,⟨⟨Z859,(R (R Z4842 u76 76) u112 112),Z859,Z859⟩,⟨(R u65 Z1703 65),Z5858,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2674,Z7506,Z2674,Z2674⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,(R (R Z4885 u76 76) u112 112),Z909,Z909⟩,⟨Z1768,(R Z6738 u28 28),Z1768,Z1768⟩,⟨Z2761,(R Z7633 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4259,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1119,Z5327,Z1119,Z1119⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6839 u28 28),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z424 65),Z4462,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5554,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2207,Z6981,Z2207,Z2207⟩,Z3390⟩,⟨⟨(R u7 Z713 7),Z4711,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1583 127),Z5698,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2542 121),(R Z7263 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z998 84),Z5203,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1814,(R Z6762 u116 116),Z1814,Z1814⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7707,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4290,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),Z5354,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),Z6864,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3119 u116 116) u122 122) u123 123)⟩,⟨⟨Z497,Z4508,Z497,Z497⟩,⟨(R u91 Z1384 91),Z5584,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z7050,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3446⟩,⟨⟨(R u71 Z749 71),(R Z4781 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5807,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7337,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4004 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1030,Z5242,Z1030,Z1030⟩,⟨(R Z1844 u44 44),Z6788,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u127 Z2856 127),(R Z7780 u116 116),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4370,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1203 u20 20),Z5393,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2052 u38 38),Z6890,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u126 Z3301 126)⟩,⟨⟨Z599,Z4640,Z599,Z599⟩,⟨Z1461,(R Z5632 u112 112),Z1461,Z1461⟩,⟨(R (R Z2345 u110 110) u125 125),Z7152,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3519⟩,⟨⟨(R u1 Z823 1),(R (R Z4819 u76 76) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,(R Z5838 u112 112),Z1659,Z1659⟩,⟨Z2655,(R Z7442 u116 116),Z2655,Z2655⟩,Z3754⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4203,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1075,Z5288,Z1075,Z1075⟩,⟨(R u102 Z1898 102),Z6815,(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u71 Z363 71),Z4416,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),Z5413,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6920,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3351⟩,⟨⟨(R u78 Z681 78),(R Z4668 u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u126 Z1530 126),Z5678,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 Z2443 127),Z7216,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3568⟩,⟨⟨Z881,(R Z4846 u76 76),Z881,Z881⟩,⟨(R (R Z1734 u38 38) u42 42),Z5869,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2683,Z7541,Z2683,Z2683⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3809,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z891 84),(R Z4872 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z6719,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2731,Z7581,Z2731,Z2731⟩⟩,⟨⟨Z194,(R Z4228 u112 112),Z194,Z194⟩,⟨Z1088,(R Z5294 u112 112),Z1088,Z1088⟩,⟨(R u102 Z1905 102),Z6822,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z2920⟩,⟨⟨(R u71 Z368 71),Z4440,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1271 121),Z5518,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z6947,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3359⟩,⟨⟨(R u78 Z690 78),Z4683,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u126 Z1541 126),Z5684,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u46 Z2458 46),Z7222,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z940 u20 20),(R Z4891 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1788,(R Z6746 u116 116),Z1788,Z1788⟩,⟨(R Z2770 u125 125),(R Z7645 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u78 Z290 78),Z4267,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1127,Z5336,Z1127,Z1127⟩,⟨Z1977,(R Z6845 u28 28),Z1977,Z1977⟩,(R u121 Z2963 121)⟩,⟨⟨Z436,Z4482,Z436,Z436⟩,⟨(R Z1337 u122 122),(R Z5566 u112 112),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u108 Z2216 108),(R Z6995 u28 28),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3422⟩,⟨⟨(R u7 Z722 7),Z4724,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u91 Z1591 91),Z5705,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2551 121),(R Z7285 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3947 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1007 84),Z5227,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1819,Z6768,Z1819,Z1819⟩,⟨Z2831,Z7722,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z319 71),Z4297,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z5359,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),Z6871,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 Z3245 127)⟩,⟨⟨(R Z519 u27 27),Z4604,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5596,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u46 Z2302 46),Z7075,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3472⟩,⟨⟨Z777,(R Z4790 u76 76),Z777,Z777⟩,⟨Z1642,(R Z5820 u112 112),Z1642,Z1642⟩,⟨Z2616,Z7352,Z2616,Z2616⟩,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4026 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,Z5250,Z1049,Z1049⟩,⟨(R u108 Z1853 108),(R Z6796 u28 28),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u127 Z2865 127),(R Z7810 u116 116),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4391,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1215 84),(R Z5399 u112 112),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2062,Z6895,Z2062,Z2062⟩,Z3319⟩,⟨⟨(R u78 Z626 78),(R Z4650 u112 112),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1475,Z5641,Z1475,Z1475⟩,⟨Z2402,(R Z7172 u116 116),Z2402,Z2402⟩,Z3531⟩,⟨⟨(R u65 Z845 65),(R Z4824 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R Z5845 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7466 u116 116),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z899,(R Z4877 u76 76),Z899,Z899⟩,⟨(R u102 Z1751 102),Z6725,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7607,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4235,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5299,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z1954 102),Z6828,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R Z2927 u116 116)⟩,⟨⟨Z387,Z4447,Z387,Z387⟩,⟨(R u121 Z1279 121),(R Z5525 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6958,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3378⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4695,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5689 u112 112),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2507,(R Z7246 u116 116),Z2507,Z2507⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z4899 u76 76),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1794,Z6752,Z1794,Z1794⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7671 u116 116),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4281,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),Z5344,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),Z6851,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z461 u14 14),Z4490,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1369 91),Z5572,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u108 Z2224 108),(R Z7014 u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3428⟩,⟨⟨(R u71 Z736 71),(R Z4772 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 (R u91 Z1597 91) 127),(R Z5796 u112 112),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7308,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3986 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5231,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1825,(R Z6777 u116 116),Z1825,Z1825⟩,⟨(R Z2849 u63 63),(R Z7749 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z324 71),Z4301,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z5384,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),(R Z6883 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z547,(R Z4621 u112 112),Z547,Z547⟩,⟨(R u91 Z1427 91),Z5622,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2321 u61 61),Z7112,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3498⟩,⟨⟨(R u78 Z787 78),(R Z4794 u76 76),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1651,Z5825,Z1651,Z1651⟩,⟨Z2623,(R Z7409 u116 116),Z2623,Z2623⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4036 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1058,Z5277,Z1058,Z1058⟩,⟨(R u108 Z1862 108),Z6805,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2874,(R Z7825 u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z340 7),Z4399,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,Z5404,Z1222,Z1222⟩,⟨Z2075,Z6900,Z2075,Z2075⟩,Z3326⟩,⟨⟨(R u78 Z632 78),(R Z4658 u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1487,Z5648,Z1487,Z1487⟩,⟨Z2423,Z7191,Z2423,Z2423⟩,Z3547⟩,⟨⟨(R u65 Z853 65),(R Z4834 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),Z5854,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,(R Z7486 u116 116),Z2669,Z2669⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z904 84),(R Z4881 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6731,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2749,(R Z7616 u116 116),Z2749,Z2749⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4247,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1109,Z5305,Z1109,Z1109⟩,⟨(R u102 Z1962 102),Z6836,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u1 Z398 1),Z4455,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5530,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2200,Z6975,Z2200,Z2200⟩,Z3385⟩,⟨⟨Z705,Z4703,Z705,Z705⟩,⟨(R (R Z1578 u27 27) u63 63),Z5694,(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R u121 Z2535 121),(R Z7254 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3614⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R u91 Z958 91),Z5200,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1805,Z6758,Z1805,Z1805⟩,⟨(R u126 Z2813 126),Z7677,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4286 u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),Z5348,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),(R Z6861 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u106 (R u78 Z484 78) 106),Z4496,(R u106 (R u78 Z484 78) 106),(R u106 (R u78 Z484 78) 106)⟩,⟨(R u91 Z1375 91),Z5578,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z7040,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3441⟩,⟨⟨(R u71 Z745 71),(R Z4778 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5802,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7332,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3996 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5239,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1834,Z6784,Z1834,Z1834⟩,⟨(R u127 Z2853 127),(R (R Z7768 u28 28) u116 116),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4306,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1191,(R Z5390 u112 112),Z1191,Z1191⟩,⟨Z2047,Z6887,Z2047,Z2047⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4628,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1438 84),Z5628,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2339,(R (R Z7135 u28 28) u116 116),Z2339,Z2339⟩,Z3505⟩,⟨⟨(R u1 Z814 1),(R Z4813 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1655,Z5832,Z1655,Z1655⟩,⟨Z2635,Z7427,Z2635,Z2635⟩,Z3735⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4044 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1072,(R Z5285 u112 112),Z1072,Z1072⟩,⟨(R Z1894 u38 38),Z6811,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2888⟩,⟨⟨(R u7 Z344 7),Z4411,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1227 84),Z5409,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2099 57),(R Z6915 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3335⟩,⟨⟨Z651,(R Z4665 u112 112),Z651,Z651⟩,⟨(R Z1497 u125 125),Z5675,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u127 Z2439 127),Z7199,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3563⟩,⟨⟨Z864,(R Z4843 u76 76),Z864,Z864⟩,⟨(R u65 Z1704 65),Z5860,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2677,(R Z7510 u116 116),Z2677,Z2677⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z910,(R (R Z4886 u76 76) u112 112),Z910,Z910⟩,⟨Z1771,Z6741,Z1771,Z1771⟩,⟨Z2764,Z7636,Z2764,Z2764⟩⟩,⟨⟨(R Z270 u38 38),Z4262,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1123,Z5328,Z1123,Z1123⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6840 u28 28),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z427 65),Z4463,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1325,(R Z5559 u112 112),Z1325,Z1325⟩,⟨Z2208,Z6985,Z2208,Z2208⟩,Z3412⟩,⟨⟨(R u7 Z714 7),Z4715,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 (R u91 Z1586 91) 127),Z5699,(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨(R u121 Z2544 121),Z7265,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3895 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z999 84),Z5204,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1815,Z6764,Z1815,Z1815⟩,⟨Z2825,(R Z7710 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z315 7),Z4291,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),Z5355,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),Z6866,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3201 126)⟩,⟨⟨Z500,(R Z4594 u112 112),Z500,Z500⟩,⟨(R (R u91 Z1389 91) u123 123),Z5589,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u112 112),(R Z7051 u116 116),(R (R u108 (R Z2293 u76 76) 108) u112 112),(R (R u108 (R Z2293 u76 76) 108) u112 112)⟩,Z3447⟩,⟨⟨(R u71 Z751 71),(R Z4782 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1633,Z5808,Z1633,Z1633⟩,⟨(R (R Z2610 u116 116) u122 122),Z7338,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4014 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,Z5243,Z1032,Z1032⟩,⟨Z1845,Z6790,Z1845,Z1845⟩,⟨Z2858,Z7797,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z332 71),Z4371,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1205 u20 20),Z5394,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2053 u38 38),(R Z6891 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u126 Z3303 126)⟩,⟨⟨Z615,Z4642,Z615,Z615⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5636 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7153,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3524⟩,⟨⟨(R u1 Z825 1),(R Z4820 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1663 1),(R Z5839 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,(R Z7446 u28 28),Z2658,Z2658⟩,Z3756⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4208,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1076,Z5289,Z1076,Z1076⟩,⟨(R u102 Z1899 102),(R Z6816 u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u71 Z364 71),Z4422,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1245 57),Z5415,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6925,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3352⟩,⟨⟨(R u78 Z683 78),Z4674,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u126 Z1533 126),(R Z5680 u112 112),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u127 Z2444 127),(R Z7217 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3569⟩,⟨⟨Z882,(R Z4847 u76 76),Z882,Z882⟩,⟨(R Z1735 u38 38),Z6713,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2688 u20 20),(R Z7559 u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3818,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z892 84),(R Z4873 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1744 102),Z6720,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2735,Z7587,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4229,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5295 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1914,Z6823,Z1914,Z1914⟩,Z2924⟩,⟨⟨(R u71 Z369 71),(R Z4442 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5519,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2126 121),Z6950,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3372⟩,⟨⟨(R u78 Z692 78),Z4686,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5685,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2463,Z7224,Z2463,Z2463⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z4892 u76 76),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1789,Z6748,Z1789,Z1789⟩,⟨(R Z2771 u125 125),(R (R Z7650 u28 28) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4268,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1128,Z5337,Z1128,Z1128⟩,⟨(R u7 Z1981 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z440,Z4484,Z440,Z440⟩,⟨(R Z1339 u122 122),(R Z5567 u112 112),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u108 Z2217 108),(R (R Z6999 u28 28) u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3424⟩,⟨⟨(R u7 Z723 7),(R Z4768 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 (R u91 Z1592 91) 127),(R Z5789 u112 112),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨Z2556,Z7295,Z2556,Z2556⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3955,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1008 84),(R Z5228 u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1821,(R Z6769 u28 28),Z1821,Z1821⟩,⟨Z2832,(R Z7725 u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z320 71),Z4298,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z5360,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),(R Z6872 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u91 Z535 91),Z4610,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1421 91),Z5617,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 Z2304 46),Z7079,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3488⟩,⟨⟨Z778,(R Z4791 u76 76),Z778,Z778⟩,⟨Z1644,(R Z5821 u112 112),Z1644,Z1644⟩,⟨Z2619,Z7364,Z2619,Z2619⟩,Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4028 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R Z5251 u112 112),Z1051,Z1051⟩,⟨(R u108 Z1855 108),Z6799,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u127 Z2866 127),(R Z7815 u116 116),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4394 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1219 84),(R Z5400 u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u102 Z2068 102),Z6896,(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3321⟩,⟨⟨(R u78 Z628 78),(R Z4652 u112 112),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1481,Z5644,Z1481,Z1481⟩,⟨Z2406,Z7176,Z2406,Z2406⟩,Z3534⟩,⟨⟨(R u65 Z847 65),(R (R Z4831 u76 76) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),(R Z5847 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2665 u123 123),Z7469,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z901 84),(R Z4878 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u106 Z1752 106),Z6728,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7610 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4239,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,Z5300,Z1103,Z1103⟩,⟨(R u102 Z1956 102),(R Z6829 u28 28),(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z2928⟩,⟨⟨(R u1 Z389 1),Z4450,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z5526,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6964,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3380⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4698,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1553,(R Z5690 u112 112),Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z7247,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z4901 u76 76),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1797,(R Z6754 u28 28),Z1797,Z1797⟩,⟨(R u126 Z2807 126),Z7672,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4283,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),(R Z5345 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),(R Z6854 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3071⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4491,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1370 91),Z5573,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2226,Z7016,Z2226,Z2226⟩,Z3430⟩,⟨⟨(R u71 Z739 71),(R Z4775 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 (R u91 Z1598 91) 127),(R Z5797 u112 112),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7314,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3987 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5232,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1828,Z6780,Z1828,Z1828⟩,⟨(R Z2850 u63 63),(R (R Z7752 u28 28) u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4302,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z5385,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,Z6884,Z2030,Z2030⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨Z548,(R Z4624 u112 112),Z548,Z548⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5625 u112 112),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2332,(R Z7116 u116 116),Z2332,Z2332⟩,Z3500⟩,⟨⟨(R u78 Z798 78),(R Z4795 u76 76),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1652,Z5826,Z1652,Z1652⟩,⟨Z2629,Z7416,Z2629,Z2629⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4038 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1064,(R Z5278 u112 112),Z1064,Z1064⟩,⟨(R Z1867 u116 116),Z6806,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2878,(R Z7830 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z341 7),Z4403,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1223,Z5405,Z1223,Z1223⟩,⟨(R Z2081 u112 112),Z6902,(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3327⟩,⟨⟨(R u78 Z635 78),(R Z4659 u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1490,Z5650,Z1490,Z1490⟩,⟨(R Z2425 u63 63),(R Z7192 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3548⟩,⟨⟨(R u65 Z854 65),(R Z4835 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),Z5855,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,Z7494,Z2671,Z2671⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z905 84),(R (R Z4883 u76 76) u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6732,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2757,Z7617,Z2757,Z2757⟩⟩,⟨⟨Z247,Z4248,Z247,Z247⟩,⟨Z1110,Z5308,Z1110,Z1110⟩,⟨(R u102 Z1963 102),(R Z6837 u116 116),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z415 65),Z4458,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5552 u112 112),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2204,Z6979,Z2204,Z2204⟩,Z3386⟩,⟨⟨(R u7 Z707 7),Z4704,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1579 u27 27) u63 63),Z5695,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R u121 Z2538 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z961 91),(R Z5201 u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1808,Z6759,Z1808,Z1808⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7680 u116 116),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4287 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),Z5349,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z6862,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4502,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u91 Z1378 91),Z5579,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z7043 u28 28),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3443⟩,⟨⟨(R u71 Z746 71),(R Z4779 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5803,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2596,(R Z7333 u28 28),Z2596,Z2596⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3998 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R Z5240 u112 112),Z1023,Z1023⟩,⟨Z1837,Z6785,Z1837,Z1837⟩,⟨Z2854,(R Z7774 u116 116),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z329 71),Z4307,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1197,Z5391,Z1197,Z1197⟩,⟨Z2048,Z6888,Z2048,Z2048⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4631,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1447,Z5629,Z1447,Z1447⟩,⟨(R (R Z2342 u110 110) u125 125),Z7145,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3506⟩,⟨⟨(R u1 Z817 1),(R Z4814 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1656,Z5833,Z1656,Z1656⟩,⟨Z2637,Z7428,Z2637,Z2637⟩,Z3742⟩⟩,⟨⟨⟨Z163,Z4191,Z163,Z163⟩,⟨Z1073,Z5286,Z1073,Z1073⟩,⟨(R Z1895 u38 38),Z6812,(R Z1895 u38 38),(R Z1895 u38 38)⟩,Z2897⟩,⟨⟨(R u71 Z361 71),Z4414,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1232,Z5410,Z1232,Z1232⟩,⟨(R u57 Z2100 57),Z6918,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3337⟩,⟨⟨(R u78 Z679 78),(R Z4666 u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1498 u125 125),Z5676,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2440,(R Z7200 u116 116),Z2440,Z2440⟩,Z3564⟩,⟨⟨Z869,(R Z4844 u76 76),Z869,Z869⟩,⟨Z1706,Z5864,Z1706,Z1706⟩,⟨Z2678,Z7516,Z2678,Z2678⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z915,(R (R Z4887 u76 76) u112 112),Z915,Z915⟩,⟨Z1773,Z6742,Z1773,Z1773⟩,⟨(R Z2766 u125 125),Z7637,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u78 Z287 78),Z4263,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1124,Z5332,Z1124,Z1124⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6841 u28 28),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u65 Z428 65),Z4464,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1326,Z5560,Z1326,Z1326⟩,⟨Z2209,(R Z6990 u116 116),Z2209,Z2209⟩,Z3413⟩,⟨⟨(R u7 Z716 7),Z4716,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1588 127),Z5700,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u121 Z2547 121),(R Z7270 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3911,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1001 84),Z5205,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1816,Z6765,Z1816,Z1816⟩,⟨Z2826,Z7713,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z316 7),Z4294,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R Z5356 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),(R Z6867 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z514 u27 27),Z4598,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5590,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2295,Z7061,Z2295,Z2295⟩,Z3449⟩,⟨⟨Z758,(R Z4785 u76 76),Z758,Z758⟩,⟨Z1638,(R Z5817 u112 112),Z1638,Z1638⟩,⟨(R Z2611 u122 122),(R Z7341 u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3661⟩⟩,⟨⟨⟨Z87,(R Z4018 u76 76),Z87,Z87⟩,⟨Z1038,Z5244,Z1038,Z1038⟩,⟨(R u108 Z1846 108),(R Z6791 u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u127 Z2859 127),Z7798,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z333 71),Z4374,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1207 u20 20),Z5395,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2055,Z6892,Z2055,Z2055⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z620 u14 14),Z4643,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5638,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7156 u116 116),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3527⟩,⟨⟨(R u1 Z827 1),(R Z4821 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1666 1),(R Z5840 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2660 u116 116) u123 123),Z7461,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3757⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4219,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1077,Z5290,Z1077,Z1077⟩,⟨(R u102 Z1900 102),Z6818,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4434,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5513,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6931,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3353⟩,⟨⟨(R u78 Z684 78),Z4675,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u126 Z1535 126),Z5681,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 Z2446 127),Z7218,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3570⟩,⟨⟨Z883,(R (R Z4869 u76 76) u112 112),Z883,Z883⟩,⟨(R u102 Z1739 102),Z6714,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2689 u20 20),(R Z7568 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31401 ok31401)
