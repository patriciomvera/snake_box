import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s32963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 57349) (lf 57349)) (node (lf 15235113123) (lf 16643981364) (lf 15235113123) (lf 15235113123)) (node (lf 125908377215173) (lf 1103473177566429196) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076773038304280612) (lf 1071939182068957206) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 900803497552822404) (lf 3416479) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11068532859376786243596) (lf 1144008871808172072) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 981897982156300482) (lf 134701583630378) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 17114718383) (lf 1071957877524906022) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161191059) (lf 102258474123275) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461703188) (lf 9372062976718496792620) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 48933972254741) (lf 7010528434717234380808) (lf 48933972254741) (lf 48933972254741)) (lf 69826438225983)) (node (node (lf 85232590957989897410068490) (lf 1008889885857579032) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325087) (lf 9371900862525073948744) (lf 12819325087) (lf 12819325087)) (node (lf 15101305037) (lf 765688908372852748) (lf 15101305037) (lf 15101305037)) (lf 3244321))) (node (node (node (lf 1597573) (lf 3342681) (lf 1597573) (lf 1597573)) (node (lf 125355869642884) (lf 123158187999296) (lf 125355869642884) (lf 125355869642884)) (node (lf 12027736542807803314182) (lf 1103475377126588436) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108203214755541699262988326) (lf 7010501426313609642016) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 112159850864772) (lf 1105960) (lf 112159850864772) (lf 112159850864772)) (node (lf 3288719403) (lf 1117002666804314152) (lf 3288719403) (lf 3288719403)) (node (lf 112713499443340) (lf 134703462613062) (lf 112713499443340) (lf 112713499443340)) (node (lf 1007667) (lf 12348751952) (lf 1007667) (lf 1007667))) (node (node (lf 116558434312338) (lf 1144024264971190283) (lf 116558434312338) (lf 116558434312338)) (node (lf 104465954029718) (lf 1144024264971190324) (lf 104465954029718) (lf 104465954029718)) (node (lf 14966907031) (lf 882780299124572168) (lf 14966907031) (lf 14966907031)) (lf 17249018049)) (node (node (lf 6375596059) (lf 9150503878454858579992) (lf 6375596059) (lf 6375596059)) (node (lf 106115557171377) (lf 9150593979034708475980) (lf 106115557171377) (lf 106115557171377)) (node (lf 17114603743) (lf 693635712381304852) (lf 17114603743) (lf 17114603743)) (lf 3244331))) (node (node (node (lf 4630683653) (lf 3424613) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 125358016593996) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453641) (lf 1103472078994309146) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500738633) (lf 6494001601647080685604) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302663) (lf 14227767307) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 1117019159478976552) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 828743704423596040) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 108857557385286) (lf 2040053) (lf 2040053))) (node (node (lf 1237139) (lf 102264782405656) (lf 1237139) (lf 1237139)) (node (lf 103916399583387) (lf 1117018059967332404) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691792317210304249880) (lf 6124985642184786214924) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3293449)) (node (node (lf 53330676293663) (lf 12482723880) (lf 53330676293663) (lf 53330676293663)) (node (lf 5033746499) (lf 9372062998708729348180) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 101165002588180) (lf 53332287299617) (lf 53332287299617)) (lf 3506485))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 12550774955) (lf 126458870415456) (lf 12550774955) (lf 12550774955)) (node (lf 110514207752328) (lf 855774097408770084) (lf 110514207752328) (lf 110514207752328)) (node (lf 7315497005) (lf 90166933454884) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436088337) (lf 112155286634507) (lf 5436088337) (lf 5436088337)) (node (lf 12953460909) (lf 9150485875051465343020) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 693629115311538184) (lf 1728595) (lf 1728595)) (lf 1007707)) (node (node (lf 101715094462613) (lf 1008889885857480728) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823350956079) (lf 8265060184905422045248) (lf 69823350956079) (lf 69823350956079)) (node (lf 999920078253867210) (lf 7010438364923710062604) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277077)) (node (node (lf 1008911880453079192) (lf 116559775957036) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 55531042054213) (lf 1103469878763061256) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 720658409657204758) (lf 15504023779) (lf 15504023779)) (lf 3506497)))) (node (node (node (node (lf 548869) (lf 3211601) (lf 548869) (lf 548869)) (node (lf 29140078370853) (lf 112162668904506) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 1103489670241091596) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909316706469) (lf 828753601236353050) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 352267) (lf 3539325) (lf 352267) (lf 352267)) (node (lf 103915460059301) (lf 125351036878888) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928551710789) (lf 134703329247300) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718415) (lf 101166478983210) (lf 17114718415) (lf 17114718415))) (node (node (lf 7748434236364146507923) (lf 126450682724359) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416606375) (lf 954865381221548084) (lf 12416606375) (lf 12416606375)) (node (lf 102762974708232082422267924) (lf 8191120055436793167880) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 14093884496544365527102)) (node (node (lf 102265185853586) (lf 1143997876691959832) (lf 102265185853586) (lf 102265185853586)) (node (lf 9371810785588751483038) (lf 9371954905720602493000) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825498701915) (lf 792710505600253964) (lf 69825498701915) (lf 69825498701915)) (lf 3195173))) (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 139650862661696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893181639) (lf 134700107169812) (lf 13893181639) (lf 13893181639)) (node (lf 131407143297191) (lf 765699903489130528) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647185) (lf 1105972) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 1008922871206674472) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 16442523728) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 130854232637528) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 1008922873824018516) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 1035940071326974004) (lf 16711622809) (lf 16711622809)) (node (lf 14899789974) (lf 891787498379329544) (lf 14899789974) (lf 14899789974)) (lf 3187075)) (node (node (lf 10805829787) (lf 9150539907251877609496) (lf 10805829787) (lf 10805829787)) (node (lf 141300197695665) (lf 9372062994310682837068) (lf 141300197695665) (lf 141300197695665)) (node (lf 14967070927) (lf 7010501419716539875348) (lf 14967070927) (lf 14967070927)) (lf 3457325))) (node (node (node (lf 11074084997) (lf 3359079) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128457) (lf 119860995244116) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933703852101) (lf 1103472079396962336) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282128667113555558440) (lf 765702102512386084) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1695903) (lf 15033171975) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 954857684640104492) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 666607518621007880) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 6980042832) (lf 8121147495) (lf 8121147495))) (node (node (lf 13745439023113) (lf 116558433779736) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816351084699) (lf 7527172404258653405242) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909905947) (lf 7010429357724455305228) (lf 52232909905947) (lf 52232909905947)) (lf 3244301)) (node (node (lf 10625756950164884619280) (lf 14227767336) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15235326147) (lf 8486529217773582450784) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212065) (lf 891794095985967124) (lf 123710025212065) (lf 123710025212065)) (lf 3440955))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 12550758563) (lf 136354743648356) (lf 12550758563) (lf 12550758563)) (node (lf 13490487432) (lf 134701180911652) (lf 13490487432) (lf 13490487432)) (node (lf 69826438291503) (lf 828755801064947750) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879456909) (lf 123151745089543) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 9150503889449974857772) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 720650713075810312) (lf 14698586323) (lf 14698586323)) (lf 958573)) (node (node (lf 88520954912905) (lf 7379472332187444281368) (lf 88520954912905) (lf 88520954912905)) (node (lf 11732696719620923834398) (lf 9371954901322555981888) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 999919527894007962) (lf 6051225687487578062860) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227927)) (node (node (lf 2617548835) (lf 126455380754476) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 134702523547656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 8781388851895389683734) (lf 1892579) (lf 1892579)) (lf 3195205)))) (node (node (node (node (lf 548875) (lf 3342673) (lf 548875) (lf 548875)) (node (lf 88255274378863047984037892) (lf 125356808634426) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 134699570364428) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134155788124324) (lf 7453250302382673575962) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 9887797105876965343236) (lf 3441023) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318390243469) (lf 900822184887795752) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132727140365) (lf 16443179096) (lf 51132727140365) (lf 51132727140365)) (node (lf 1949872) (lf 101166881767472) (lf 1949872) (lf 1949872))) (node (node (lf 46732801122309) (lf 981886979388424203) (lf 46732801122309) (lf 46732801122309)) (node (lf 12416508055) (lf 981890277923356724) (lf 12416508055) (lf 12416508055)) (node (lf 1098999269653364932) (lf 891813890416492552) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140754603065534)) (node (node (lf 981886983952621714) (lf 7822284261949826400280) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 175926223028256) (lf 9150620998433449492552) (lf 175926223028256) (lf 175926223028256)) (node (lf 12913153249393756454942) (lf 101164465651724) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3227943))) (node (node (node (lf 872488965) (lf 3293535) (lf 872488965) (lf 872488965)) (node (lf 15503515811) (lf 123158724870216) (lf 15503515811) (lf 15503515811)) (node (lf 15503843527) (lf 1103472078725873686) (lf 15503843527) (lf 15503843527)) (node (lf 130857387475110) (lf 999900283084193824) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 385055) (lf 12482723851) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 1144030862041055272) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 5460866824533992112136) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 891820483728162884) (lf 1859795) (lf 1859795))) (node (node (lf 1252017190694215686) (lf 1144030862041055243) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 34638576115739) (lf 1026937269984591924) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287332377) (lf 74773770665992) (lf 53332287332377) (lf 53332287332377)) (lf 3318163)) (node (node (lf 10671579287) (lf 9150593950447406153752) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595545776) (lf 8486511196778003169364) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17114587295) (lf 8781388850795878055956) (lf 17114587295) (lf 17114587295)) (lf 3244337))) (node (node (node (lf 13221601413) (lf 3195245) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 136353669906516) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 1103489671583268896) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040681643) (lf 792723701350400036) (lf 16040681643) (lf 16040681643))) (node (node (lf 1140957193) (lf 15435874315) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605737) (lf 1144008871808237612) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750395977) (lf 828744803935240200) (lf 53331750395977) (lf 53331750395977)) (lf 1693419988264583272)) (node (node (lf 48929945346057) (lf 126454038577176) (lf 48929945346057) (lf 48929945346057)) (node (lf 855786745484361882) (lf 7822338323837052616762) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584825608357357895706) (lf 666609716033650700) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3211535)) (node (node (lf 123705863954585) (lf 15435874344) (lf 123705863954585) (lf 123705863954585)) (node (lf 14161633475) (lf 9372063005305799114848) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564941984) (lf 81369766690836) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244351))) (node (node (node (lf 79791760605869319544422404) (lf 3449251) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941055131661) (lf 139654620758136) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175256455500754599946) (lf 1103512761596231716) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1958119) (lf 855785095410728998) (lf 1958119) (lf 1958119))) (node (node (lf 792721505079361672) (lf 837764092583575563) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3959840803) (lf 9150539918246993887276) (lf 3959840803) (lf 3959840803)) (node (lf 1728707) (lf 828752500516749320) (lf 1728707) (lf 1728707)) (lf 2105565)) (node (node (lf 720660063086346376) (lf 8412490000317058220056) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115691405471) (lf 8043699260418551283784) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241869901) (lf 828750301761896460) (lf 6241869901) (lf 6241869901)) (lf 3490073)) (node (node (lf 11208532131) (lf 12885426228) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853827) (lf 134699301928968) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859747) (lf 765694405394120726) (lf 1859747) (lf 1859747)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 109964048269376) (lf 125355869642914) (lf 125355869642914)) (node (lf 8412670172896167501956) (lf 1103466581033435156) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731273252903) (lf 855768597501820954) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112709673787525) (lf 83565568262155) (lf 112709673787525) (lf 112709673787525)) (node (lf 846773498580123788) (lf 954873077803057192) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 112713566560397) (lf 134702925938750) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 107764488208452) (lf 974947) (lf 974947))) (node (node (lf 117108257235091) (lf 900825487650652224) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819161239) (lf 981894675969933364) (lf 12819161239) (lf 12819161239)) (node (lf 1098999269653250196) (lf 7305766411889671651336) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17249067233)) (node (node (lf 4228128799) (lf 8486403077401597247512) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389105) (lf 9150539935839179931724) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195727) (lf 76972793987084) (lf 123710025195727) (lf 123710025195727)) (lf 3457321))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 139651399532616) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964805) (lf 1103489670912180246) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273498665) (lf 891800694129475616) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1187975) (lf 13690830855) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 1117015860944044072) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 7305541231908302716936) (lf 6375989319) (lf 6375989319)) (node (lf 991349) (lf 107759119499332) (lf 991349) (lf 991349))) (node (node (lf 10268893331) (lf 1144039658134208523) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751532957843482) (lf 1026940568519524404) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66526963769417) (lf 5534689831825006821388) (lf 66526963769417) (lf 66526963769417)) (lf 3178761)) (node (node (lf 14966579351) (lf 9150620972045170425880) (lf 14966579351) (lf 14966579351)) (node (lf 9445602263833815416992) (lf 9150611997831264501844) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 53332690051105) (lf 828759098391920660) (lf 53332690051105) (lf 53332690051105)) (lf 3375413))) (node (node (node (lf 73735) (lf 3260783) (lf 73735) (lf 73735)) (node (lf 102816082665643) (lf 126458467762266) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729796874249) (lf 1103473179177041956) (lf 57729796874249) (lf 57729796874249)) (node (lf 15973564586) (lf 855774095059959844) (lf 15973564586) (lf 15973564586))) (node (node (lf 2214731785) (lf 17046683655) (lf 2214731785) (lf 2214731785)) (node (lf 106114751783085) (lf 9150422824656682041388) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396576851988690042896) (lf 6272586614173472079880) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 140754200461496)) (node (node (lf 48930482233353) (lf 83566373699608) (lf 48930482233353) (lf 48930482233353)) (node (lf 105565801365676) (lf 9150620990736868098106) (lf 105565801365676) (lf 105565801365676)) (node (lf 121510733373595) (lf 8781316788803793485836) (lf 121510733373595) (lf 121510733373595)) (lf 3326223)) (node (node (lf 123708011454617) (lf 102266124582956) (lf 123708011454617) (lf 123708011454617)) (node (lf 46734143692867) (lf 1103458883646619656) (lf 46734143692867) (lf 46734143692867)) (node (lf 1859683) (lf 6272586621870053474326) (lf 1859683) (lf 1859683)) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 3187075) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068262641749675245580) (lf 954857684640038952) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13758980291) (lf 134701315194918) (lf 13758980291) (lf 13758980291)) (node (lf 17114718439) (lf 101166210482214) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812127763) (lf 981879282806915083) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 9371954890327439704108) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 828753600028393480) (lf 1744981) (lf 1744981)) (lf 1810621)) (node (node (lf 1269787) (lf 900803493190074392) (lf 1269787) (lf 1269787)) (node (lf 17114341567) (lf 9371864833728054919240) (lf 17114341567) (lf 17114341567)) (node (lf 15101305051) (lf 738667311682322444) (lf 15101305051) (lf 15101305051)) (lf 3277083)) (node (node (lf 11476983971) (lf 14630469684) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 1103464381473275916) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930430971941) (lf 101165136805910) (lf 59930430971941) (lf 59930430971941)) (lf 3260743))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 17046683700) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111478853765) (lf 1103475376589717516) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678058756990325784612) (lf 6272613645666841002010) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 900803498022609030) (lf 3441021) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318390292645) (lf 109955995041832) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 134701986283568) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 855775194571587622) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403111059) (lf 116553870114827) (lf 10403111059) (lf 10403111059)) (node (lf 11363716796102272647188) (lf 864793387331960884) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 51132995510293) (lf 7305676339897124077576) (lf 51132995510293) (lf 51132995510293)) (lf 14093884496544902529118)) (node (node (lf 120407194820755) (lf 1026904284635496472) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325179) (lf 9150566955237920948296) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 8191120057635816423436) (lf 14832804045) (lf 14832804045)) (lf 3277089))) (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 125357211287616) (lf 1368103) (lf 1368103)) (node (lf 12027736546106405347334) (lf 134702523645972) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407143526599) (lf 738678306798600224) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112161729937549) (lf 11543085063) (lf 112161729937549) (lf 112161729937549)) (node (lf 3288719399) (lf 954875276826345512) (lf 3288719399) (lf 3288719399)) (node (lf 120960038027404) (lf 134703462678598) (lf 120960038027404) (lf 120960038027404)) (node (lf 811091) (lf 12348883024) (lf 811091) (lf 811091))) (node (node (lf 954846693886673028) (lf 981896874993221643) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 104465551376534) (lf 954875276826345524) (lf 104465551376534) (lf 104465551376534)) (node (lf 14899888326) (lf 882780299661443080) (lf 14899888326) (lf 14899888326)) (lf 2105569)) (node (node (lf 4228112407) (lf 8265096191712208519192) (lf 4228112407) (lf 4228112407)) (node (lf 106115557171361) (lf 9371954907919625748556) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101321375) (lf 828750302298767380) (lf 15101321375) (lf 15101321375)) (lf 3260715))) (node (node (node (lf 4630814725) (lf 3457381) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 126457528238156) (lf 26940786647049) (lf 26940786647049)) (node (lf 57730333745223) (lf 134702523695130) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500738601) (lf 828753601907441700) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1433735) (lf 14630469639) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 1144050653250650152) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 7305577260705321746440) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 108858631127110) (lf 2007269) (lf 2007269))) (node (node (lf 1302679) (lf 105563317338136) (lf 1302679) (lf 1302679)) (node (lf 105015911276715) (lf 1144039658134208564) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691900403601361141784) (lf 6272559594774731063308) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3326217)) (node (node (lf 53330676293657) (lf 12885426216) (lf 53330676293657) (lf 53330676293657)) (node (lf 13356277955) (lf 8486511200076538052698) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738600517712) (lf 999900282278887444) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522869))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (node (lf 102816082649251) (lf 136354475212896) (lf 102816082649251) (lf 102816082649251)) (node (lf 110514207752328) (lf 1103489671851704356) (lf 110514207752328) (lf 110514207752328)) (node (lf 1639370194458083372) (lf 999889283538681892) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 5436219409) (lf 116557292929064) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 9371846803936382615596) (lf 11879686289) (lf 11879686289)) (node (lf 6107603027) (lf 828750301493461000) (lf 6107603027) (lf 6107603027)) (lf 1007675)) (node (node (lf 88520954929289) (lf 1026904284635398168) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956063) (lf 8486421113790339317824) (lf 69823350956063) (lf 69823350956063)) (node (lf 999920078253867162) (lf 675616915288408076) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326229)) (node (node (lf 1008911880453079184) (lf 119858310889516) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55531042086981) (lf 1103472077786349576) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876195) (lf 6493992586751244533782) (lf 1876195) (lf 1876195)) (lf 3522881)))) (node (node (node (node (lf 155655) (lf 3244369) (lf 155655) (lf 155655)) (node (lf 55528357437477) (lf 116560715481146) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840311429) (lf 1103490769752735756) (lf 125907840311429) (lf 125907840311429)) (node (lf 134155788370116) (lf 747682206444732442) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 614411) (lf 3359103) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 126450682724392) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 134703463465030) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248936113) (lf 93464394596394) (lf 17248936113) (lf 17248936113))) (node (node (lf 1220629) (lf 139646432870411) (lf 1220629) (lf 1220629)) (node (lf 12416606359) (lf 981886979388424244) (lf 12416606359) (lf 12416606359)) (node (lf 102762974726246480931749908) (lf 828759097586614280) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 141304358887615)) (node (node (lf 119857371898002) (lf 7379535382582227583000) (lf 119857371898002) (lf 119857371898002)) (node (lf 1581121) (lf 8486529204579442917448) (lf 1581121) (lf 1581121)) (node (lf 69825498701903) (lf 792710506137124876) (lf 69825498701903) (lf 69825498701903)) (lf 3227941))) (node (node (node (lf 1597587) (lf 3162463) (lf 1597587) (lf 1597587)) (node (lf 10847144904496058220550) (lf 112163608428616) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127007486189767) (lf 134700107235348) (lf 127007486189767) (lf 127007486189767)) (node (lf 130857387704518) (lf 882806692772347936) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 253963) (lf 425995) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 1026937269984591912) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 134705073340504) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 882809986475393086) (lf 2007267) (lf 2007267))) (node (node (lf 10256524826167014998022) (lf 1026937272333533268) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 136902151184537) (lf 1144026463994478644) (lf 136902151184537) (lf 136902151184537)) (node (lf 122059885166742) (lf 891787498916200456) (lf 122059885166742) (lf 122059885166742)) (lf 3195139)) (node (node (lf 10805829783) (lf 9371900836136794882072) (lf 10805829783) (lf 10805829783)) (node (lf 141300197695649) (lf 8412697198885266473044) (lf 141300197695649) (lf 141300197695649)) (node (lf 17114587355) (lf 738671708655091732) (lf 17114587355) (lf 17114587355)) (lf 3522861))) (node (node (node (lf 13221568645) (lf 3457383) (lf 13221568645) (lf 13221568645)) (node (lf 10920940892388331929636) (lf 123159530176596) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 57729796874309) (lf 1103473178908606496) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757233557544) (lf 828759099465662500) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1695919) (lf 15033491552) (lf 1695919) (lf 1695919)) (node (lf 26941189365801) (lf 981879282806980652) (lf 26941189365801) (lf 26941189365801)) (node (lf 1071978770998051014) (lf 5682272789415183171592) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8523800679) (lf 122052770775120) (lf 8523800679) (lf 8523800679))) (node (node (lf 48929945346069) (lf 119856968712216) (lf 48929945346069) (lf 48929945346069)) (node (lf 855787295844221098) (lf 8412616119798322495546) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 52232909840411) (lf 7231790286609372577804) (lf 52232909840411) (lf 52232909840411)) (lf 3260685)) (node (node (lf 10625756967207516225552) (lf 14630469672) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13624729795) (lf 9150612004428334268512) (lf 13624729795) (lf 13624729795)) (node (lf 141302345490593) (lf 891794097059708948) (lf 141302345490593) (lf 141302345490593)) (lf 3506491))) (node (node (node (lf 79790579942186610048679940) (lf 3375481) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 837765199746654370) (lf 139653278580836) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1663051) (lf 134701180977188) (lf 1663051) (lf 1663051)) (node (lf 1648378493358686254) (lf 765703202024013862) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10805715081) (lf 126452897726504) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 9371864818334892130348) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 720650714149552136) (lf 14295916739) (lf 14295916739)) (lf 893021)) (node (node (lf 101715631349909) (lf 7822194189957278826520) (lf 101715631349909) (lf 101715631349909)) (node (lf 11732696719070832476190) (lf 9150620994035402981440) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1810525) (lf 6272586616372495335436) (lf 1810525) (lf 1810525)) (lf 3277079)) (node (node (lf 2885984291) (lf 136350985551916) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115941660810297348) (lf 1103489669972656136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504007363) (lf 828753600967917590) (lf 15504007363) (lf 15504007363)) (lf 3227973)))) (node (node (node (node (lf 286739) (lf 3391829) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 126456320278586) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412634141899923931268) (lf 1103503963892465676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 7453277323980437848090) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 954865381221548072) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162573) (lf 12349038680) (lf 59928820162573) (lf 59928820162573)) (node (lf 17181819056) (lf 855780692129726512) (lf 17181819056) (lf 17181819056))) (node (node (lf 10182836929063844724740) (lf 1026922976333217803) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819259559) (lf 1026926274868150324) (lf 12819259559) (lf 12819259559)) (node (lf 1098999269653364884) (lf 101164197216264) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140754602934462)) (node (node (lf 1302559) (lf 7822320290746845429784) (lf 1302559) (lf 1302559)) (node (lf 175926222913568) (lf 9371981927318366765128) (lf 175926222913568) (lf 175926222913568)) (node (lf 12913288357932668928030) (lf 855760900920426508) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3260711))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 15503581351) (lf 125357748158536) (lf 15503581351) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 1103473178237517846) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071983720075411622) (lf 101165808025632) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647199) (lf 12885426187) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 1026940568519524392) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 6051162634893771505672) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 891820484265033796) (lf 1859763) (lf 1859763))) (node (node (lf 1252017190627065862) (lf 1026940568519524363) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 34638576050203) (lf 1035944469373550644) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 999873890375893000) (lf 66526426865737) (lf 66526426865737)) (lf 3449251)) (node (node (lf 12819095707) (lf 9371954879332323426328) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595545760) (lf 9150593983432754987092) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9371954918371161129118) (lf 828753600833699860) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260721))) (node (node (node (lf 11074183301) (lf 3244397) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 139652204838996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259970569) (lf 134700912476192) (lf 57729259970569) (lf 57729259970569)) (node (lf 15235375275) (lf 855785095276511268) (lf 15235375275) (lf 15235375275))) (node (node (lf 2214731789) (lf 16643981319) (lf 2214731789) (lf 2214731789)) (node (lf 35737416572945) (lf 7379535393577343860780) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750363153) (lf 7010438362724686807048) (lf 53331750363153) (lf 53331750363153)) (lf 1693419988264583256)) (node (node (lf 18143619751945) (lf 136349643374616) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559227) (lf 8265096210403906191418) (lf 12953559227) (lf 12953559227)) (node (lf 104576584816600607743361050) (lf 666609716570521612) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244303)) (node (node (lf 123708011454623) (lf 16643981352) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235375299) (lf 9150621013826612281444) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564941984) (lf 81370840432660) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3277119))) (node (node (node (lf 79791760605869320014209030) (lf 3473785) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 24741897609229) (lf 94561490010152) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416455883) (lf 101166210785318) (lf 120410416455883) (lf 120410416455883)) (node (lf 2089199) (lf 882806693175001126) (lf 2089199) (lf 2089199))) (node (node (lf 1204243) (lf 900814488306286603) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 9371900847131911159852) (lf 1532083) (lf 1532083)) (node (lf 1728659) (lf 738665111585325064) (lf 1728659) (lf 1728659)) (lf 2105533)) (node (node (lf 828750302635278484) (lf 9150359763266782461976) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 140200686117051) (lf 8265060189303468556360) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321749) (lf 6272631652368769122316) (lf 6510321749) (lf 6510321749)) (lf 3162395)) (node (node (lf 11476967587) (lf 13422362676) (lf 11476967587) (lf 11476967587)) (node (lf 125907571876035) (lf 1103503963624030216) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876069) (lf 765694405930991638) (lf 1876069) (lf 1876069)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3211609) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 112163071557696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 1103469879568367636) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 84668301574170) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552868493) (lf 774702701744422923) (lf 112711552868493) (lf 112711552868493)) (node (lf 846771849111306380) (lf 1008916274136809512) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793849485) (lf 134703328395332) (lf 121509793849485) (lf 121509793849485)) (node (lf 974931) (lf 108863999836230) (lf 974931) (lf 974931))) (node (node (lf 117108257235077) (lf 1008911876090232839) (lf 117108257235077) (lf 117108257235077)) (node (lf 104465954128038) (lf 1008916274136809524) (lf 104465954128038) (lf 104465954128038)) (node (lf 14967005383) (lf 855758701360300040) (lf 14967005383) (lf 14967005383)) (lf 17249067201)) (node (node (lf 6375612447) (lf 9150485864056349065240) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389089) (lf 8412697194487219961932) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202833862875) (lf 5903633724897170210836) (lf 140202833862875) (lf 140202833862875)) (lf 3522857))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 116561923440716) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 134700241387542) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 87967910199328) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302673) (lf 13690830859) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 1035953265466703912) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 630578720528236552) (lf 7449731143) (lf 7449731143)) (node (lf 958565) (lf 999906875724726340) (lf 958565) (lf 958565))) (node (node (lf 10671562903) (lf 10200875032) (lf 10671562903) (lf 10671562903)) (node (lf 11585104749883086422042) (lf 1026943867054456884) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332287234073) (lf 5682263784414951669772) (lf 53332287234073) (lf 53332287234073)) (lf 3211529)) (node (node (lf 14966841503) (lf 9371981900930087698456) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 9371972926716181774420) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 792714904183635988) (lf 53332690018385) (lf 53332690018385)) (lf 3391797))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 136354072559706) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745161) (lf 1103475378200330276) (lf 57730333745161) (lf 57730333745161)) (node (lf 15168258218) (lf 8191210142822503530532) (lf 15168258218) (lf 15168258218))) (node (node (lf 3288473609) (lf 17046757502) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 9371810775139363586092) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632502292496) (lf 7305604282303086018568) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16712106168)) (node (node (lf 10330573015638421454856) (lf 837753097467265048) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1564735) (lf 9372062984415078187066) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 5682272791614206427148) (lf 122610245066955) (lf 122610245066955)) (lf 3178773)) (node (node (lf 123708011454609) (lf 105564659515436) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042021443) (lf 1103463281693196296) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 7453178242589612261398) (lf 6913040483) (lf 6913040483)) (lf 3375425))) (node (node (node (lf 684626317392527492) (lf 3219847) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068532859376786292772) (lf 1008900880973791272) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698520779) (lf 134701315325990) (lf 14698520779) (lf 14698520779)) (node (lf 16040911055) (lf 101166210547750) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 1008900880973791243) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 9150611975841031946284) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369429) (lf 7305658325498614562824) (lf 48933972369429) (lf 48933972369429)) (lf 140753864720572)) (node (node (lf 50031738740763) (lf 918817891967991832) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200686117039) (lf 8265096218100487585864) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832853205) (lf 8781388846397831544844) (lf 14832853205) (lf 14832853205)) (lf 3326235)) (node (node (lf 12013854883) (lf 15033172020) (lf 12013854883) (lf 12013854883)) (node (lf 117111747322053) (lf 1103466580496564236) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731139018789) (lf 855766398478565398) (lf 57731139018789) (lf 57731139018789)) (lf 3293511))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 105565599039546) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 134702523580428) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076771388835266596) (lf 7453205266386399789082) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 106507) (lf 3473789) (lf 106507) (lf 106507)) (node (lf 103915728511147) (lf 116553870114856) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921925) (lf 134701986414640) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911055) (lf 91265371340838) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 119852807651339) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461588500) (lf 900822184887795764) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 102762974726248130400632900) (lf 765686708812726280) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14093884496544902529086)) (node (node (lf 120409073901723) (lf 1035911484024455192) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325167) (lf 8412724213885960978504) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 828759097855049740) (lf 1826911) (lf 1826911)) (lf 3326241))) (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 126456722931776) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027736546106338197510) (lf 1103486372243030036) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526567) (lf 8781388857392947822624) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253969) (lf 11543085067) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 1026932871938015272) (lf 4228259887) (lf 4228259887)) (node (lf 990904631520952460) (lf 134703462809670) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 811059) (lf 122058139484248) (lf 811059) (lf 811059))) (node (node (lf 116558232961156) (lf 1026932871938015243) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953526425) (lf 981896874993221684) (lf 12953526425) (lf 12953526425)) (node (lf 14899888278) (lf 882780300735184904) (lf 14899888278) (lf 14899888278)) (lf 2105537)) (node (node (lf 6375596055) (lf 8412670144302153367576) (lf 6375596055) (lf 6375596055)) (node (lf 106115557105825) (lf 9150611993433217990732) (lf 106115557105825) (lf 106115557105825)) (node (lf 140202833862863) (lf 720657310145576980) (lf 140202833862863) (lf 140202833862863)) (lf 3326251))) (node (node (node (lf 9463472261) (lf 3506533) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128485) (lf 136353133035596) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933166964745) (lf 1103489671180615706) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731139051561) (lf 747687705076613156) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1695879) (lf 14630838362) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 900814488306352172) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 666607517010395144) (lf 14966972615) (lf 14966972615)) (node (lf 2007253) (lf 108858631192646) (lf 2007253) (lf 2007253))) (node (node (lf 1253401) (lf 109961363914776) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 1117019159478976564) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900407449987383320) (lf 6493920523659648335884) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3178765)) (node (node (lf 53330676293649) (lf 13422362664) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624713411) (lf 9371954915616207143002) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738600517664) (lf 101165002719252) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3359035))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (node (lf 11745452195) (lf 139653010145376) (lf 11745452195) (lf 11745452195)) (node (lf 110514207752328) (lf 1103490771363348516) (lf 110514207752328) (lf 110514207752328)) (node (lf 1957999) (lf 90166933520420) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 116553870016523) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 7822338316140471222316) (lf 12953460881) (lf 12953460881)) (node (lf 6107586579) (lf 7305631303900850290696) (lf 6107586579) (lf 6107586579)) (lf 1007725)) (node (node (lf 101715631349911) (lf 1116976278524985368) (lf 101715631349911) (lf 101715631349911)) (node (lf 69823216705567) (lf 9150503900445091135552) (lf 69823216705567) (lf 69823216705567)) (node (lf 999920078253801626) (lf 675616915825278988) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162391)) (node (node (lf 1008911880453030032) (lf 123156845821996) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 55531042021381) (lf 1103473177297993736) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789635) (lf 8191093041535610290198) (lf 15369789635) (lf 15369789635)) (lf 3547567)))) (node (node (node (node (lf 155659) (lf 3260753) (lf 155659) (lf 155659)) (node (lf 55528894308389) (lf 119859250413626) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377182341) (lf 1103492968776024076) (lf 125908377182341) (lf 125908377182341)) (node (lf 134155788370084) (lf 6494019610548032061466) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 136347495333928) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928820162629) (lf 134703731900490) (lf 59928820162629) (lf 59928820162629)) (node (lf 2097390) (lf 101166881570864) (lf 2097390) (lf 2097390))) (node (node (lf 46732801122323) (lf 918836583665713163) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819308711) (lf 1026922976333217844) (lf 12819308711) (lf 12819308711)) (node (lf 117112149942421) (lf 7305703361494888349704) (lf 117112149942421) (lf 117112149942421)) (lf 140203773386943)) (node (node (lf 119859250970779) (lf 7822257240352062128152) (lf 119859250970779) (lf 119859250970779)) (node (lf 35738356162593) (lf 9150611991234194735176) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701855) (lf 882806691430170636) (lf 69825498701855) (lf 69825498701855)) (lf 3162407))) (node (node (node (lf 1597603) (lf 3244383) (lf 1597603) (lf 1597603)) (node (lf 10847144907794660253702) (lf 116561655005256) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15503794375) (lf 134700107366420) (lf 15503794375) (lf 15503794375)) (node (lf 130857387704486) (lf 909828290536620064) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 385035) (lf 12482723847) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 1035944469373550632) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 16442523736) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 104459510874174) (lf 2007251) (lf 2007251))) (node (node (lf 10256524826167014998022) (lf 1026937269984591883) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 136352328261784) (lf 981901273039798324) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332287332425) (lf 891787499989942280) (lf 53332287332425) (lf 53332287332425)) (lf 3227907)) (node (node (lf 12819112095) (lf 8412724187497681911832) (lf 12819112095) (lf 12819112095)) (node (lf 141300197630113) (lf 9150566961834990714964) (lf 141300197630113) (lf 141300197630113)) (node (lf 14967070879) (lf 8191093040436098662420) (lf 14967070879) (lf 14967070879)) (lf 3178801))) (node (node (node (lf 10000375941) (lf 3309929) (lf 10000375941) (lf 10000375941)) (node (lf 10920940892388331929608) (lf 125358553464916) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 44535120437257) (lf 1103475377931894816) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040878283) (lf 7010555471708161441828) (lf 16040878283) (lf 16040878283))) (node (node (lf 927837191354318982) (lf 15301640199) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 35737416622125) (lf 1008900880973856812) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412365) (lf 5903633718300100444168) (lf 53331750412365) (lf 53331750412365)) (node (lf 2039929) (lf 122052770775128) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768329) (lf 123155503644696) (lf 18143619768329) (lf 18143619768329)) (node (lf 855787295844221082) (lf 9150485882748046737466) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 104576584825608357357961290) (lf 7305577262904345001996) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326221)) (node (node (lf 87046201075363972919787536) (lf 15033172008) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161600707) (lf 9371972933313251541088) (lf 14161600707) (lf 14161600707)) (node (lf 140752589668572) (lf 909808493958610964) (lf 140752589668572) (lf 140752589668572)) (lf 3522875))) (node (node (node (lf 79791760533807327459983364) (lf 3408249) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 136354877866086) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 1103503965503078436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1648386740299874350) (lf 828759099599880230) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 11879456905) (lf 139646432772107) (lf 11879456905) (lf 11879456905)) (node (lf 3557187619) (lf 8265096202707324796972) (lf 3557187619) (lf 3557187619)) (node (lf 14295916691) (lf 6125057697579801018376) (lf 14295916691) (lf 14295916691)) (lf 1711434936395595868)) (node (node (lf 101715094446217) (lf 8043555118842196099096) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575611) (lf 9372062987713613070400) (lf 12953575611) (lf 12953575611)) (node (lf 6510321755) (lf 7453178237092054122508) (lf 6510321755) (lf 6510321755)) (lf 3293463)) (node (node (lf 6644080675) (lf 139649520484396) (lf 6644080675) (lf 6644080675)) (node (lf 97926681115943860034904068) (lf 1103490769484300296) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504007331) (lf 6494019608349008805910) (lf 15504007331) (lf 15504007331)) (lf 3260741)))) (node (node (node (node (lf 548883) (lf 3490133) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 136351925076026) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 134699570495500) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616135) (lf 792718202718519322) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 9887797121270329483274) (lf 10201653272) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 846773498580123812) (lf 1116994970222805032) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 100344827939107644646129676) (lf 16443179112) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2097328) (lf 104465953390654) (lf 2097328) (lf 2097328))) (node (node (lf 10182981044251920580612) (lf 1144016568389681163) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819259543) (lf 918844280247222324) (lf 12819259543) (lf 12819259543)) (node (lf 1098995421161226388) (lf 101164197281800) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140203706269886)) (node (node (lf 2214846491) (lf 8265042148516679974936) (lf 2214846491) (lf 2214846491)) (node (lf 106115691421881) (lf 9372062992111659581512) (lf 106115691421881) (lf 106115691421881)) (node (lf 12913288357382577569822) (lf 76971720179724) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3309863))) (node (node (node (lf 2483101701) (lf 3342687) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 126457259802696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 1103475377260806166) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 1071957877122252832) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647215) (lf 13422362631) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 1144034160575987752) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 6272523563778688778248) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 891820485338775620) (lf 1728691) (lf 1728691))) (node (node (lf 87421443301523) (lf 1117015861950873696) (lf 87421443301523) (lf 87421443301523)) (node (lf 11585104751532957909034) (lf 1117009263874179124) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 48933972287513) (lf 74773770731528) (lf 48933972287513) (lf 48933972287513)) (lf 3514795)) (node (node (lf 14966579355) (lf 8486529178191163850776) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595480224) (lf 9371954912317672259668) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1843297) (lf 7453250299084138692628) (lf 1843297) (lf 1843297)) (lf 3309873))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (node (lf 10994466657705893576714) (lf 123159932829786) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57730333810761) (lf 134700912541728) (lf 57730333810761) (lf 57730333810761)) (node (lf 15973761226) (lf 101166076461092) (lf 15973761226) (lf 15973761226))) (node (node (lf 3288473613) (lf 16644104312) (lf 3288473613) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 7527109346167288709164) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396644407632502292552) (lf 7305586267904576503816) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 1693419988130267224)) (node (node (lf 48930482233365) (lf 139648178307096) (lf 48930482233365) (lf 48930482233365)) (node (lf 12685107373) (lf 8412670162993851039802) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350219) (lf 8191020978444014092300) (lf 122610379350219) (lf 122610379350219)) (lf 3260687)) (node (node (lf 106113677861009) (lf 17046683688) (lf 106113677861009) (lf 106113677861009)) (node (lf 8338874188302428700867) (lf 9371981942711529554020) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140752589668512) (lf 81370840498196) (lf 140752589668512) (lf 140752589668512)) (lf 3309887))) (node (node (node (lf 110510650499205) (lf 3506553) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055082509) (lf 900814488306286632) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893214411) (lf 134702523793446) (lf 13893214411) (lf 13893214411)) (node (lf 1958095) (lf 891813892429758502) (lf 1958095) (lf 1958095))) (node (node (lf 1543675923) (lf 918828887084204043) (lf 1543675923) (lf 1543675923)) (node (lf 1466531) (lf 8412724198492798189612) (lf 1466531) (lf 1466531)) (node (lf 14698569923) (lf 738665112659066888) (lf 14698569923) (lf 14698569923)) (lf 2007261)) (node (node (lf 828746454143238280) (lf 9371720692151699734552) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575599) (lf 8412634141893413404744) (lf 12953575599) (lf 12953575599)) (node (lf 6510321741) (lf 7010501415318493364236) (lf 6510321741) (lf 6510321741)) (lf 3195163)) (node (node (lf 12013838499) (lf 13690830900) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 134699302060040) (lf 117111747289283) (lf 117111747289283)) (node (lf 59930162520101) (lf 8191120063133374562326) (lf 59930162520101) (lf 59930162520101)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3227993) (lf 1204357) (lf 1204357)) (node (lf 125355399856260) (lf 116561118134336) (lf 125355399856260) (lf 125355399856260)) (node (lf 12027628456416746422278) (lf 1103472078591655956) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 108203214782563847118798918) (lf 1071941381092212762) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552835717) (lf 864774695634010119) (lf 112711552835717) (lf 112711552835717)) (node (lf 846773498580074636) (lf 1026930672914726952) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793800333) (lf 134703328460868) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 108864000032838) (lf 974899) (lf 974899))) (node (node (lf 83572884127876) (lf 954873081225707592) (lf 83572884127876) (lf 83572884127876)) (node (lf 104465954128022) (lf 1035937872303685684) (lf 104465954128022) (lf 104465954128022)) (node (lf 14967005335) (lf 855758701897170952) (lf 14967005335) (lf 14967005335)) (lf 2105593)) (node (node (lf 2080595991) (lf 9371846792941266337816) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744825) (lf 9150566957436944203852) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025195679) (lf 828744804740546580) (lf 123710025195679) (lf 123710025195679)) (lf 3162411))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 119860458373196) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933703852103) (lf 134700241453078) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500754985) (lf 87967910264864) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1433745) (lf 14227767303) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 1117018059967332392) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 5534689829625983565832) (lf 7449862223) (lf 7449862223)) (node (lf 958549) (lf 107759119564868) (lf 958549) (lf 958549))) (node (node (lf 10671562903) (lf 94568200896536) (lf 10671562903) (lf 10671562903)) (node (lf 105016045559963) (lf 1117015860944044084) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769369) (lf 5903624713299868942348) (lf 66526963769369) (lf 66526963769369)) (lf 3227913)) (node (node (lf 8191210140627843104918) (lf 11543085096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4765294659) (lf 9150621005030519259220) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 882806691967041556) (lf 53332690018337) (lf 53332690018337)) (lf 3424565))) (node (node (node (lf 319495) (lf 3309935) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 139652607492186) (lf 102815948431523) (lf 102815948431523)) (node (lf 110514274869385) (lf 134702523777060) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693645) (lf 882795693897973796) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957257) (lf 3489988619) (lf 5435957257) (lf 5435957257)) (node (lf 12953460911) (lf 7822320301741961707564) (lf 12953460911) (lf 12953460911)) (node (lf 12396644407632502259728) (lf 7453178234893030866952) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 140754200461496)) (node (node (lf 88520954929301) (lf 900803493189976088) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356244511) (lf 8412616123096857378880) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245066907) (lf 6051207673089068548108) (lf 122610245066907) (lf 122610245066907)) (lf 3195157)) (node (node (lf 864779649745617040) (lf 109962706092076) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 46734412161093) (lf 1103464381204840456) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913024067) (lf 693636811892932630) (lf 6913024067) (lf 6913024067)) (lf 3408193))) (node (node (node (lf 7379382255801213173892) (lf 3375485) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068532859376786292748) (lf 1026915279751708712) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698537163) (lf 134702523826218) (lf 14698537163) (lf 14698537163)) (node (lf 16040911023) (lf 999900283486847014) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 1026915279751708683) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 9371972904725949218860) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995624981) (lf 747672311913824264) (lf 51132995624981) (lf 51132995624981)) (lf 2089087)) (node (node (lf 10404224882845061103626) (lf 954846689523826712) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140200686117023) (lf 8412670170690432434248) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832853197) (lf 828753600296828940) (lf 14832853197) (lf 14832853197)) (lf 3178785)) (node (node (lf 15235080355) (lf 15301640244) (lf 15235080355) (lf 15235080355)) (node (lf 125907840344261) (lf 1103469879031496716) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930162274341) (lf 82469278318614) (lf 59930162274341) (lf 59930162274341)) (lf 3342663))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 109963645616186) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377247941) (lf 1103486371706159116) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304034852) (lf 6272640667264605274138) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 221195) (lf 3506557) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 123151745187880) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 134702926594110) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911023) (lf 792726998811541546) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 125351036878859) (lf 14161240211) (lf 14161240211)) (node (lf 12819308723) (lf 918836583665713204) (lf 12819308723) (lf 12819308723)) (node (lf 102762974726248130400632852) (lf 765686709349597192) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14093884496544902398014)) (node (node (lf 120409073868947) (lf 1116976278525083672) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325151) (lf 9150593976835685220424) (lf 17114325151) (lf 17114325151)) (node (lf 53332690034767) (lf 7010555458514021908492) (lf 53332690034767) (lf 53332690034767)) (lf 3178789))) (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 10846892702916925472774) (lf 136352327729216) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13490512067) (lf 1103490770289606676) (lf 13490512067) (lf 13490512067)) (node (lf 127008828350631) (lf 828753601639006240) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385041) (lf 425991) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 1117004865827602472) (lf 7449485359) (lf 7449485359)) (node (lf 120960037978252) (lf 16442392656) (lf 120960037978252) (lf 120960037978252)) (node (lf 679987) (lf 12348883032) (lf 679987) (lf 679987))) (node (node (lf 116558434312324) (lf 1144026463994478603) (lf 116558434312324) (lf 116558434312324)) (node (lf 16711688377) (lf 1008918473160097844) (lf 16711688377) (lf 16711688377)) (node (lf 14094483606) (lf 7453376393276635529224) (lf 14094483606) (lf 14094483606)) (lf 17248821441)) (node (node (lf 6375858207) (lf 8486457120597125791768) (lf 6375858207) (lf 6375858207)) (node (lf 106115288670369) (lf 9371972922318135263308) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202833862815) (lf 828752501322055700) (lf 140202833862815) (lf 140202833862815)) (lf 3391789))) (node (node (node (lf 10000343173) (lf 3539301) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 139651667968076) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 134700509888538) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 7453250307880231714852) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1433759) (lf 14630469643) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 918828887084269612) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 666607517547266056) (lf 16040714439) (lf 16040714439)) (node (lf 8523817079) (lf 111057654448202) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143619768341) (lf 112160387203096) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911211163) (lf 1144050653250650164) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 828743704692031500) (lf 1794139) (lf 1794139)) (lf 3195149)) (node (node (lf 10625612834976808763408) (lf 13690830888) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14161584323) (lf 9371981937213971415130) (lf 14161584323) (lf 14161584323)) (node (lf 12986944727638820388896) (lf 855765298966937620) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3391803))) (node (node (node (lf 1630343) (lf 3506547) (lf 1630343) (lf 1630343)) (node (lf 12550791339) (lf 126459138850916) (lf 12550791339) (lf 12550791339)) (node (lf 13490503816) (lf 1103492970386636836) (lf 13490503816) (lf 13490503816)) (node (lf 69826438291535) (lf 1071946878650351652) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805715085) (lf 119852807553035) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 8265060173910305767468) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1745107) (lf 720650712538939400) (lf 1745107) (lf 1745107)) (lf 1007709)) (node (node (lf 101715094462601) (lf 774702702281457688) (lf 101715094462601) (lf 101715094462601)) (node (lf 11732417495893935505438) (lf 9371900858127027437632) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 990912328639266970) (lf 8191029985643268849676) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211543)) (node (node (lf 1335331) (lf 125355869110316) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 1103475376321282056) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789603) (lf 738672809240461334) (lf 15369789603) (lf 15369789603)) (lf 3178821)))) (node (node (node (node (lf 286731) (lf 3293521) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 123157785346106) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167502018) (lf 134699570298892) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099004218327990436) (lf 828755800259641370) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9887652990688889487364) (lf 3408255) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915728511141) (lf 139646432870440) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 16443179088) (lf 44535388872717) (lf 44535388872717)) (node (lf 17181819056) (lf 101166881636400) (lf 17181819056) (lf 17181819056))) (node (node (lf 46732801155093) (lf 954865381221548043) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819308695) (lf 954868679756480564) (lf 12819308695) (lf 12819308695)) (node (lf 121510330671253) (lf 792708308187611144) (lf 121510330671253) (lf 121510330671253)) (lf 140754603065566)) (node (node (lf 119859250946194) (lf 8264979098121896673304) (lf 119859250946194) (lf 119859250946194)) (node (lf 175926223028272) (lf 9371972920119112007752) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825364451407) (lf 909828289194442764) (lf 69825364451407) (lf 69825364451407)) (lf 3211559))) (node (node (node (lf 873787397950718084) (lf 3277151) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10847144907794593103878) (lf 119860189937736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503777987) (lf 1103469879702585366) (lf 15503777987) (lf 15503777987)) (node (lf 127008761233574) (lf 101165807894560) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 647179) (lf 12483354682) (lf 647179) (lf 647179)) (node (lf 4228243495) (lf 1117009263874179112) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 8255242328) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 104460584681534) (lf 2007219) (lf 2007219))) (node (node (lf 1252013892092182534) (lf 1117009264881107028) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1531963) (lf 1008922871206674484) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 74772696924168) (lf 66526963769429) (lf 66526963769429)) (lf 3252619)) (node (node (lf 14966595743) (lf 8486511163792654336024) (lf 14966595743) (lf 14966595743)) (node (lf 7121298999747529801888) (lf 8412724220483030745172) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 17114587343) (lf 738671709728833556) (lf 17114587343) (lf 17114587343)) (lf 3211569))) (node (node (node (lf 11074117765) (lf 3342697) (lf 11074117765) (lf 11074117765)) (node (lf 10920940892388331913224) (lf 126458065109076) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 57730333745221) (lf 134702523744288) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040878251) (lf 792723700276658212) (lf 16040878251) (lf 16040878251))) (node (node (lf 1187857) (lf 15301640203) (lf 1187857) (lf 1187857)) (node (lf 35737416622121) (lf 1116987273641361452) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750412361) (lf 6272568599774962565128) (lf 53331750412361) (lf 53331750412361)) (node (lf 13872496543863466164312) (lf 130849266532440) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 48930482233367) (lf 125354526933016) (lf 48930482233367) (lf 48930482233367)) (node (lf 846779546229620890) (lf 9371846811632964010042) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 104576584825608357357961242) (lf 7453151215494289850380) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162383)) (node (node (lf 106113677910169) (lf 15301640232) (lf 106113677910169) (lf 106113677910169)) (node (lf 15235342531) (lf 9371981940512506298464) (lf 15235342531) (lf 15235342531)) (node (lf 123709958095008) (lf 909808495569223700) (lf 123709958095008) (lf 123709958095008)) (lf 3162431))) (node (node (node (lf 79791760605864921497911300) (lf 3424633) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 139653412798566) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175202411205714526218) (lf 134701181108260) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13503584176538181550126) (lf 792724800862027814) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879587985) (lf 94561490010123) (lf 11879587985) (lf 11879587985)) (node (lf 3557187603) (lf 8412670155297269645356) (lf 3557187603) (lf 3557187603)) (node (lf 1794259) (lf 6493992579054663139336) (lf 1794259) (lf 1794259)) (lf 2105589)) (node (node (lf 101715631349897) (lf 8264916047727113371672) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691405487) (lf 7822338331533634011208) (lf 106115691405487) (lf 106115691405487)) (node (lf 6241869909) (lf 693631314334793740) (lf 6241869909) (lf 6241869909)) (lf 3326231)) (node (node (lf 2886000675) (lf 12482723892) (lf 2886000675) (lf 2886000675)) (node (lf 112713432342723) (lf 134699301863432) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859779) (lf 7010528442413815775254) (lf 1859779) (lf 1859779)) (lf 3293509)))) (node (node (node (node (lf 548899) (lf 3539285) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 139650460008506) (lf 94569074278532) (lf 94569074278532)) (node (lf 8412670172895966150788) (lf 1103464382010146836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616103) (lf 101165405241370) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 9887797121270128132100) (lf 83571943735320) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 792728653582860428) (lf 954868679756480552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793849541) (lf 134702925807678) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007735) (lf 909834889216999492) (lf 1007735) (lf 1007735))) (node (node (lf 83418980840614172431630340) (lf 900825483422728199) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12013854871) (lf 954873077803057204) (lf 12013854871) (lf 12013854871)) (node (lf 9003002017000365523092) (lf 101164197412872) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2105599)) (node (node (lf 2214846487) (lf 8412616101106624823320) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421857) (lf 8412670172889455689804) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101321435) (lf 999876089399148556) (lf 15101321435) (lf 15101321435)) (lf 3326247))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 136352864600136) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453701) (lf 134702523662358) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498697) (lf 891800692518862880) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81605370723245044590002182) (lf 13422878792) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 1026943867054456872) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 6493884492663606050824) (lf 7449731147) (lf 7449731147)) (node (lf 134155586912434) (lf 107758045757508) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 10268893331) (lf 1144037459110920203) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751532957909018) (lf 1144030862041055284) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526426865689) (lf 1071931485487562760) (lf 66526426865689) (lf 66526426865689)) (lf 3383707)) (node (node (lf 12819095703) (lf 9371972893730832941080) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933327044768) (lf 8486529211176512684116) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 53332690051161) (lf 765693306419363860) (lf 53332690051161) (lf 53332690051161)) (lf 3326257))) (node (node (node (lf 13221798021) (lf 3162479) (lf 13221798021) (lf 13221798021)) (node (lf 10994520702000933650442) (lf 125358956118106) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 48933703852041) (lf 134700912672800) (lf 48933703852041) (lf 48933703852041)) (node (lf 15973761194) (lf 855774094523088932) (lf 15973761194) (lf 15973761194))) (node (node (lf 5435957261) (lf 16643981323) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681310224) (lf 8043618180232095678508) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 101553310987325458780586000) (lf 675614716802023432) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17181909236)) (node (node (lf 48929945329673) (lf 774702701744554008) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559213) (lf 9371927876426256826426) (lf 12953559213) (lf 12953559213)) (node (lf 122610379350171) (lf 666609717644263436) (lf 122610379350171) (lf 122610379350171)) (lf 3293455)) (node (node (lf 123705863905425) (lf 11543150636) (lf 123705863905425) (lf 123705863905425)) (node (lf 1613893) (lf 9372063008604333998182) (lf 1613893) (lf 1613893)) (node (lf 140752589652128) (lf 1071938082557329428) (lf 140752589652128) (lf 140752589652128)) (lf 3326271))) (node (node (node (lf 110511187370117) (lf 3539321) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416781) (lf 918828887084204072) (lf 59926672416781) (lf 59926672416781)) (node (lf 120410282221763) (lf 134701315129382) (lf 120410282221763) (lf 120410282221763)) (node (lf 1958063) (lf 909828290939273254) (lf 1958063) (lf 1958063))) (node (node (lf 1812111379) (lf 954857684640038923) (lf 1812111379) (lf 1812111379)) (node (lf 1466515) (lf 9150593961442522431532) (lf 1466515) (lf 1466515)) (node (lf 14698569875) (lf 6494001586253917896712) (lf 14698569875) (lf 14698569875)) (lf 2007229)) (node (node (lf 828750302635278472) (lf 837753097467363352) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953575583) (lf 9150503904843137646664) (lf 12953575583) (lf 12953575583)) (node (lf 6241820749) (lf 738667310608580620) (lf 6241820749) (lf 6241820749)) (lf 3244315)) (node (node (lf 15235063971) (lf 14227767348) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311491) (lf 1103463281961631756) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930430971973) (lf 792716003158392854) (lf 59930430971973) (lf 59930430971973)) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 119859653066816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 1103473178103300116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798886) (lf 828752502127362080) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 94567664820356) (lf 327687) (lf 94567664820356) (lf 94567664820356)) (node (lf 1433647) (lf 1035937872303685672) (lf 1433647) (lf 1433647)) (node (lf 120960038027460) (lf 134703328591940) (lf 120960038027460) (lf 120960038027460)) (node (lf 1007715) (lf 111063023091786) (lf 1007715) (lf 1007715))) (node (node (lf 954846693886673028) (lf 1008916274136809479) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101167016493206) (lf 1117002666804314164) (lf 101167016493206) (lf 101167016493206)) (node (lf 14161600663) (lf 7305793433487435923464) (lf 14161600663) (lf 14161600663)) (lf 17249018081)) (node (node (lf 4228112411) (lf 8265060162915189489688) (lf 4228112411) (lf 4228112411)) (node (lf 106115691323553) (lf 8412724216084984234060) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321423) (lf 675621313871790100) (lf 15101321423) (lf 15101321423)) (lf 3195179))) (node (node (node (lf 2483200005) (lf 3391845) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128487) (lf 123158993305676) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874311) (lf 134700241584150) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273269289) (lf 999887085186564128) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1695889) (lf 14228185172) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 1144039658134208552) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 5903624711100845686792) (lf 13893198023) (lf 13893198023)) (node (lf 958517) (lf 1071964470836396100) (lf 958517) (lf 958517))) (node (node (lf 1253527) (lf 10200973336) (lf 1253527) (lf 1253527)) (node (lf 103916399648939) (lf 1035953265466703924) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426767385) (lf 6051198665889813790732) (lf 66526426767385) (lf 66526426767385)) (lf 3260681)) (node (node (lf 1318945) (lf 426024) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 9371981933915436531796) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 101165002522644) (lf 53332689952801) (lf 53332689952801)) (lf 3473717))) (node (node (node (lf 581639) (lf 3342703) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 125359358771296) (lf 11611234467) (lf 11611234467)) (node (lf 13490503876) (lf 1103486373316771876) (lf 13490503876) (lf 13490503876)) (node (lf 7315693613) (lf 999889283538616356) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288604689) (lf 102258474024971) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 8265042159511796252716) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396644407632368042000) (lf 693629114774667272) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1040507)) (node (node (lf 84122774184073) (lf 954846689523728408) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956091) (lf 9150485886046581620800) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245001371) (lf 6493929530858903093260) (lf 122610245001371) (lf 122610245001371)) (lf 3227925)) (node (node (lf 1008894837821472912) (lf 112161729380396) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 55530505183301) (lf 1103466580228128776) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913024035) (lf 828750302432985110) (lf 6913024035) (lf 6913024035)) (lf 3440961))) (node (node (node (lf 900799099506311300) (lf 3391869) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532857727317475340) (lf 1116987273641295912) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698504387) (lf 134701583564842) (lf 14698504387) (lf 14698504387)) (node (lf 17114718415) (lf 101166210678822) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013707411) (lf 1144008871808172043) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461703204) (lf 9371981911925203976236) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 51133264076821) (lf 6494019600652427411464) (lf 51133264076821) (lf 51133264076821)) (lf 69826975096895)) (node (node (lf 10404368998033136959498) (lf 981868287690702872) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819325103) (lf 9150539933640156676168) (lf 12819325103) (lf 12819325103)) (node (lf 15101305045) (lf 765688907835981836) (lf 15101305045) (lf 15101305045)) (lf 3211553)) (node (node (lf 12013887651) (lf 15435874356) (lf 12013887651) (lf 12013887651)) (node (lf 112713432342661) (lf 1103472078054785036) (lf 112713432342661) (lf 112713432342661)) (node (lf 107598678076773038304280644) (lf 82470352125974) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162443))))))
set_option maxRecDepth 524288 in
private def p32963 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2de05b875510b620bc2c8479f8f3e095a820c061009201fa81fc4c50c6540f63aa80b6a077012477c47318e62024a81cc0ed019901ee0af807a8ec3216c3b04f7380b202dc02c8f72a06f03cc39750118fe61ce23a7c0b720221d3a81ac2a91ec940ce0ac81c8900321ec4005031856a0332813c0ef204d40be02c80b70e9e21e439c806f000e0882816c2e3019940ae07781dea05301440505027874e07723b2c76510f23df2812c80709b9408e03282b70199408622684d6a03f01cc7d6cfad039940760cf808701f21cba80dc0310125406615b8692a02f3eac3d05013895601641e09012a02b0164809c441083d1d4e3a980b6a02321e440384d8a01f01642208422a01b03a434a47538ea63eac03747598eb202da2cac7010b29402e380836a825b01640a6812ca0130b9c1c58366a00f16fc77450059f56202a801c74f016d0886110822890cb220443286a8a0030d6c1914fff80b208e401a806a9ffb0ccc1b34f8b80b201b47c587389ff7053406c823d05461e527fcc059006e114c0364ff7871a0b5a7fac5bf09b93dbe380866e8f2b01647d188330f2a089c00980071edd3e8e02c87410eda3e8a7f9c059029a04c23e9c85b0fa53dee05b8f7b03993e0600c80b71f021caa3f5c8690fd53fc60f982988ffb1f643fe47318e6202da7f7c1f3042d1d463a880b69f070ccc05b8f8302f93ba605b84dd1dd21d3a7f6c2bb0d193fae7e883929fd303a41734fe782d60cb27f2c05901a2023c0368fe39f561d227f0c0f90255094e19982529fbf0ae41c44fc78d723f1a7eec2d107253f6e1af838e8f8f22043e34fd98ed21e023d1c85b0f453f5e40887d90e993f560db8fc89fa703a414882e69ee303a41488f709fa321bc3ef4fcf8da23f36376886d110221fa3ccc8610f313e8605d80c11f411b4e35c84e30a6e15bc36947358e6a20527e5c8390b893f260dd85249f8f1b1c3684825910220927e2c2c91f871994347486f90e221ba3abc757016d204e44088129f831afc17583009f7f0bac17f4fbd8c6a3b827ddc0e71ebd222e446888b1ea13ee6075816300f53ede26485b29f3303947cc4fb583e2085a7d9c0bb1ebd3ec612a879f816e3e043cf479d90f21e727d7c8690f213eb63c08fab90d21cf27d3c05b0259071e0a681c68e5f016c39747c5911a1f127b1c6bf05fe3d3c36847af8f3e1ebc16a4f13808e3c4a3a3c87b0e8d21f67b182d48e0f21f438347378e6e222c7a34f9d90f61e7a3c6c05d1f4d1cc63a788790e891ca63c687950e521cc439c87fb1f393ea63a980b69f3b3e7403747f790d21fda7d3c1ef04513e961e084249f4701ac002812a8f5f21ec3d74fa1808e01ea7cfcf9f016d1da643487689f3f1da443487528e5f02dc3a9872f0ed204ca3dac7310f693e76004841e9f3721e43b24f99808a027a7bbc05b1eed3e5e02d803501b205347cac06b1ec302dc7b087389f27216c3bc4f9180ba02dc3a9872f0f22089a7b5cf6b0f193e3e0ce812a9f1b0b0c18f4f8b8e521d940964f8990f21e327c3c06100f51dd643d87748fe721e43f94f85816e1d4c39787f708393e0e3ba8f8190f61d427bfc39f07113df63be81c89ef73d843be4f7981760b9a7bbc0f91eeb02dc7b9c7530e5e1da40964f71809e027a3b5c76b10b61e4a7b7c12b00d63db63b28f6b90f21ce27b4c77f0ebb21ec3ae4f678e621e52110c795016e1cc43ab42198432007c1104f6583de089a7b1c0b70f5a3d8643c874e9ebf013404f408180c202027aec021005a085a43ec88b0e6e21f43764edb8d8e3b6a7adc325027e0bd418e4f598d8a0fec2c185109e873d0c3e246d98d8a1b627abc1fb03fa1ada369c507102a1b4c39ac73510e93d5609f831e9ea71b2431d86ce9ea31b1c7a34f399e721f127a7c86d0f7722043dd473390de1ccc3ef838e8e430b241c743278d821c8419386d88daf1b0438e86d69e9b3c1c0174f4b83860e427a4c5c31026220441b4f478dbe1c1a3dec7bd07221ccc3ef4f4591163d0e44687b89e830c04784c6ed1e121ef279fc6b90da51dc639a87709e7b014c10d4823911a208a79dc8231e7322344354f3781de0b9a79ac6c10dad3cce43887bc9e630b9416e80cc9e5f0afc1354f2d8b06101c24f4f2b8afa11ec24f4f298b8620e643788711071182e361860a9e4f007401584109e4b07d40f9834e9e470184076807a9e430d5c1a98ad49dcf0f2c7734f1f82ba3c7607d811c9e373c6c697843f1a551b7638f86dc9e373c5469884431a513c661aa834e8f9f21e43e74f1786ae1bea78ac455087a34b2789c06101d605a403e4f118012001400084ad087a10740968f0f8ff23c3642d876a9e171bb44208f0990e2220a783c1f503ee1ada782c68d0d2a0aec781c4c901993c062c084a29dff1ac42924efd8956136a77dc0eb0356058c0ef4ef981d601840b7807a9def12bc26d8593100e20ae43c882a9deb057407d811e9de7160425341e5817203040f141e183ca02ec0f04ef18d821b62777c0c703c53bb603080ed00fd3bae26b87f31dd321e44034ee7897e1202772c6ed071e21fc44087dc9dc707e41354ee18d721b44300886d107f220441f427b84f61bb43d4886111093b7e3568edd8b021bea76dc6d10e0a3b664358ed7911a222a76ac10703153b4e35c86470a721b52768c4eb09da00ba367c6b90d9d) (ReplayFast.packedGroup 6 0x21e47878132a20f00e402d80d3011e04ac3a2cf9b0e894416152838d06cd440e361821ca20300dc06d824908a601ba87fc5e90ca943f601b843b083e43ee808806ca1f3011405050f78046062a87ac5a921e713bc2b050f18362040c0c445d58aba3b522e7c5d50de2173a877c1a31f4d43b627785790b2e1582875c0fd21d306a40c450e781ae00f42478092a1cb06240c681070ac1438e137905ca09f17c482750e18c461ada86fc0ef03b9437611c9034a1b71ff420e4f8381120aac7c1479f81120aac199879e9fc3160424f4f6b888e18640388f6b04510eb67f0876b044d0e961d683a50df543662738510a1af1b5c19650d5857203bc1cf82e6a1a706ac0ee50d183d23ffc867cf6b044d4336257883c9ebf03a47af50cb80c606dc06643a187421bea864cfe30121431e22b806d218b1d0c40884dc8d131a2438750c381da420a860c6750cb142fe2f1860aa17b19cc32c5083808e420a7c8c2a903de02247c850bb8ed204c285cc2bb05cd42de0ae81dca16b12c43a7504580c64112859c5830df542c6199819f02f942be179834e86e30dc40664f0383763c0a3c5c1eb04aa1e2c1084f5989ce3d62856c5c109ad42ae1de841ca15319d406650a780ae1042852c61308651dfe0e480910e8e1dfa851d05b082942861148017083d427e15186170cd53c0e1638f02a13b178c32d509b8ebe1d2284cc76b0459425e1758334a12b3efc7a18334a127123c04850918b06144a847c5c103910e761ce86faa0c7418c39c508d87861042845c0090839422637986949fb33f647d34f7d907a3df23d7c0e30f5d421e2808114a10b037c3d7508382da3e1a840d0030eb541fe3d0819d01f23c5283ec7b505ad41ee80a8072a0f30cbc0be50779e0e087a83acfab00dd41ce26383c30865407e06d8457203d41c60ce9014a0df01247c3506d877a107a835c5db1dc141a626380cc8e170b1c3858388a0cf201c26b47af85421eba832cf0b0c09418e7cd812ca0c30f0c20a505f8ed23e9a82ec2a103d61ebe3d78254a0b70f241e386b6a0b3068441e505780d640867b68f8ea03f12c426c501d8e321684387501b80d6405639c90039f363e9a3c5c78b0f413fee0758ff782d23fd60238f869fcb21fc41d85c29f4b1e4c78681329f2f3ebc81a4f6f829a3e3a78ac76902651de607b87789db703e4099488d897a3dba444c059203d1cc604287308443017411047078dbe1c1a394c05f0e51221e0cb8f968ef30aac3bc479180ba1e42129c08904a5221606e9020910712bc7fa4881854a3fda238c08b08e1165625e859490f70abc80e4879896a3e92438c0851fc921a636f8eda8257065c095412d832e04b2433c1971ff52186256901490bf021480d485d80a6085a42bc4571e2901be02c806e80d70164035407180b201c2036c05900d901ce02c80728aa31b842a8454d8dc21532301c6bb0c05181635d860482fb021c0be422780ba089a049c0850125025e042809684ab022412a417f810e05fa0c0c0870301108602f8420883f017c20f408f810a023a237c08b08dd107602f841c884b017c212442380be108a115c05d045508be02e822e84530174114422d80ba08b2099c05b026504be02d812e8263016c098446d811611b2048c08501210256042809486071afc18143018d7e0c02182c6bf0609142635e85088a171af428545078d7a141a17fc6bf05fd095e04482568da31ae436847038dbe1c0a19ac6e30669154e37085528a9f1b842a7433b8dc60cea19cc6e306710cde37183368dab1ae436a45058d7a1412382c6df0e091c2636f87088c0f1aec30345ff8d7617fa300c6bb0c0101ee031807a908321c442048539102219a402c88110091e9e44087a6803321a400c481d90d220723c5c8690f151d7e434875e907b21e480147ff90f2215a3f2c8790ffd1f8e3f287e28f9b1f943e647c38fca1f0a3d5c7e50f551e6e3f2879a907720f441d4829907a20a240ac83d1029212e430884a90872184421484f911a214a424c88d10911f663ec885e906b1f6442748338fb220d2410c7d9104120463ec88108fe31f643f846639066198a42dc83310b92136419884c905f216c417481f90b6207a3c1c85b0f05214643d88508e5721ec39547e990f61fa23c4c87b0f111bb644486ec90ff221c376486790fe1bb2431c8850dd9215644186ec8d53219c354485390c61aa2331c8550cc5214642886628e5b214c33140198e5a0062395c72b003140d602e90349f1f03e402d8f8ea0a30654828505581ca01147c34fbf8d7e3efa7dcc0611f711b7636086dc8c1b1b0c306423580ca08d2289c6c50a2510ce033843280fb018403e408380c2020a308c6c30c21183e361860e8a331b1428c45158d8a1452288c6c50a21145e362851680ff018403f46db8d821b6a829c0491dd9414604380f702f9407e2e08457203d413e2f7802e8e7b1cf443487b105ad1ea63df88610f51413639185cca0970d5c14a47798112067c199877902f93ff61368fba9fc3067c02e8fe08fa3013408e47a38ed21f423bcc2570f461de27b2cfa30fab20cc3ea43b7855e01740cf8ffd076e3d923c8c2af033e0ccc7b2836b076f1e4443487d0875f0edc37983aea0930124791407b808e01ea3b9c8790ee504ae07a81470255411e0158416a08b06ac066504383e208723aac42d0a4d)) (q (ReplayFast.packedGroup 6 0x4a86030806700c6335406080230346067468c8cdb067b0cf40c4509b8072034c84d529f8d62145a94ec5830a314a6e15182a919fd0ea613a809287430ea41d047358e6a1b5294cc7c306094a5e3688f4f06014a5606d823d054620f47ba8739000a01aa928c06700c24a4c78d9295087a34c275ad2511d66116c75a525188a24942949c44525254a5603380611e3634d2949c441088e3b22948c1ef04414a3e8f78606a51b019c662478d85521e32868c23921a14a0e4458fc6a4ff139c8ba526b829e065c0e651eb8ade47aa8f9d1f31f81330e92e927f198549462268ec09d871a741804cc5998a115c22c8ec4998b3b0422d8ec29987331403380612506330a44ac17111293316662844124a11c7e38f8f34998b01849358cc4a5171fe43fb8f0d1f5200347d352898bc21832687c6b10a4d33f66878cfca50f0abc3ca52198e4a4862942c7bb06094a0e6e5845b1b914a062c19156a4ff008c00d8124a4fb1b0c37d527b829a367a93cc6c70e0549de23d8654a4eb0abc7cf527386be3d42938c19d1eed43de06090f6a4df21b4936c7bb05fd426e048909b022949ae0338061199210fc661510b802e001c88552698906105a933c7e90e75480e32f9202a4cb180434f8854a4c71ce43f9841ca1fb0ef487e526180ce018c293525fa3de0bfa062c0c50182019c03192590b654976033806324b7139c293525989de149a92bc14719a1377e6ef814d02a636726efcda30292377a7d2cfa5045d49561c792538fc6224a687c2371a1d49462238dd2a49f08fc677524d85060b9a925c3530769487e90f8894a3cf479c7e05249847a08e472552478bc218ba8f1c6f723c5491639f87f908821074004806ca20b066488247298e5208a2921c3bd08721072920c1e9056208a291fc4d720eb41d4405523d808a039403e523b8fd6200a91cc4c7086548de38b8688a46b17a43155233893248c61e284808abb15740c8500b834e0acc8054edb833a3b6a917c55f1dcd43d60d1813288e715f423990f4a45b039403f47a584aa1e94915c7d90cd548a620680530c1d489e0e1912da25a1b52912c64d0d6d488e2d087190b9945fe1a9917ea44327f44a7810f1499487e454810f117d487603280cca43721b441f85fea4330d4c37d52178cf21c3a90ac4e70d6d3c5e3938f16a3d31a6c34e91e8a3cb0de48f25213835a464a908c6c70d9d129623d84a4a41f1784305516f8c1a182c02b916ea41b178c12d8656a41715b42c4854ca4130fcc202802ea08f007482352078cbe082c16882809e131afc7845205885a18ba901c20b0c0d4806358860c877307641dc51ff8d5247f640a8504a3f7199438251f98ce21a3a8fbc86d0f763f028fac30123e71f0c43b8f3ea3e318048f7c8430f7d47b62bf91569b0f09cc1378d869e133c247df4e4d90da1eec7df4d759aea09c472651eb89c6141a8f4c5070602479e3e18816a3cb1c6c38951e3a2060a6a8f0c863108617fa8efc5e10d6d47763718852a3b713bc2b351d9806201b47f1885ea3af0d5c17083b890ff21fc28251d58ce61a4a8e9c83f10a61a7c30051d1857a07e411a51cf88a6091c2fd8a9ca02b40547fc51cd856e471a8e5c1ff04021ada8e4c08905421d5a8e3c1f10469471607783a705cd470e30d8422a383022c25a883ca37f092473f51bd855e069c7d451bb82a204c28dcc5bb0b2546de0d98347031146d63658704a36703bc0d680cca36303bc8d7c1af019946b615a8283235707cc13551a981d641ba445c88b10d5469e213802ea343018c8d051a5890e12146a550fba1f610728d1cd5302a234e28d0c0670a51467e0738d50a2134424211519d8062121c048519b8a9611b28ccc0530245465e15c82e6a32b401426c50878082421a8c9c2bf0199464607a80f91a7537de06e8df69eeb016c7ba518f81ea417e0ce905f0eee05f28c6c057005d462e38c870ea3130a840f5826f04a9461e25d8615083d461606580bf046a007c03f4419897e10627cfc1971f3e04c28c1c3471e5d460679987dea2ff0db4179834aa2fb07648bdc57f0bad45e62ed8600a2ef15fc37d51758afe1442093c0fd03110486093801d024145ce274851088330f2c219440f881e008420c471d8e3a1bea8b8c051093245be1e2841090ff205443f516d8b1215b42e2516b8af613a42895169902620fc2ff86a30a0912562bb83e30929459e2748516a2cb0d7c19c51598afa1b1c2f1847b0ac2456432a51638cca1c0a8b0c40122bf139c28a515d81de17340d78f04a2b71c8c2eb51598cca161438143c78d6218343058057078e10428abc4e70a254556203860ea2a711ec8765151827e0c728a7c2611e3145362f18654a2970d6c1a651498afa11ec2b05147906e170a8a2c13f0a49450e2f3802ea2831bcc346513f8d8e3cfa89ec2bf071144ee0e185c6a26b44d4180513987ae17fa89bc5e70bca00ba89ac69d1e7d44ce2778562a05b0b6c816513186aa1bea88dc56f223544be34080cca25b3f441c8512b8d56195a894c2610cad449e37686971e7d4496130834aa2470bac19d51219f9a3cfa88fc827223b21bc79f511b89c6154a88cc05d0ff61fdc7b38fa9001e08a288bc08b096e20f288ac0e70199444e00e8216a2231be424f510f8afa159a886c0530439362606e80d101b63622885c41f22134044037487980b6) (ReplayFast.packedGroup 6 0x4a6437643d3805a00841e9530d837e4c329bec2c90d2933561a982f306da0d321e9c3d3078a33529bdd37b147615d4525537b8aee15cc51f5379809e02829bbd02d0d294dce42288470f8620549b98302a6eb0b2414a51e98a5e141e8f48506a6e71a9c285537189861a4a9b7c6350da14db632e8fd8a5db4bb4285536b8d7e44829b4c45f0096119a857c18b215d4d9e179936587020d2a98fd31f03154d8e78c9361869606cc0c5535f9e1618029aec2c70d254d6e97188b0a6b3191c31d8abaa6af0a1434953558b06101c28853538d363d1a88ec7c90d8e44729a8c0fd02394d3e87585d09233009c48c534d83660e228a3c825228d4d2e015802102454d260858300a68f1b1c3694feb9fd63cfa9a2c5230d6218aa369c10f0da54d0e09f8528a6830cb462e533f87061c5299ed02d0d253d0e7a190969e730d7c7e38f39212d4cee40a88449e9f3f047a78fc6a6730f4c1e2860aa60f08040f9860ca23f1b1c297911f264922469838890a66f13cc01753358d62148a7a2cf450e094cce1fe920ea66306c4081818a8a0f3cfc43687bb1026141a937d26f0da94bfe36f92fea65f21b436a4ec390a621544368f331d861b42996c38106391cc606b8730a657043c4aa53298de21a32993d28510d94c96271920a9e77138c90586c71e754c8e01782fb198b13cc35b4857998a215a990c35b25054c7e27981410a554c760878942a6371ac40a08108a63313cc08453178b124a0a98ac05704394c4e8c08392a623038c3a7471d8d821c72987c02104394c3639185d29e773cec368530b8e4a0b8434a483990721b52891d1231e863efa984d02d0539222e4458f3ea60f21bc7e353058d721af459a530383520332980c2e125554bfe429886d1f8d3e7e02d8f9ea5fb043c4a652fb8a5a14bc51b52f98a5a14bc5c646cf90da1b3a97bcdbf1b4616fc6e148b7804e22da48ec02712394bd607e8124a5e706a40f152f185821a4a977c2bf236e06cc01180cc8a0f141c976c6a706014bae36f86c722413f367e686d4a56b14b42978b1e930f14bc2988986a47f037491f52278a7a489a7b5c2411ed53e0e0cf8f828f3f067c3cf488981ba222208bc041022d491606e92b48ecb03643b24fd98c6a3f623bfc0d30efd361e06e92449aeb361c6ba52e989de45128dec05d237940ce06c9032a37312bc8dc4879834a21e21d6c2af07594b4e07792d2875300ec1d444a58afa129290ac6c52429470e25d91c2a127035c84951b3857246ca82fc0f920bd4b5e391869484a70aac129488381c2220a440c0df110116560d3859490e300c443848698d7221a2954c4ab25514a8e0da92a299b706d466d521b81d2486a8ebc72523ad04ae02d812a90bf034442f471b8e364b5a2aec1b50ab9485e38b9216a45b011491652e7836a1752771c2bd1dc54b9630d8728a5c7021c0449122a5c3132416080cca5bf083c13f52dd82160c1296dc5970b994b662749174a5af0de438851798c72082c32f9178822f140408b52d58052007410e52d3874e078a885c011083908ae885822aa5a31acc31752cf8bc61832966c14d250d4b2e06d8728a5931ad418f52c79eda01b2962c3bd08411ca68858728a58713240dd870d0b654b062d59132a57f1c6438952bd80a6049295dc56f0aee28f295cc57f0a254a4e07785ce9d6b110475a4f1b8bc218aa662ccc51e35215e6628d3110ae34d2662d29319894ade290831e8abb041c2ae52b588ae170426e476b8ed604c2959c1e9055e089a87cc0e521f14ac602380fb02be047a10dc1f30435049e0da8126a55f1adc82d92ad8bda00ba955c7250d254aa61df848508d91d960ce814d0eca3dba85bc1ab01ce42da953c043089617ec1f452a58e1e0e22951c4c10abe16ca950c5ef08f2195294dd29b2542275c10689e6a543082410589fca53726f44e7820f137d4a36010811ca503098414a5251856e08d26dccdb9198241246d3521b850e4686028809ea2e31124247803d01ae12b41de92430fea1fdc3f4880b07ce14c426b51038fee107287bc1df1e2e0772840c65d0bfd3f6636485db24361b427bbc5db0c6a1b44436883f10ca1b942ff4d278b06145a68cc56f09c61412686c7031db23cfa3bfc0390efd340e08591ec99f71ccc36a4cdb8abe062a66ac2170c1d330e0e4819701ea3f62013d251004d32e638b86fa926b1ad4191492981ea3e9a44ac19b03910eae0d28fa6804f4a3401343a3a2d6104219ec57d09450cae033801b004a440c632402780c2019c66180271a21025e01c80d30121009e03380611a560184033806319aa10d406080b9004e006c0a5892909f214b428085331a3e104444a80970b02078c0ef832b1269025e030806717da025c37d83ab03ca172c8d0409780c2019c0318cd501ea019467d80c100460e8c9508fa70ece3e7404b8cdb03120cf419783411a32340c15781ef04ad025e030806700c6335407a8fa70ece1d1c013801b0822120c0328cfb0172021c04b8cb922e2027c6938d29051a0a4c2558d0d2536038c7bb40978072463c04b832f04da0d62494c06100ce018c66a814b021624a48408cb90172006c0509281117d2256030806700c633540a5810b11294206030806700c6335407a90f719b6067484092a29253019c031916b0a52165c36b89290a7224ba951c03902290cf606080230679))) (q (q (ReplayFast.packedGroup 6 0x51861af94609d770d6c4d84eab9d763aaa727c5b3254639260dd834c9b1739247438d8b04e6393a724ce4904de09d46c04e499aee09c47244ebf86be0cda731c7011cc5171e2b985c69d773aec3808ebea9070c6c893832ca9033434a3fc4ef0d6d49ee065927aa8fb0ad415d8656a8f7178c9448671235a195aa3cc2b504d551de1ad88689db3178c3068ed91ef3015c3054ea5818e3de23b2ce2f1a2a3a947508e171bf216fc3b2527b817e0b9a849c03d2125444e01491129bc30f140174da59bc2369493d8cc6a8eb19b43ec87d6a8e73e9ca38c00d107951be170829ca8db14bc4c64de199d2335c0a98de099d3051c0a48ce8a8d7162444843d187a212023dec7bd05fd15263e388650a920cda982c6bf260951a609f8f55063a519e1618234a8cb1314219546386be0e42a30c9b123023efaa2fc5e3229a196c0f9929492b70ccc4ad545da4721a42754cea50e023aa2924cd0d0d6d342e6858cf12492390aa2dc2d104f1092e104824aa8b308247df5457837614a255acab11a322ad2a1ec30b0a4d344621f84591a214a5632d867704d52b7656f852f15b93b662f1865b1fde1832686c2f51a193b3e03280c328792b865708af70a5a2bc2766c13702e1342ea2b8d0a9d5f3b3c75787011d99343617b802e97670b1411a4b7b9766264c29e8b7a976714dc297899496d71b1c76c4b598e061c243658b5906be2daa59ac6c71a19266e02e92948a772cd44cd853b1765515e121823719f1515668b8e91047a39faa29d2091d2b13cc17b86b697a316144484b1f97a23a5458f5451a58616cc0dc8322a89f04ec0b8544d85d649baa25c13f0641512629186b506352f465ca8bc10a5a2f4274ac5330a5e2e22747ce951d1e0e34717544786be0cd2685ce6d2492342aa22c0550245510e07f81010d6d51060d68388a87350e473682411a150f5627883d49e873efc1af8f42a87f39347e351478b12451aa1ec06301820e24190543b828614aaa1cc23f049233e2448c89124f10dc62d185ce86df0dbc1b851f1841e47c2a1bc97d0a7e2c5a4b4d4370a6614dc4b4543795ba14fc4b5528fa51e0bfaa1ac46726d23e1a9f5c20f27d54e56196831e96ef0f8c5bb53938b42485a929c20f27291eae9c98ac885031eac1404705a4a61c12a19c80110114c362c2930c96ef0f845bb54318e4a0ed292fd25f0c0150be35b92ad8bd64ab2a16c53712c150ae1fa85169083197c420542390221e128a5c86d10d6209476b914b0a9d222e363888a90831aec107885510823ccc18282ff02161a94a118516a853015c83b4bb5885a117a43fc52f0ae61aec5da885310fe17ec997542781c613629cbc717272d509638b8710a72f19e43464ef1841e4e5c568432986523bc2a11c3d70c0950863a8880125511c1e36587068f571eac423495984162562a0fc52d07c23462a0ed1810601506e2d784290a5141a60339068a833149429384c50b65505e02681229db33cfc76c87048a7714ec5bf541589e2109c1ea52eb8d724baa8a3c56d228e1532a09c4f10d6d3d267a48d18a8230f5c68c540fa412182aa06c3290db5502e1eb860aa81319fc3465407885a119aa02c5372741500e2f0860ea8030c948a853ff885a18aa95ac5850e25477e0e183929e533ca479f5127827e0c8a890c6c323bd2ed689387c305fe1a8434e9120966b2cd44cd4b878a5e14cc29b8994966b14c429a8b86963f2ed429c8b8096372ed429e89aa93630b441c749a993522c7c59e852d166926a64d492b50a722c5a4d4cb1b0a662cba4cdc9b1133614b44d453fd9d9238f42df8ecca7f74fdc1a54fcd8d723f329fcc34d27ef0be417d802e9e831afc7a0512790ee449a9fac34b0c9e1ada65cc6c319714fce36182f90bce1ada9a4c4e10d4e4d2292ad2550e094fc610482fea6934d2428b53ef85e60e0c1a6487f8dc221fa9f6c02f05f24aba9f5cfc727d33b8443686a524d9497e34e925ea64f4c9c36a53e78b06144296ec10b22ad38d696e916a9c6338d43808e30a7cb083c1068a7aa2e715ec8b953e38bda1ada9f0c20f041a29fa9efca630ada296a545c64315154e7e9cf80fd069d4f764fd856d13f14866362858324314f6e26885c2a7b329942b68a5ca7af287c2b68a20a09b15fc82653d58d660d2a7e5cfcb1e7d4f4e1799214a7a3190c4ea53cf8af613a4288916b078a015420953cb8d8e4f2a9e6c57514c14f2e3648a6ea793082455b51f1a3e20c129e3ca450aea298a9e2ca5f0aea29029e1ca650aea291a9e0c9fb0aea27d29dfc57b09d2015c0298516a2973d440bc914aa77b0b4477253bb8d7e214a9dcc20f27314ed69da8a488e671ccc36853b79e5248429dac56d14954ece32f8852a3fb47f44224b9b8ade15dc5cd53b18ade15dc59253af805642ba9d6c52d07c214129d5c7230d194ea602b8414a74f1b249b5487f89c621fa9d2c3e322d14e8e2b7857314a94e860878506a73f0bcc1a7936703154e762c085cca7371acc315539984122aaa426c84d0ff54e5e1068a80909321244354fbd8bb61b247de51438c22183420591428e430d6c390537da6fa0e4a9cac20d14f14e4e1058a84a72319949c24fed9fda1a529c7c2f3063d21fe35e887ea71b043c4a2538b8ae627ea9c4c12118394e1e2168522a6df1b249b7538585921a429c1c7250d194e06297936aa6ff) (ReplayFast.packedGroup 6 0x55b602b9554aad71d1c04b556981360a72ab3c4ad1dd73baca6855658932105aab1c1a31251558606e90faaabf120c823555d83a2168c2e852378b5e48da97ccbb925f22f2aaacc5332ab12df65c292f916f9556e377868d1fda2d143568f05019a131c29155598a722ebaaabcb451255555636186c520c1554e3778f04aaa31ab40d781ab0a49553e2cf85cca4c32ec429e89a6a2bb1b043628a50935f14bc29b89ae9f7329445dec10f14012ede356813d0a4a06bc0b84b458d5a4982495c6f50dde24aa4dcc37d0d1924ae96b915d22b5238e471892b137214cc4e286c3139e18d449789d0937324ac36089d29257238c49586390c8619145568bb7137224be355842d0c561ab429184c90a4e06e4377867d2aa624ba4dcc6c11372043c5a24bb78c72190c3228aad0d8229b4356842d2a692ab63608a36936b19f4347492b91c61b0c360892b0a6629a2495c6c30d8229a447186c30a5e18f429b892b155a28cc03388e30a6e18f436186ef0d821b142168bc9136a553c2d18f04955b1bd436186ef0d821b14556842d0b9a2f22556c6c3146524ae3618a330d5a148c4958526925f018c066492b8372018c37a86c30dde119c9b48fb90bae26b403c8f0491c71b0c35586ef0d821b1435688e3125e2ee4495863d0c8e2edc5be95512aa924be35586ef0d821b1435686390c8619145de892f2aae2dfa471c6c30d561bbc36086c50d5a238c5558aaf0c8218d454c8aad2aaf10b4aaac5270c56148c0dc84c90cfa0334aa9c69501da119aaa8c6c30d8a2df42168bb6aa9f1bd4377954d83ae175aaa5c4310a5155262f48656aa8f0834a1f554586924b9c9fa55438bd21a0c32b537584a24dd2aa0c6e31dc942561759094aa7f443ca4fc1270ac145a6107925e9ca33944299949e8d9f45a43675529aa52455aa9ec20d24bd54ee07581dea93f14444d14e6fa93e00ba1bec4c906f9394629984e7134539262d887129c8b06d47244cfd89de0f4267ace4519fa33d2722ce45047a08e47284e459c8a090c73741cb8b7e072aa9cc2a1207944360f8910ca7d71b1c32f93eaaa6f139ca9ac13f0a4d54ce362857b0df554c62c49278aa5f15e40c5523b8df20a621f4c3bf08de48ec1f4552d89ce4512a95d1ed0afe54a602a8510aa4f17a4a43410181fa04042b155258ce243fa116c2af04594b9625d92e4aa4703440374e91833203843ac4e4b9c96395474882371cfd392e7258245047639b2725ce4b047e390a546cabd151a083c53f4b418412082c5a0550d806a5432a90c24900e5547e01a806caa3b3d5c11a551b8062023a132c68704ca195aa8cd1cb04d5545e260855f246143960d9834721c954562609230aa270f242095511a3963cbaa87c2a51ef55436121806aaa171cfc40f8540aa1300c40365501803a5402a83c1b5031154163da88809ad702240438d6aaa07182410f55018056104aa7fc7f10e9953f6024860b043953ee51c8a310b1228ba847c0e1211d53e6023812297932f245db852f17a553de30b92410f2e20d432442218022005c11054f5945229940e18954a15b10f485654f3897a12c42e146218c6a1882a78c47b221d53be2bc859b0ac553b62cc85cca7d304fc0bb525fa7d21a6492f53e9a7d21b42835c6c920d553ae33c862a95ab3efc56a54e98956136210fc057043d3ed621685e1241e4a242028fb50c5d539e2f5842f0c5d5396260848092e71ad4292496fa9ca25bc297896a8a632bc457b853112e5539629e853715d9538e2f4862ca9c34dc433a8654a9bf073c1bb83aea9bb13cc293543186ae0b84a1854db80ae378266fc0db01c6337a965c2a325953dfe0d68f7e8ea701643a954d98dea158aa48c03301ee03640bf949100d9535e24292a6a9ab12b492154d3857a0332a68c4b307821072100c26b04021952819c5bd033640caa67c1a50265533628083e6a997025c3a2812aa993178c32b54c78ce6195a95ad2b50b8953161ad92b4a987036c03752c78b0a17123c5c0d9025600cc96345f58bea1e2aa60c5e9225152fe2b991e8a97b15d442954bb81c60e4aa5cc46b0ca952de1758336a96b1f5441854b38802182a785cf0b210152c609281709f9715cc2978fcaa95f1acc18f53498f761b8c175884f10a615ac9a4512586aa4492a56c401241d4ed63148bb29b0f12b46c353a3a7464ed2940c35525010ea606a83a896af1b7c5ab5009856e4022446c2b311193dde35d8f76a4eb017493a517d8e4e45f2945c05b251543ee226803700d904b60a68d8708823c340968015000a43ea938c08724e14ece0248f4ca6274c4c7e051d38d764eca16fc6bb23a50b6616f82d9019952ae2b88854a95315fc911512f80aa104233fc67f225d50762d2923686fb0aec8d8437b86fa0dec0664df9a83a518a68acdc11a2a05246fc54a78832127aa52c1411a1d528e0a0852728ca1492a50c141063d527e6868cc4a93b04fc8a2949b8d6a0c72a4cc67d0d21525e2f283f90c155256308860d0bca1042a49c6b3063952463ba873a9ccf138c2854e6383760e22398c03b0e61396672c8e631ccd523e2f382130c1951f630c8a9ea7630bcc7aa4f4586be3d147df52578cee51f43494b2da7622cb42b88b229bbf377c6719257198152361758ebea917340c7e04b578dc21b8c5ab548987f213ac28b54878ce2195aa42c251212d)) (q (ReplayFast.packedGroup 6 0x310c0f4823b07591cae16d8029046a1bbc17082e3003a564426a868d00fe1b0c96a80230d5a238c263845d019a24ac09e85251942420c62e8c890bf61caa471c2e105c60074ac8813709fd1cae36186c10d8a2aec5e4823b18f113565f786c50d861cac8238483003a238c5ef82e105c6564409b8bdd028a03cc01186ef0d1a0df45f984af034a3e9c3b7881109aa16ec5f8472b97be0b84171801d2b2204dc5ee805b0d864b545f1814501e6008c01486ef04da2fac0218bf50d1a17ec1be8bf3034a3e9c3b387470f12439c5ec828717ce02240f5872b04220ef411d8bed276a2f92accc16b2b2f2fc416c8bda97bf238c5f082e105c60074ac8814501e6565c07d80fd17ba2f7c0ce8fa70ede2044acc80e109be17045f855998056007436186c52b31565e17082e31942565aaccc483082e2fac24780a117b1565e5f080e1003a56440a28bf3110616fc40688958f062252ac8cf872b1d5636360806d00de051412393409943008c35786ef0d5a3c140dc81b5021132767eb84d8977b0b8c21a88e3193a2ef46548c9b1942111cab98beeab1747448e6829a977b5644ac68c9d11c610d437a86c30dee1bbc362868d17de326c5de840f2b12562aacac6510945564e196831cab23238c654558f8d820cb45f451e3805a00848f147458e8a04c2ac6c8e3086a0b8c03f804b193632764718ca9089e329a471c8e30896112465648e3886a327491688e32b12327c22c8beaab130144aaa48e391c610fc22c8bec993b1bbc34684350dea1b0c37b86c5193a103cac4958b8946194414d4c9d993e115464e55898dea1b0c362840f00ae128c1e28414ab0f0374a8f90fb18c5538e33894e2ab0b005420e4cf199e2395473f82391a2d33c6ac28241047633c2ac2ce43048e33e2ac1cf1903660d2aac0c1d10b9d55fe0e885d0aafb2544527810f13fd5156a1c9454aaf306d42ab818ca6574cac5014cf599ea24ea67bc573139133d64e681c3138533be082818899db33d467b8cef19d933de67a8245048e08ec67b55778cc209faabac441086e3492ab9c04b00fd155624b85552a2953ae35894eaaadf100486c556d8e2e1a3241ac2ab1ee9192e018864b2a4620d43a14df985d637e2720c6f31e6933be1208249048e390265bc7f729a132ce6778cb304de32da677c27104e633ba927cd3f0bf6352a676d24f19d9554e3fb841eaaa31ff4748554f8de23cd2a9ec6f90de60ff425386111ee21a529abc6f30ce64d5ca63529f8b06101c94f9154a90f283c2b98a0aa7cb00ac27a910f2a0e15829e4c355050e0ae41a781b301994ee6528857314c54c2637592fb8c8654f2936c57314994576506856f1415452e506856d141d41ae017818727f10bee2f1802b04c20bec894909d1e32130c0c384809eef09841aa92811ca30a6c07480a0994b179c1099154990b16ac387470586be1c14a3148e397ea238c6544bbd88a611642238c9b2ada32824c6c525098a149a4aec4c72089238e2208ca485b3238c64a898d12ba0b64aa892d2967720fc566d26d0d4a180a4c4c4290a4d24be32e925e85b3257416c816f125e26240a288e317ea30fc642803301ea036c03687391f3604ba543c6af2366408c191492f931226344ae82d911c61b0436286ad086a009c4d495510a4e1494262892f02de2fd422b8ca894f303d4097492f82161bdc0ba80eb245a24bc03f8c5d0096322428093090661269e2908460931b257416c88e3131a059464a499994d608344ea498d92ba0b643568525168a075c0e8955293171264814498992ba0b640b288e3192926165438b3b04162b324bfd3e527922bd24bbc6a505fd257616c810b12ba25a609f8170866325a436186c5066229e24b4c6c30d8a4ee24aec2d911c61bd437786ad12ba140464a8c9f02ce175c4b4845d0a4d25a636092fb14c614cc518495d91c6315cabd895d12d217044718ca892bb238c62b8c6f05b20514471892f086a32540b38c3f02561dbc41085410b8232a2497c6c3009208740f982190dee48b4829829889ff1ab42934331841a2bba16cc8e30662055462b833111c613fc29b8b450a7a1bdc4ae9055235203ac49789692aa2553c0ee80cb12d60b6414e496b8d864a6a4b4c6c30d8a2ebc554820d165d2576471833102ae2fd2497d1a918dd13fe5de915c86630cc436089528663238c36186af0dee1b04362895d12fa261c4c189810a0213ec27f85332ae625e44c495770d8e16142cb897f125e26147e392831eee21b48a5882512ee0cc42a7495d91c655e44ae86c512be083437a896907ae25ac4d3892f132614e4aab8e5092d71aac35786f70d8a1b249b7906b1ec621ac32f82eb1dae25ac4c6912904c21994339834b13560d6c8da49698d8a257c1068969134e1b24ab786a71ec525a6362895f0d5624bc4c98539134655cc4d5954727d62634a43896a92bb14cc27d85012af2238c35586c52afa55d44ae956f2a8e4fac4cc898b12d2521e1309486aafb55e4471957d09f61404ab7892f135d55f627f84fb2af2238c35786f72ae655dc2c28597127625544a595471f8e452c4a0557b8dea456aabcc6c30d8a4882abbc6f50dde1732abac6c516f655cc4ce5011a02253428b4c65f22d155ce37a9222aae309848bf556f8bb61b243688f7710da0bf441f8602aa9f1bd4377954f01992ef636085371779) (q (ReplayFast.packedGroup 6 0x21c61238c9486571b041708c3b177a09b41954463848e08e463d432b90e2303a012cbbd17fe03742318bf30506478c4c682db05c230bc61c81451806009460490fb0e86204426c84a9095e12b4609832b2361009661786ef0d1a118c5f986c300ae08740f88c0117fe1bd4362828323c6105c251802505c230e40a280dd131a0b8c16d84c3182a411481691b304822fe40c99287180d300e36186c50906300c02b8416980705146018069181200dc8958469182a549c8e692391802302c0f782a91ed530be5ff846317e60a0c8f1898d026a0b8c16d82e104da3114621848f185e05144384c2f8d8230ba621c0dd0d821b148ec885f028a1d3419691991885311606e86c30d821b1402b84170906476442f81450e9a0cb4a228c4391c620440a484d9186e12a48224c4181a247625ffcbbd17fd30ee0a2832d191d2ffe2318bff181d30e6360832d18092ffe5ff8bf2985f0cb46444bff80620a0c1369527239a31dc6548c7f03de0aa41208255202e548a5f9c46317fe2ef41708a9b028a2ede136887095371b049a0446385222edc2318a9b086a1134ac48c629537118c0338bb715360a441438c5b0112263402c81350d8a0b6c1708bf1183a00cc5f9801f2256131c1be93b518de44546368c592b1a064c25782a91ec12fce14882e3014231bc2318067176e2a6c148898d026a1bbc1708bf30d1a12bc1be8c6c88c72edc54d829100d204d417182e118ca11046378c2f08c62ab63618aad1466190c4e24c2f888212b4148805120522fce362848309b204944058c1d1f5600ccac64beb80a21b0c3628bf297cf12145f68bdf901220042374bb7852231a254dc29101ba31a24c6c2db05c2263406c80d118923f4c5fe498d977a2a6c09a86c30d8a0b6c170826d131a31a464d8c531fa60a0c02b8bb7181e478c93491d8931b2a6c09a82e104da2fac5f3898d18a22f7c604498d8506478c36186c10d8a0b841368057082e120c6178bfd131a4762617c6c300ae08740f881e70d8a0a0c8f18417090604d4170826d176e4af48ec8c0318022fdc154803300da1ce4613c79d04a9303625481b520592f9e5ff8be710e12fee02a812497d72a6c36186c50522318c0288beb17e70f14ab24beb95360a44631805105c231245f381350d8a319c5f5806d0066049460e4beb89561d0c408924518d52a6e16d82e104da00dc54d8beb052231a42268be700da3eac3a1880b17e62fb46334bf385c20a445f3806d0e721dcc634828718b604d436282db0ffa20444418c6d09822fcc5fd8483013a137c26c812519b616d42588c1d188231c482892c30666317a5fdcbfb18dd2fce2a3855f17e631025fdc4811dce00b41dd8c652a4e08d4256841f0c3231625f3c6c117cd2fce0ca86c5292230745f8c04d02492fae13682e105b62a6c01b83d7026a1bd436284a717d6303c5ff844d05062edc8f1806d0e8620444418c13225613245f68c0d0902151c2af8bfb032a524495e8bf697db1214a744beb826a0b841368bbd006e1b045ef8c6921ce1d247d5806d17cf05149a04bdf90e22ede362814502a646644714a9b806e1b046248c531fa611345fe90e70e923eac036898d828a0cb4627492b8e022de209ac6c30d820b8496a8135125603ec07e898d065a05ac0a28a9b18d630c46208c491f1e1dbc78688110e7e31a406c86c30d8a115c2e095872abe137a54dc92b0d820b844c6832d02d604d45f386c50d862edc823801d0056105449586c105c22634196816b086a120c0a280fb026a03cc54d951f0e721d0c7cd8811025e30bc61d85c109bd2ede09a803505c21b044c6892b065a05140b580fd01f62f9c5ef8bb7048e327a5f3c0dd01b2314a5efc2e10d8226341968145125605ac07d813501e61bd436186c515361144a8f87391f36456c0978c3f048e17ec5558abd0a5e2ada54dc2e10d8226341968145125603f407d8135188e2ef461e90212a3d2a6654c852f15352ede62290571871263609a898d01ba323a4c6c92b01f630dc09a82e105c61b0c96a8c5d006a2edc011902d17be313c0a680f320c626325efc4a917be05140f18c9117cb16d43958c8e97bf1b140904bb792561b145db814502412ede0648135004624ac07d86c325aa317407e8c43176e46cc62780d9186e03cc838898c976f1abc18e492b976e1b04170892b065a1b0c96a8c5d11c61b0c3629221127e2f26106893a976f04d417086c112560cb447182e30292054c61b90d3189d2aee9da868c931b2ef4a8f492b828a24ac09a80690d864b540798c6b006a04dc0ba8c3d014a3e9c786873f177a01c41238cac814b02c405281a321a2325c1868c78925704d403480230d5a0b8416c88e3176e04e44c6902c91c71b041968c228e57037486344d585b2308a1d6c20d157104d6171801d09aa01fc170959100461aac37782db0d1a0eb433d80cd240a1bbc34681350d5a18a429343ad85c20b6c171801d2b22135401486af046a0eb409b831f218630b416c8cac875b0b6c01482350dde0b84171801d2b221a3436192d500461abc356872b075a316430c8c65098e033409e85250376449a1d6c2e105b600a411a872b05c60074ac884d5075a1abc09b831f2186238c30c8c7905b2307a471cca305b2309a1d6c029046a1bbc346814500461ab426380cd027a14940dd8ca1036a420c61b8c75190e) (ReplayFast.packedGroup 6 0x9b431482c502864ed40f88193017606d428d951d192e31ac6238c3d055609bc1998edb19061e8c804474f85b218a41628143276a079c3a781b50a3654746408c97188e30f4444d07f04a51d3e16c8065026a0f2c3148143276a007c5a281f103ce00a4263864d08321b5c21a81930e9e06f477c888912d205140b58469246613fc6978d1d198e341c6998cd7197612bc06b8bda89ff01646208d971b2a364c6c08d6f01ba13fa5edc0f5106925a677c80bb065a048c1d3904b013e238c4b48cc71b56090c6dd488989de5364a40474f82861d3c3bcc4ef0a491d3e03281350796050c9da801f168a07ec01486d7074206a444443a18052007c05d8f870d2a3d6c3a78ea485b3019409a83cb0c52050c9da801f168a07c40fd81e70052131c20c86d70176199416c8a870d5a13bc67e8483273a1a541d08f5b1d4a09b4092849702de06f43a7c18f0dff0d54ac14497828a10d40c98469289e48cc0df81a9092e1bfc6208d831a8635fc2dd80330e0b12bc39546ff9a0a34046678cb519b2342406b85bb1dee417c51086ff0e09125e24b874f02621d9c3b78f9d1022095405380b50556136468d474f997a332c3bc8cd2892f125c8dd874f01ba03446b1474f80b247646b38d5b1ac613fc6b044978ece1dbc7868f9d10221cfc12a80a7016a0aaca8f84d91cad0e867c3832d08d2125c1d0427384e632cc5f242739b121d3c6ba8bdb23762fa4139826f1abd2fa66ae82711bc52f6e15587671e1a3e7439f82572a3e54241998d688e9f36243a781311e1a1cfca8f95091ae51d3e02c8bdb1bde37646f88df51bda0a9404384af0e9d2f966828d01199e33fc66c8d0901c60a94257927097b7036c6fb4bbd837a2226092818f289e45fc19642d98c520b149da81f1035e146ca8e82d90052007c0c980bb0d2a0094752838b1eb63e1c0918c1b17b630a460e8c2d02b2091c4444bb78a5e2882298c96f0a612d16686831c957704f40ba4a87828614924b4cd8b11c636dc6638dab1b76354c06890e291c724f44f0810f13ad228638b8e4890e321c46e6848b1aa121c624784851a9d1e7e06e907517d913fe257879e89ab037c8714135a76a07f432d408f81c2053c2e0845509ba202c3b48f8e804b0b84012808f026a563c5f09599004a2fa409ac135011e1b0417084d5065a05bc60d82d918a9135664884d5026b023c09a86c505c6420ca7c8169189d0cae2d68ee6814b1da4095408f826a0b8404780a509fe1b14a7c832a89ff023c05282e309fe01ec3c4c4d5192113fe0df808f014a04d436281730523011c09240a5837e0094170958f09fe05da047c08f037e04d437b86ef0d821ab4170832d062202940b882912b1608c455d852685231b145f840a5a186023c17086c10622029460b819718560cb40a28c2902621da43c0908e814b430c36082e1065a0514047830d0622019413682d9187a029464b819701ea04ac1438291245a1d9c3b78c8118d610d47ce881103d6094c6238ca701c2220c41a8c0d1955118e3619042811f023c23184ff85c2009409f958e88c7023c17182e100f60cac0b38c23011e0b84171807b0656059c438432b8d820cb45db408f811e13fa0b0c4ad0b8210f426e408f8d5e0b84360808f064605841964165804210ca0b0c6ef00ce1ab4171868d1e064512052cc11187a441c615408f8d5e0c7a012c0a501b21e2417086c102c20c3c186832d028a023c1438025026a2ef4a8f87391f363e240b290d1016208e481a8131186905963628c3302562fc460f40a58f120b843608161061a02941968145011e0a1c0128035189a312c11c90351f121ce41954161814a0b843608789065a023c143802500d204d4362816502c22fc40b84161828a05841888c1b1842309460f80d9055643420b2c0a505c21b043c4832d00d2042c4b440a585c21b043c4832d028a023c1438025026a1abc17182db04da05ac0b288e303a22d145438f1908c60c8c81184a905b230f40528c97194e03d406e8c81106b022441a4463861a3dfc23188a1283a46ca543c6f50dde2a1a5a2c6f50dde308460b8be518322a1e0c594ed168a2a1a5f2c1eb1f1e1d9c3b68f9d1ece094c5f548e38f121b04170832d02ca05ac0478287004a0b8c13688e31856308460b81eb17c92fae612830d21ba307a5f2d2d325e6064c0d68c19237630943b38f9d04a5238e3c486c105c20cb40b28145011e0a1c01282e304da0b646408c3d03d603d40528fa70ece3e7496992f3035a311c1298c968f13023c01281350d8a0b8c16d82e10f122fc45f288e321a630dc0f08beb0b6a052401a86f50dde323c64885cd0e5646c4256806719152fae2da8149006a12a4647872b19212f960a28789004a00d417182db05c22fac82281ab192212a45f281e297d71b1409a808f17e201a40ba4789811e04d436282e10f12505c5dbc8e310e30b646484789804a21c40a28c4f01b20094047828718fa07ac01a82e304da01ac39d87430f1220441088bf309062edc6448beb191a323c25584d9086a1104ac48c8a97e740a46448bb78bf63252195cbbd00e1023e012803505c22ef419580dd011e01b439c8f9b176e30145f98bf705b230425f9c6c1187205847f38bf9131a2ff25dbcbbd011e2eda4c6c1970261023e19580dd177a009401a86c105c209b40a2832d1872023c3a48fab00de))))) (q (q (q (ReplayFast.packedGroup 6 0x8d46a48613034643f46a588351a7e547c39c87f31f36218460cc0151f4d20d60d18bf7156e015c10b80f3050620d46a14b8f83463042047cd39056e08d404780ed00fe3e1c0a282b7046a354c4188d3d1aa22d742168d4c96bb03844c68b4b82c220443b7408f9a7220c469e80ed056e355c03280490096493ca018d4b1a8e0c341848d491aa2112c047832500ee0b9c6a98b5d272e17045c78b8506be173c3918b4b1e0a0d54722408f906203b415b80831aa234f46ab80651aa6117c2e0814f0c5210ac4d68d59019a173c25881b5011e34ea60bc0ef20892d9e25583bf08dd2576256880b0fee490a418c831182e3532418cd571062351c0b7903b1a7e09146a283a721ad20c64188c0f111120c6444806101d620c46aa81af098a033416290230d2120c669c8b67111230346a48d590e02068c6a98c191062257260cc85b11122d9c6ac84bd181a352438082b30cd92d9e44484c700864ed24aed1b91aa122266a08d5701d622246ac8b671a8a306482480831f0e34fc21a804b047625725b3cc19182e35346ab823f01d6020c8d4843508ba34fc4aed24f29ed22266a08d5701d6222460b8d4d16ce306404191a908ba493c3088c2491130aec6a080eb11120e9c1cf832112ba3152444c061057603ac79b826d182e35342638b67236630ac8228d431a9206a469c81ef111234ea62ac06106fa5122629d099026130ce21a845308660f0c6a54c05877e535a5b3c4c701d6018490982c11a92033482282af035234e469d8edb0eda3d9c5b381e91866089a5b3cc051a7d21666ac84b101c6184c14f80cb085a216469c805b034631446a082bd1a862d9c8e44c518346016c6268fa90e5e3ebc009822e989b00340078fa490b310bc42c4319832e066469c83191a91312e13782d4988f3db47f94c45859206fc0788c3d17b634e2621c4af200d30de0338c36987b03b46a28c391aae08fc61dcc0d1a8130e60758d3d1aa203b403c8d53029e170496b8960986f30dc1a3855d17ee46dc00e802b0bd2492261bd465005646da61ac6171aad30ce11d8d56985f202c403876928e530ae030903898530664152883c982302241558fa8956f416c8c6479d9822351a3c3c6191aad0dc60fc81f11aa212b402f8c171a7a0dc41ab829a86e307e40f8829701da408c6a8801f00fe10d415b8d430112019414d86f306aa3c14a048d550712220c6a4881105563a42108c4b11ab107f60fc81f1026a450414d404383e234fc61081f9003e01fc6ab81fd08ba183c9278c252046352c0218d4303ce30a413682110f0e1e741b881ad035235241298d3a86e335446a98d3d0b820dc455b4c2983e207e400f8d3f184201fc6ab81fd08ba183c9278c25056e0b9c09a9382984b350c69f8d45052e09bc6124c2183f2081407580ed1a8a0a5c6104c25848a29f2610c1f91a8609bc6a98d511a7a17045fb8af30b9e355c1228a7a983f06b486f4c1b81ba01ba324c649083d305e075841b182e117c0418c1982de351a60bc04b1df2351a60ac0e309b9304e21e8d5298230c4469c4c0f8622351a426c4bb0845192642686488f4b0ab43d24c0d861a351a605c3c1077e35346a58c0988ba55ca603c0892521301681d8d4698072db46ab4aeb95d6202a600c0e3056208f422092e497ff06bc6aa4bfd81be066c5f44beb97fa350c5f5878c97fb13140dd8061232603ac69e8197175d2fe630b823f0f1a1e5c3ec909f17e712c46a84be98c2e08fc1518be9001e08a45f5d22b0f2d2fa6151805d16ce1d5a5f2cd390a4235525edc30f1a8d2ef604584ab205d2ebe2908d38970f34e45bdd1a30f292db61538615087e12b42118b698ff62d9e42d866a95d71fdc21149a39aa6110c6ab4969895a354242cc2b3096210cc29086131aaa354c38081a70cde46e441788588ecb1c2c78185cc8c4326c48c093f08a7714ec69184411d6d14ee21b843b1a5d13fe29d82d996f62e1c29f8539134504d627f8135037606b436b85cf05b113fe31484c7083210cc1e7865a85b304d40d981bb036e06b405d8065084e0c3416c84ff09e625a401781f10c421d945758f870246377c6d38cc11b7e370c97b80350e091d9608581731f0e377c4a4894d0a5e254a310c30d0c42042c0b98f870ec91886186862115d704940b94621823e370227fcfd502690e8632f865d15d50b66273852484e714dc29e8bae837b4dbc4248620826b04d416c86ef0de61c94391868b028618a426382c50c9a10641d091c726ce0c2435b947f198a146c67e8483276a007c0f382730379125e558835f152509ce1398ef908d109ce0d484350326131c332845d246607840a2816b092e09cc6c54497828a10d40c9849709fd2bce28d8f5687430c740fd93b485b304d41d082d892d3007c9da46218bb618823d1cb6716d214bc5b6473196022be42978af289ff13fc6978cf31a3a341c6998cd719760aac257805b0e611d3e0a8815702b2366a0dec18f03790e8631484191eb2139c77385ad150d0b6609a8143098e0b642418ee719fa16b429242d985b2019409a83cb058a050c9da801f168a07c401480bb0e9e0e841368125013e36dc6f98d8112d2532c71443a187421d3a0e3c0d9038d0e8616c8065026a0f2c1628143276a007c5a281f103f600a436b80bb0f462a1c2778969037a0e845de496984da471404f8d8a8f47) (ReplayFast.packedGroup 6 0x185c2e08d5916ba1f3c6a68d510022350402e8193027a089481e883d105e201c26b84831dce151c2d685911aa908960088d41055219446a1413d9aa2353c43883bf17be135a07cc8311a7a1f3c6a68d510022350406480bb0866106401083c3079a353c250807d011646940a2813d1a7249d46a481b3037634ec2b48d550a962dc2053c0f90022350415782251a920da432480a681f300446a08d53110e355c12080f900060ef25aec0890116350c5a5c6511a9d1f3e5a587ce931b10dc85547cf9aa21f3c69c81ab1a7a06e46aa85bf1aa6173c4c6843d027a26525a5cd510f9e34e40d88d3b010e064c0088d4100ba06ac69e80e1036e352415781b91aaa10d4621498d8f9e34e40dc8d55036e31546a4495b901613723e7cd531aa212b40088d410f9e34f444481a9035a32c469d8d4901ba21ea3e7cd5101c22d2c0a7898c8c933db40394369835a06dc69e814d1a7103e60088d4104820da46aa845b00e61ce47d58f9b237a03e46a443bd910e00446a0805d03263e540438d3b03622e1a1b4c0111a82064c0dc81bb035e34e46a492cd1a7907f606f80db03f734f44188cb081f3064c0db81b318ca34e2053c1ad036e06cc69e80f91a71010e2578d508023303c0fd81fd1ab2029c05d8d570086353430a83bd0021010e0fe80a70192031c0218235011e189c6a28d471ab20a9c4188d3d014e064c5fb830d0612352435b838d11021eb43e783690e02146c6aa4011906234f40fe8d591a7219240478d4501be0044446cc0d1a91192605d801f111907ee69c80a7032632c444381fb01b2354c8dd8f0d0e7e01cc129c45b1aad07f669c80a70176031c129823518b24ed43098d4d077a32c40a68d3d1a8e06a40d781ad1a7646446aa8d4903fa533a1decd57028a3e1c0418049009610d46a5924f077a3544256864884a702ec00f8253111b2d747c342539962223469e825317fd22366588d39037e05340b8895a84a707c469f803503f2350c04480a7032634f40d68d490556355c6a8845901ba12bc3a941fd8ece1dbc7ce87fd03fa079c0f881f91a7e350c129826d04de47146a241fd846a4ed43098d4d1aae12e4223842283f734f40d68d49035e35540d48d3b018e07ec11a8c590c2635647c7876d10b622320fdcd3d035a35240d48d3b014e07ec0fc81fd1a8531968c88fa696bb051469c88311a7a029c0c980c902e60c346a48b5d008631646ac808f0566351406f838d05ae42ec3d84b5d906205cc0a28d391a7a26343b387750a520c340da919116ba07e48e88c5924692d760da8d3b1a9242c46a141fd86a20ccc4e040a78f3a07f46588887014d07f60fe80bb046204a44188d3d1aae023c6a282451a7e01248208f87043a05142f08d5329fa11745ae41fd906234f405d80c7238e08d469f801f1f0e05146ab82451a8e351419282e71aa607f45aecd4d16ba3542053cd571962031c12382491a7e351c6a291c706220c3469c80a71a7a4714141952698b3031c11a8d57276a353430981931aa6110c62c813b1a7204c43b787fd12d2108a62cd3b51a9a031c11a8d571aa6110c30980bb18b631646aa81b9035e34e469e80a7131a3e1c3b7804b0ffa4b146a54c59a76a353425c8c59028634e262dc1b728ad256e658819303e234fc01a8c5b12b635240d681b7036634f469c919101b2406a4adccb103e2316c0fc8d4303f60d6c6328d3d035234ec1a8895a98cb07e46a182ab06b632c40f88c5b011234fc01a8059032603647ca8c651aaa355c0dc80a71a71319625c81351a99316e69f82471aad31660c980c7046a4ed43098d4d1aae04c4221876f0ffa108a62acd53110e32c44188d3d029e34e46a38c550622350262ac8871962051405d8d53106234f40a78d39036234ec157805d010e020c21a81931aa203846214887818234f40d591a2818305646a9401183260acc25d928b1f3e02240088d43084a184c8e840a7996203640538d590182221c1238d3f239a31643098d4d088e31546aa81b51a763dbc3b78f0d0ffa1cfc036800910c23542443ccb101b2064c4438d3f006a311c0354887814e356465880d918b235342238c5500e6355439c81b51f3603e67b78d3a818332c406c8d4903263514152838d049241f47d140a7996203646a48193014e03e469d81b51aaa1c040608c5b1a89030665880d901f234ec0da8d55097a029c0c980c100b22fdc44382471a7e351c0f88c55239a0c246a686270d6e041c55b8d4b1ff24054a388738910f35246aa8701097a199406c81931f46216c44686130e2a473447688871a7d316e06c838d04923d941b44c59818e18a48e34c5581b212e40968d5081f3029c6588bf301f2021c0c98f72814f032405d80c11962029c15682b3054e350c6a48d45242606dc0d98d3d1a7234ec0a68c551a7e00d4123905698ab0e048d64bf980ce03348c982c30572350c6a08bf91a89309622c8d508b1b0ac412084a9098a12fc3378d551aa2353c22c80dd177a163426e4b8f81ba1d4a41ac06900be12b406e88350e723eac3f98f89184a315469c822b1a820c348e88d49171e350a115c447048218641154c5580d220d439c87f3184a111c20d83111a82119c120947c906b110406e81452a4201cca8f8d45048234fc6a081f1062220d469c4c25895a32c4309900e906b037415b843f00ca0514256830d0612)) (q (ReplayFast.packedGroup 6 0x3504151805f01f212a46018d59098613246a78d5501160f046098f85033634f44188cb129a21fec3fe8f670e86322a5b8cd4503fa08d40f881f91a7e350c12290e296d32bcc6aa84af01f2473469f80351aae1164123806f0e86204426e85bb1aa52bce00884c516d2354c22b8bf71a8a14845798d3923462dc439c8f9b046a0b0c09881a31a912dce0088b698ed6408a5aec32f22091e760a6879c8ed703bc69e872f9aa2186e6a38311061a34e45b98d48884b00d406781fb00de34f412180ef1a89108e1518fab1f5e1f3a15ec1fd09b9089669c81a3170d023e00380110a423554380900b0b2a1e441978547011d041e3f994d0811f064469d4007800e35344b48d51011e089469e408f800e35340478d411826008c15e8d59020e35541be8d45084620c465887872595108e15e8d59011e35040838d550046089469e883106fa32c411e8d44844b0af46ac8b5d18aa050469c8c3701e6065c11242bd9aa2023c6a08c37000e353430d8c1316d2470a047c08f056e35140fe81411a720b0c6a481a3057a350c0448c80811f050469c8c3701e631540478d5916ba1cbc0d1888c811f35440038d4d028234e4079808f19621104628861308461fe478690f51119023e0038d4d028200a46ab808f16da3512083c1411a7206943b58d3b020e041461b80f317ee315439780890116350c6a786530d6d08961128f7484431e1c88c822108491e7e0a08c7e8ed7001c6a689690282315469c819d010e016c61b903d1e1a3b6a2b4cd51095e3552108c03701f21e7c26c8d4f090648ba099c3471a8504be0a68d3c800f050469c8c3701e6001c25484c5097e35546a78d51034a022c07c872e800f354401581330866184c0a08d39186e03e41088d551aa6064c6588569025e468c22b8d450eda3c343b58f670e7e35040368007045d064e4188193029e34f22b4cd53028204bc78691a308ae1cfc5b8421181f200ac09984330c2613cc0a08d39186e03cc5fb81a5095e1cbc0438c4d1a7635040828c528267050421a81331e1a1cfc1088cb10ad235043b58d4523462dc2644cc791a952dc60fe95211aad1dae0148b71056e32222b4c211196204cc786873f0eda3d9c21a8c370f9e32346a280a916e10846099876f102210d4418845d1a7a35446a58d530b8215a43b58d4516e20ef41084c8d886a30dc09e8c8b991601ba3e7c23d0f9e322e00382268267050469c8133032e34f44188cb1025f050469c80f3234604ba099c1411a7203cc0994b71828234e402d8c3701e62dc415c82b51a92350c0d180891e2a31547d44b71828234e461b80f3004600440668c2b019e03bc6a88cb11a7a05340cb8fa71eea3c34001873f16e132265f98d590c5208d2643c0ef1a7a355c0a68c590f29320e26284bf1aaa152c6a74c81986e40da63fc2f7263131f66588c79a202355a63bcd4118cf31646ab4c6597b6352262cc011047e09046a28c2b1961315607c8d5098a7189c35b4c51805208d261bcc37111a0bdc5fb82b3055635646a1864f1989311e0998f0f29a121e643c8d38988b189435b4c379a820aa46a182b11ab22fdc3278e94980f069c1878d4897ff401460a47058b761c125efc4b11a9e21c42b483bf17bd2ebe0cd8c428b1b185c158824104521e5c40887d90b1921860d18fab00b603e46088d430e721fcc094800d002a20f415782a51a8235145d78cb123a2184c31488611a992ebe0fc808e96e7068c0a68889188e03e45b8c0ad00d922260d1805b01f2000c0048005006a3e9c69f876f0ed247343fe861310c235343148d59110f12c41598fa88f9f08f4a61441f883e1fdc3d9c80b11051dae41987fd1a961daca6a8d4c8ed710d42e080f9079a3554257819b0c93135c241832b1dcd0f361e584350b8203e42348c1509be12c42418d590c9a3b9c1e68d3f0092019c5fb94808ad303e46a788710956135a1e6cd57048a019c1e68d49188a3c0a1e6c5c101f20e3444087b30f0649ac5d743bd898e00441b4c2bb18550cae2a3859083f703640ac806c8327355c0c983cb1a9e0f0c6a583bb1aa2128443884ab1aa2112c07c88311a7a354c2e08b7309ae202c3f592a71a7e414c96b4193898a20c469e94650a42354c69c81931a8218a46ac8d57045a354425881fa845b004414f82a7065507ee0cb805b01f2170422a8c2f09b9064e6ab822d1aa213144188d3d0022064c0fd829f05460cae6158d4483f7519430985211a72065c0fd8d4901f2301c9388d43186e34ea116c8311a7a148469c819728ca184c05a8d570326314a0fdc76b0459064e11d823f1a7e414c6a24011832632c400884351aa202ec6a995730892352a0c9c0111aa202b622c8d568023354c6a88011095e35540dd8d49037234e40d78d3d036a46443e78d4d0956353c07c85c1029e43bc3b7881109be120c19540119aa2064c0fd8d3d002235240db81b3037634e48c88d55044a3e9c3b780a79022220a008cd5101f2029c05681fb1a7a00446a0805d03260abc1b48d390372310c6aa4369802235046a880f9055e3142112c14f1aa502b66a880f90022350404380ad1a7606c40d98d3918a235220fdcd5101f2029c0088d41032622240d481ad196234ec6a48087055e40bc09ec2411aad03e606e80e103f5029e30987cf1a9a35440088d41014e32c44188d3d01f211746ab8d4b1aa6) (ReplayFast.packedGroup 6 0x23e0578cb1011e184c0c880f91a822dcc8e68c551a7e00d40978d4d0c2a111c6ac806f09861ce40838d4e825f02bc1168cb081f3023c00886170c3235646a682bb20d1023e0578cb1011e01946a0824111d602bc658808f00ce01946a0824100c64b4418f80f900c634e40578cb1002204bc44b40f980ce01949688063063e35340578cb1106a3542047c0af1962001c0088bf702ca023c12082470322350469f8d47204607c418684a90612315455b8d4b08a603e46a690fd028a1e748138d3c81f3352c6a48d59098a12fc2158d550e2a1284438892a811f05946ac80af196200440c980f91a8218c40f79031019a350c62a82b90f1a35243c98f890fa620bc39c808f015e309465840f9832605940089023086235349cd8d51015e32c4223800717ee03e41158d3f03e22adc6a58c37006e1ff43a18c1a832702bc65881931a822dcc8e68d3f18aa08ac6a6822d96d23542115c0af1962111c01a84a92211064e0b28d59015e32c400882b103de40c40668d4318aa0ae43c68d490f263e243e9882f0e7208ac6a684bb032508ae0578cb1186602bc658808f80e6023c8d141ef856202bc65884a918aa064c6a684c5097e35446aa8d4f08b22ef42c681a1034e07bc69d8d491a860d1c8d681e91a7d064e223872882cb004415d8165019906460578cb10482091c6a091cd1a7d05960088d51015e32c42618d4f098e353480987fd0e861fec7b384c91aaa12a422c80f902ca35040c88c0f00da34e40a28d47025f409c0974191815e32c40038bf7000a00dc01a8d4b1a7e07c455b831710f10596057822b196102be008806102ca35640c88193015e351415d867b019902be6a881930322184c0578d4d02ca35646ab8061002212b421f822d058a03342618c031a9e202c1e09552832706446ab80ed1a8a35440578d4d087e12b43098c4d15d630520c8c0af1a9a355c0c88d41047e02f405f80ed18b235146a88c4d032508fe0578d4d1aae06446a0861902ca35644188d3d00c200441168d4505760da46a880cd1a9e12b421f84c90782107c6aa422d9a8202bc6ab8061002208fc11680cd170e3542116cd57047e02bc6a6861902ca35644188d3d05820b1c6a18d49045a1e32117c04b1f0d06460578d4d02ca35644188d3d00c2004416291d11766471c18c8d43003e34fc0c880cd1f0e01fc0a2843506e220c469e81651ab235442648d550b7e03e42548089015e353402f84dd1886203415087831a8a07341c5927a832302240578d4d00be355c06780ed1a8a3544150826f048a12b443e40af82ca35640c880af04ae34fc1178d4118422eca117cd5702ca35641de8d4504ae34fc122822f10163ebc15181e9044d095e0578d5702ca35641de8d450322354405e81fd106234f402491c71a820174151823f045e203c3da8881079a352469c8197187a10640408d4f028a12ac617422f815e355c0b28d59077a35140c88d5103fa131c4188d3d045e10cc21a8c3911062f92057cd5702ca35641de8d451aa207f403080070c2618a46a082a3047e02bc3d887b71f5e204411481e703d234fc024802f045f0f0c1e58d4b1a9e112c5f640af82ca35641de8d451aae18a46a0823f1aa220c469e83cd1a72354c2e080ae832305946ac84c700c200440c880cc845b3ebc3d88880832320c469e81651ab20b1c6a482c11a860ef46a28d57058a350411f88811f2e1ec20b2cd5700c2001c0c886130c2e18546a08d4d1aa203e4258822d1a7e01240f891c7005e02f41dd83c3079605946a58d4f086a2f9a116cd57032218546a686171a82184c11680bd184208d2116cd570322184c30a8d4d1aa212c407c86171a8247446a182ad106234f40088165086a11746a58d530b8213745ef880f097e1ed48118d45048a312a0b2c07f230a05920c8cd511aa606446a68d57087e03e425d88311a7a2bac0b041919aae064405f84bf1aa2353c9c88d45045a10ac82995731a9612848d29403249e112c5ba422d8cca06446a888311a7a13146aa85bf275629820c8cd5700c2001c0c8822d1a8a08fc1228d411a7e01240f8802f07860f3ca7e422d845a20c469e8061002203b48188c2b2046350c15c8d41011207bc6a4805d0332354411780f91f5e221a0c8c011032235049c88d4501da408a0c8c22d106234f40c88d5503360edc6a484711a8a07f412b888088e306446aa83b71a921c0425e822d00c2004407690311a861e343cb87d90cdd0ede25e8d57106234f40088bfd1a8a0ae46154191845a20c469e8191016606645f58d488323355c0c88d4503fa2fcc5f4425780ba018400387b10f5a3ebc88b82292482353c0f38d3f079601240174191845a018400880ed206230ac6a182b91a921e343c987d30f1e2004076800700220edc12b879103220daa12bc78d0f1e3e740f7835f04ad0ede0038011076e0d9c0c8cd3b065e06442a3855f1a9e12dc605847096bb2d740c443cd906234f44408c6483270a8c256843f0c32305440587f71f5e4282057c0af106234f40cb82a300ba355c0fe806108aa310c6aa81931872117462884b1095635646a78f03079a3524a82880e98a30a8c02e8ee8815f20c469e8197054601740fe8d57015e354c22a814f185e30521b4c4c306d131364188d3d0b82354a61bc4ad086e41b2601c8311a7a12b42648d55182616fc60a4b879a9a))) (q (q (ReplayFast.packedGroup 6 0x30603280c083f3139c9aa41ef8f520bfa0f4c3fb2539064e3af8114827b4e141c7413384c2196a097c02f015f17c413480ad88f6196a047c6b30635010e25781a71079004e07e818a80230384866400f88ea43fa003c011015a3504446800f1aa202b46a0808f002634e40578cb1008634f40a68007016a02c406782b311123564035873910c2400a056cd47002634e40578cb1008634f40a6800f019e02b469f8fff0e86204400382a91a860abc6a482b11ab2354405a8bf71aae193c22c888309ba35542da92c3060e51fa056c007055e35241518d450552350c0078d51011e004c69c80af1962010c69e814d019e46b41a38d3b1aae11640398f6d1edd023e00780bf017a31dc0218d3d000e02bc6588c0d1a920a943978d448087003c07780119a8a001c1528d49054630ea003c0070166004c69c800f019e02fc05e80af196200446a08c87000e00446a080b3002634e400780cf015e32c46a2823d16f500466a889691a9a02bc65884af096235546ac862915e5001e0038d41181a010a003c08f000e34fc0f490cf000e34fc0578cb1006a023c0098d39001e033c035806f029a34f4056919e800f004c0578cb12346023c00780cf025e3514003838b0e7a023c00780cf015e32c403581ef0006064a003c12f1a8a023c02180131a72003c05e80af1962004409e8193033a06940cb8d3b1aaa34f48cf81ef0e721d0c7c48811000e35346008d590e1a0e2481a8132800f003c0098d39032e34f48cf81a51aaa067469d808f017202bc658800717ee146c0fc81fd0422352a0fec05707863d320fcc00f002634e40cb8d3d233e02bc0568cb083df003c0098d39032e34f48cf80cf015e32c40568072832704bc6a280131a7202bc4cd8cb0827b004c69c800f019e02bc65880ab0f2904be04780131a72003c06780af196203bc69e81970f29023e00780bf017a319a021cd4900863504097813d1a96354400380891a8607e40458d4f001e02e4a6d8d3f001a000c0098d39011e35140c987391f3643d20c9c0af1962090c00780cf015a01ba0c8cfa71eda543209ec12f001a000c0098d390346003c06780af196204f46a280ef1aa234f4226814d1f1504f609780871a7600340098d390346003c0578cb1000e004409e919f1a7a05347d3876d0faa2d7209ec2c9002634e400780cf015e32c422680f1027a3e6c7d3814503221d043a187b51022355c1248c1505ae16d41c581e0832302bc63e413d815e32c439c8c78825f004c69c81a3001e033c0578cb100b220f439c8d51011e04bc6448d44825f004c69c81a3015e32c400780cf0172001c5fb808f1a8a351c18480c11a7e00d412180ad0ea503060f88ab6811f003c0578cb101de04ba021c00f002634e41118d49019e001c008887b064634ec17981888027003c0578cb1002603bc69e80c1181e35040578cb1027a303c6a0813f011e3e24007801301de34f46a880cf015e32c402c8043113240d47d58d4317b635240cc82af110e20f46ac84ab169506062df8592811f003c0578cb10026023c3b58d40811f1ce40578cb1027a010e007801301de34f46a880cf015e32c46a9845702b201ca009cd53015e32c412980131a9a14846aa8d53015e32c46a28c0f1a82003c06784231016354425785bb09b9004e6a28c0f1a820a8c0578cb1047a004c39c87f31f12268c3c38229002e1082009c0af196235146078d41047a003c06780b9000e2fdc0098d550a3a354c222842500de34fc01b822b1e0e2adc6a54013854602bc658823d001e12e4009819b1a7a467c60981070f9e002486d87968027003c0678220801f07bc6a6800f002613140c88d548027004c6a4800f03de35340338011008634e40d28d551e0608946ac40439aa2010c0f78d4d0326350404780af196214846a98d5508ae16ec211880b0579004e00781ef045a3532007cd510086023c0c98d41054602bc658823d03fa004c6a58037089a08fc3a98739001e3e24113401384ae350c6a8804303de3534033808f0326350415180af196207f402c80110786004c7d4808b1a9e12fc8c980cd1a920b046ac88590326350461a88d08027095c6a18d5103de3534033808f002209040098433232603346a482c110b1004e7d780af1962016404781fd0086064c6a082a303de353425f8d4f01161d443ba823d098a35548e087ad05ae0e2c12b8d4300220ad46a4826f0dfa44f41978347044e34ec0098c83030109be04781931a820a8c0fe80af1962016402181ef1a9a12fc6a7808b0eb220cc6a884c504de355215ac08f0326350415181fd015e32c402c804303de353425f8d4f01161d6441984c51aaa35442638d590e0209be8dc8d5284af010c04781931a8202bc658823d03fa3e42120c0af1962023c0c98d41086a108a11fc037089a306a116c1a3034e2f92115c30b1a8d08965fc8d56808735440218d55011e064c6a082a303fa02bc658823d045608946a481ef1a9a019c2588f031ab108ae0f78d4d0a4215a20f7cd51011e064c6a082a3015e32c411e81fd088212b43c387288327064c1629385011d064e0c98d50832306446a3419380ca023c16480111aae03345b88d57011e0b240c98d4d0c521a420c9c08f16da1a146ac408f9a8a023c6ab4191980e069469c4165856a4932097c61b1a79041e2208c1a81f3115c2dd90c51835) (ReplayFast.packedGroup 6 0x32d60eb80cc996704fc0eb8bfd23da49fc92e953702d632ca456ccab027e1bcc37c85d703ae17342cf9223056a0d541ab88ad02d63b3c6038bfd24fe54dc659c3c3019a2d166868b44980f0d5c1aa816b1d9e301c6058389227a0b0c7aa82f717e24af414b4c0782d604fc37b949328963a546038bf1257a2ef414b48ad995604fc3798329018a0d5437c92230bae17342c282b5031a05141ab8cb3142e32d465d8665115a37f48c78e1a9977285c59a8a14915b0d5462882850526300465d84b1198e03dc82f8dfb1be6359406b88ad1f05331e70c8ddd1ade0d8c1b080f501ae3dd265dce01231e387265acc0b26ba0e22659c13f028a36846cf8dd1010e06747c787691e1a32cc60583891b760a7c16380e324e212c46eb4cb3827e367c02d81451b8e32cc663816f1b8132ce39f80dd1b0e221c6e48dd700ce375422c837d186636ea658c12502e932b67938bfa968b3e345a24cab8de61be42eb8ca10b461bdc37c90f701721bcc4504ca9947219045354ca7902647aa3efc3910fba1f7c3dd886f2269328e8f391ea9287287c50e8a2713e24d1c4a14ca18df21bcc2e64c9f9f72254a64dc52f13ed325e7ab9126837b1b240de4c8fa27a0a5a642c6f719093226433835f290d31de359888890cf28742b98a208b5338347018e071bb2219c66c40c586aa31dc2cb85ad0de6322406285a926ed31de27786f906aa31da646d11d2919322e37b8c530645322637c8c4a937326e489f4c878386283a625c4ef0b56312c9604c8598a60c7a155c2af055639a2641c32d111132068ab8c7fa4ba30f263ec9451432070c5184c7989de31de625913298cf19342b04c658cca29c453686cb1e8931661af888a98ab40b4628c6f30d2531363799376989743c42924c438ce632120c4c1890acd30f608c811b005d2f0e0ca8bc296bb19745ae47b783861eda1fdc2f707f51e360ca878c9877065c7f9416181c2058261cc573275930de21f957488ef11dc9f24c358c86551a0e3c197038d30ce06d9520985f12c4a134c25847a46fa610c48516cd111622c8444931b12b44c64c1b8b0650aa132c5ed04c9304e0fb9502981f0344a844c0d8062548a605c2b91efd301e03294d298070c94a6f4c01810a35aa5fec4e72a551526371854897f301849d94b59a4f22d6235ec6bd23fd2fde2608e4e97e71324a28487f8dc221fa5f6c65f25bd052e0a58ce897d70d5ca374be98b02175a5f2c2f527c52f7e320935897b7086410e81f324752f1e0739028978b014c7a64bc381a607225dec2b723612e1e08e812100aa45ca29dc2712a35084603181f301f6014c0178f2f06860842222c035048e306a110c2210a76111421e84391a4108861108b8708a211246944b879d62115c68f422184423aca5bdc72327391b3e2ba83e30a5e1b3a3dbd4631fa21eda5bac4e10d62502c2824b738cf21c6a5b8c2e10f2e51ba5b6d1d106952da6118820296bb15dc9d24b4b8d724bfa579c4c715d7119c0b1852888431b1421049b99fa2518a4d7c7230b02174a110c2211d81268e9df90769337103c20a80511e0125a67ec83d726de21b49a4886a92570bcc08290e891d70ff430548a193721a5244cc0891f61225e1348202911b12c49884889863a0c7c161951c9103389c6f5814d19f121ee1b682f322a121e635c8fce90e3088c8004863841a1fea430c35b060d21662d592e88f7b13bc8a447378d8e0bac7df87ad0f7a1ee42de8736906b12b426c4831807a0f9ca7f80908ff71afc43186ed10861f0c3fd47fd8cbe083c41f87bb0ff725dc30047cf8bb21a648fd86568f6302b435894f082b7016c02c815a8b730d7c975913f111621dc2dc87b08f6f14f489f47b18fc6518a3d6ce4d227d1ea62b993808f3b14e489f479784323fc410e4791a09e196a096c4ad02591e3e0cb81c88d171a2c37d478d82a65242325c24708a617ec32547878d660bdc17a940e8eeb043c50e476d85d64a3a3b5c4e908f654fc28b44cf8a72133c2c593b68ebf0dec450867e8eb30ff4308418f8a4a148c0a091a6831306240c781b50ac11cf602a90a28e5f178c306860b00ae3fba394c6730e350fae12385fb00e2499c1f54489890a12247f246fd82aa423c7b490868d3f12d48cd467790aa1a7c2ff466f8b3e173a30dc35504c20bec9b14619a93e476a30bc0fd0352062a30ac0e70bd7013405045938e461bea2c6c673284915a632d829b098648ca25dc02d04d60b0495044b788f642f2254c5f101590a06140860088e309841aa829a884b08341758f6288471c8c76e44218e4645da20fc6bf1dc90fee66a917f06da040c8e88322827704ec179932c879f19c4a6043cd8cee42a21dec6110c1a1174a529136876f102469343718d3e3b821b4c6f1094d0c6627391572a6e144408d8119085e3434957430784a20cd212bc257060e1b249cb8bc284af0c1c12b901c860f095c36393ab17890b5e8f78602857b13c42178526856b1bcc37c955c856317ac217862a8553014c024817484af095c36386c90ce22f1a151c297053a1be4aca426f83ae173a12bc6c90cf22962129c5b12875090e015928c8483043c4fd423f935e4982116c4c1235d08ae1a983b2845334541148d9d02ae3342114c15102963302113cbb30cad08966998d370e023472110c53b089a34aa108c5ef282507f68a695130ca9)) (q (ReplayFast.packedGroup 6 0x6c12982a3007e042c379886d10ee1eec3f18fbf26fa081446d801b06ae06fca7a813f02e22664162c0770779094e17588c3118e295452e835f1372316489f858b191a07040e2886d10ee03dc396817e807f08f417580c5058a2a4401f810d04a61c241af89b918b244fc2c58c8d054607040e2886d10ee021c0bf88c30e5b1f1c3f18f93066a54e47ed470994722974271872d14d61c2432389d48e131c2436a472d8c821cd461c4253858a031411e82eb04a628bc48e926f0e5a233652b820d13951cb62f1935684a700fc45b8111021a0b14062801b0df2042c8ab93a3047a0bac37184e319621b549378fcd10da08143e3881325c634641eb85fd19660f641ee872d04a6218637986830e222184aa4472d8daa081443686b904da1b2443285d903da183c46680190e59094e06283550df2299c521860f0d6217942f394a7094e094c04e818d136a00ba659c611146532c648e9397184f28d431e89c4923b18ec32382b5a72e274201fca91058a1be40859157047a03145248a2d0546294c01f863b272e293a151c58918b100fe54882c50daa21dc3f18875107621b43e3823d05d649bc01f82050df2042c15a9157145a24740a2826d05460d6ca5b8335071e03dc0f582a1022a309c3ad42a3818a006c9d186f30e26392438885850b5e4f6c816867f1476026c1514ca18daa21d441d86f3225a322ea6285c4980f20ec95a4a918df2042c8ab801b1496006c37c810b22ae28c416280c5274608f417586e314aa21fc36a8fcd10da204c68c926f12ab0f5c10285fd0c22297a43fc64713990b1637c810b22ae006c1628a310a66292a162c6f90216455c297853914590ad608586cd00361be415a915709fd0ad616282b503861b3400d835703c20d761968e2e858b22dc15a823d05d6042c06286f90dee252c4a282c5129e0d744a4887f2afa178449d8ed30c8e21b49378813040a34641eb860e90ff18ec7a98709a4de21b41028813282218421aec4e70a2e52242068d0d0bc61ada162c9450c822f2493742b580364bf40858a4b0df2455a11ec6f90216455c1aa89ef06aa0b144e080c5141a138c00d8a0f047a452c3848a07056a0f5c282881510ea3cfc89f86c906b90ad61aa82b5141242fc508865d10fd0ad61aa86f90de654f450884a70c860a4c15a86928e130d5416289c1018a2834271801b141e08f48a58ed30c8e21b4409850518720f5c50883550bc60ad430882890cad0d7650b939714250b161aa8a0a847b1be41aa801b0216455c11e8a0a856b1994339946b142d08f62978a0e8187130c24040658b462a1a00dc23d00ca1b5c1aa83570df21bcc2e685d72446168c603801b058a255437c86f30bae488c03285cd06ae0d542d1859f0186075c15a80cc858b139c5fe91ed24ba3c7c92d842f1a1a322a00dc6f30df217342eb81bf0b0a1b5c00d835d1522340c00d835d06be1be437985d7037e17342cf85a30b0a488c36b835506ae2a44a3187db1dae1c249398665193e1a4c061902c80cb1bcc37c80650b9a175c03188a080cb32842d186f30df20b142e6806500ce2282642c14f1979019629485270b42167c03242c58df21bcc2eb40658d6a0d541ab86f90de6175c603832300ca0adc171921c80cb01943798693058a471c88a91d1052d301e1c482b926b92d161c88fd11f8d22b6456860a95230d7c6fc83910fb63b5c7a88a0092ab16844aa8a530a6e29c2161d32b14a5006e38f86f90de6006c2eb41dd8c822a4205cc25b0cb1008e01580210249006e65085a100460d541ab801b0172030c0ee401b86ae006c16181d7065926d6359931a8587328401186f31e090ad6379902d1369008e00d83570df21bcc2d1957f0659006e00d835506ae1be437b86f30b9a1684767802309ce2ff48f6927f048604744a18d0d01f6529464288888047006c11e83551282282c29b8a1480370d541ab86f90dee0ad409f8cb51966006c16186b505ee25cc2938cbb0b42167c60380cd168a05d200dc01b004601846584cbb827e05cc14893e8996b1be4379954c858745447aa82c324460e22659c13f09ce2ff48f6927f24ba04644a192ad18ed250e74a9215023a250c6864c8f94321904511435d86ba49746474caba8ca343a647d1ed17fa1be43798c8f1e3e175a647c4e70de614942d1859f26ed250e1e1953686bb0d7465048ada26e08543084795a91e503a1aec0c506ae16841ae8a290e3e250a3b2c23328950d7637985a30df2175c0eb86f306ba0184782435d86ae1bcc782806708ce246211ec35706aa32ac15a86f30df217342eb92230b3e075c19480c3047a03342c28a29144e2cd433282db85b61a4a061c13f00ca019c061852707121ad4893423d99560ad437986f90b9a175c2cf81d7019a1bcc11e828525e108f665582b50df2488c37985cd0b3e175c0eb88ad06ae0d540628cb3180e323c65a82db053e1be437985d702de0ad40c6813f03ae05146288765198e0d74665823d066636dc6f98d071d1632ec735423d9bba33847058cdf047a1e52665ce1506663a1a663ce191d5a371c6fd8e931a3a3a0c65dc0dd006608f482b4cb58de60b1480c4c8f99560ad437986f90b9a175c911859f03ae32cc603813f02ea32d45a2852729360b0c9644b45968a0084213807e968b04fc1aa8357168a0aa403b804528ca08cc1908c0b191d) (q (ReplayFast.packedGroup 6 0xfa4089803f0df21224ab78a18891347a450e43e9822600fc1208fc10f8621dc1f4801b119628c43848a61046e27321f4c01b14be044c120803f00363f043e1887726de29841dec6f306bb19c434643398d723b0a120c01b06aa283c06283550036452c089803f04820ce42978a0a86730d542838a0a86670f0ca32424186aa0d5c1208a04858b139c8ab9537187a0f0c288424189ce03141aa801b022600fc37c86f70de622bc120853d0a72455c2888941140e0f5c7ac956f07e228245088c3d26da2f945094241915e2834273914b0482321c4a091570a220a8ea96823d25861a32120c7df06b609048fa83010d8e1f046038a1684831a7479f8875107617148b685850e26285a11ec11b09ce54dc4a183c30d66325c61e41e58a5e47aa089c01b0df21bdc4fd88a9022614f429c852f127e27cc4fb915721b255bc1f889fd187a3d644fa83d709ce4db45f289fe8227006c4fd835713e21b3408981e103c9044e1aa89ef06ae27c400d89fb018a27e44df82a3140622a4089886d1da61b5411b89f3077a0cca089c357007e006c1aa89ef018a27e44f889fb0546280c454881323d648dc4fb952d0b623132031c0eb208100fe162801b007e1b341ab80631352044c0f082410d9a0d5c4f881e5927e070c1ae4113818a018c00d86cd058a00fc4d4810b0df204fc08981bf02e227e491689f713e627ec4df8ed310da204c68c83d707ba129c4fa4113807e006c36682c5135203149ee823d06ae27c44f989fb13f20a8c501891d1941018e162810b00360d5c089806100c607940b8921e822700fc0628113067227e2089c01b007e0b140898241018a4f7411e8357161e25f40e187b70a7a2cdc65082c5007e0ccc2448a84867300fc089893f007e1b3400d82c5022609044c380c527ba08f41ab89f103860a8c50183e91941090659782411301044e162801b007e044c64d89fa8227006c01f89fb007e031408989f906ae00fc4f8823d007e0a8c5014113858a00fc19c811313ed122631e870916650ce6062803f13f1044e09f81450036031401f93dd047a1bcc1f486d5067221b407b88131a320104089875b1f363e3c6ff43e9807e26fc199863d077b1c244ff433989c61b5443687c7104a153c88d858508d61c4c77f835b0672094432d4333a72e0ccc31a863d15110cce5458b3e856b343401785f1242900fe08580c506aa0d5c37c803f056a0ccc27385172ade5224206891909ce343490a9121226e26d40c680c9036a10cca1d433386ae00fc50e8357018a00fc50f84e300362edc15a93d7047a0bac3718333040a1844944860d07ae28942ec86c90d790cce1ab803f00362edc11e82eb1f7e1eb43dc87c314521f1443b8f3f0d92218451242b5807e08f400d8357056a2edc51189c30c860834a2642b5856a0b1637c92dc856b0d5c01f8a1c846f1b2431e86d083db0d7c5a2403f8df2042c01f9157047a07b4162823713920ccc52786c90c7a1b4443687bb1f7e081410682b4866704fca0d88bf085a4d0c2d8868318a908de0f680c500361be4085803f22ae4e8c11e8237119629544e683bd066614041f4886d0da21a643648a610e12297c10682d785ae3efa1f4c01b0f763efc102820d259e297a199c3bd06664cba1dec63d272e2982199c6e30d721eec40988531f7e255468c42c583da031400d86f90216455c9d1823d058a08dc97e42c58dc61ae43798a4b129214f40e1824519421eec4298fbf040a17e415ad2cf1499091641b87dd0386322c7a5423786aa03140f686f3046e0d6c724818d0a5e08f4366801b048a0d6c1ab81e1065a3a3c70b828506663a22122c13f007e07b411b86f306b61c447248713021616bc00d8357048a05c40f28c4c848b018403c867e846f0444297857303da08f4062826d046e272c27182b505d61b8c35c86c9274e3cfc43688770f761f1c43287e31f7e0cd41c782a10be908de087852f0ae607b401f823d05d6042c0628237118a252c09f824524de3284102820d037e295c1628170848b031446286430c7a295c3848a58846f0444087852f0ae607b401f8435047a0bac37186b909c608dc7df926f0f721f04321863d10461f1440a883b1a3209142c2886112a2299c5ba9144848b15342e18489077908de27181110a5e15cc0f6803f086a08f435c826d041a08dc1f482452a820e3c3ee87e11026209441d8d190a9a170c2468c050cc61fba1f4c4e30a5e15cc37186d51f9a21b443a8813104a20ec68c854d0b8612341dec4ab07d108de297810b0d9a006c1ab823703c20cb471785bf1d4108de37985850e2608142978573027e4d0c77f842d077a1b546508877037e16fc3f18173071e0c3411b8e84877b18f43068a6683db042c00d86f903da455c1de8a650a5e294a1dec10b0df2455c11e80c506be0ef42978737139213ec2c48a4889f70d7c939928311261f8c1228fda877b1b1c11e835f0036042c37c9157007e0bac35c88cb149613ec4e68c3514be0ef47e3863d0e1229821dec6e310da21ac3e388651dae0cd4129c2510f9d07b611e82eb0d72006c062826d04a60ef44648a6506be1b1c4dc8c59227e163c3d68c8d032a21b443b87c70a921f8c19a81ed1fb60a8406f8898877b031400d823d04a600fc15188db077a1b5479f86c914de1c249e88a6a8e131bdca47920f0bc2514a1dec23d018a) (ReplayFast.packedGroup 6 0x18420994f1030e04ba61ec6b7187301848274c378b36462a60fc57d0df5301e3708a2e980b17bca72419187ea4f9a06dc0db03212f4e1a3818c97230e7c60f4b758e4a1a525b1c6b50a4d2d6e08791f2968b15e42c94b3f8af6459a587c6f10d252ba6256841c95bf022c0438dda95a31b84a5548b7a042303a367c65d0d9d019e32e85db1e15018645b806700c2119a560c7230d252ab62bf85cc954349dc3589148952315fc8ad4a8b84d20d3a51ac6b70692546231fca350c7e2f4c3228b908c7f18fc31c8b8c946b2a8455e86371581289675a8c371a59284e36193f326451d7e2f381f10c190dee3af837b284928161c1858c936b121c42f4985818a0a7243fc87f130926a6023807e930f49b452f4985886218a4030869101da0adc03f813f008e26148d88172930b18a4348806101da10c415b807f019a04ec0239217027e5274605817292ab25fc4c249518dde1a324a4cfe121f123164628d9101c63612462c0d501ae3a322e8c7270ba121fe4628629265248b443f86270c52129c4a48654929b38fc2e08eca929312fc67e48c5918a0c2462948c5a45a118c43f94030dee231414d929b18c631bc635844f1559231691686f70d5e2314186801d02ce18a44a48ee3069a43fc66d852492931bdc231802505392316314807f01da1a42456d289082921fe025845d00fe0f0c22e804b2aaa018405f8d0d086608c431388ae88c7018402481f108c621fc03f80bd238e22b431388c5078639ba456c04910fe01fc05e91c70ce2012443f807f017a22b48e34947810a022c6b6455b8ab613041e849438a4e343c35a88ae923b12ac24384d71fae024a48cc57f0a31236e7688516915f504c737487f90fe07c446281f1115d235661e851491931adc27bc4f71191232e3aa84f1266d232627a802e918b012410e85e129f922fe29484ef0b6521fe0f8887f115f49445d9869090ff01240f8806108ba22b443f92090c4a118c74a48ad83e23c6c10e48a98962137244cc049043921fe024904290cb175c0d785cc90c704cc261912890c3013c10e48378aea2732411c1d701e11fbe36f86e316b51f862f8825f0cad1f7e0a8907a8f9f0d5413082988f8b021c82c434583660d1467742418bb6083412047b78d8a42ca3d6c7ad13a618d44e847ad8c72190c536475b99563bfa39bc5330a5e2b7a2dec5bd1c7616ec9fe45bd8b7a4ff239acef1151e082c1068ad08e5b012c20b470994a215dc52246a99e1e3e3a035c03301b2054c035466381120a847d445f58e2e47522d7c8ad291e48222aec2612991152632f82d104160a0227dc55d024e55e428943bd8d6618b216bc4a32342127a151c2a3174a198457d42a38cbe19745744297898648c2144c47b21fd090631c860284074d5435891548227097c2f88202818b0d5400dc6f90dee1bcc062801b004e044c12086d714c628541448a5122ae0a5c0e182a312a50a5e085931305924222144c6d706aa009c50a86e300360ef453680c527be044c144829714d2274c31c8862852f0a2436b8355004e2854371801b018a4f7c08992cf040a3c22144c6d7004e044c1aa8a1504820ef414b8a6905ae081414485e32992531c63242d78dae009c14b92cf14d10a5e14b88290dae009c1de8a6d06aa285408985db0cba291427d89d307ae083431c82d6852f031436b802714b6138c0898355142a0bac37183bd14da235435f86f30f9616bc53485db0cba1aa452286cb14e2152491b858d051e0a5a2d7c7c102261b5c1aa8027142a163e17582ff0a9f0814967429786b60e141c39097019a40b4128809b052d15262ed86a90d96475453844fb818a1b5c0138a5b0036298c37c86f3094e4444149846b0d264c943398a7089131b2c1f4c5891e8d0a8e273915705461442120c02706ae3904513423d8dc21b8c58541139c82009c500403f836a0632013c01b06ae00fc0898241047a009c51083e913850cce273833287d347dc76943338a2254dc199952c848b329c4364027822600fc1208fc10f8621dc11e801b018a009c9d182451da647a44e4424590fe292c29986d4804f044c01f82411f821f0c43b823d004e0bac00d86f90dee091443f92970daa1b2429f8a6106322532122c4e7022600fc1208fc10f8621dc3dd823d004e031437c86f30a721e7436a8f530c820fa42448a6714de523c162824512a11226244939714d5122637b94972512178410a924887d315b452e939714b108f6089824105d61b8c01f801b018a0d5c37c86f70de60fa42448fc10f8220ec2a4823d2ade43648ab8f5909f615b42ba8a3c89f749747ac840309ce3d04151811d09f600a429e81c3258e063a27dc9470cba253a151d25d054508f62738fc10f761f7445b8a2f0ada08f47a584fb128908f645b8fc10f8220ec1ad835f14721c4c2c2823d23e617143648c7d063228d211ec4e70a7a455c288823d1289152601f811307d2031400d93a323d209047e087c310ee1bcc45f8a2d0a9229343848a4f046e27222a4cfc10f8621dc9b7835d149d12261f48113007e006c062835727ae12248f48a19143a044c01f82411f821f0c43b801b018a0d5c9eb82eb0dc63d0437c86f721b2100c8ab8f5924ba288c32e936f16c617a44a144fbaa6e54b4162851107862f94a32448d827e05cc65d802909e603fc3aa94688913006c062835727ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x513c5fd8464858b0194162867b0856351428c862a858b1894032842d058a1ad418b8526858b0194216862506120b14430862b0c821b34196831d24b24b0a320c23302861474066864101da501a430c6250a320192313c3850199189603286cd085a18bc9689395085a05049b48d008a33189c312846726d23c8c348451186fe0e04066430980ca10b428883090d6a0c5c29543098a2208c403285190c4a0c2239ec0c50535190662285f98dde1a52184c42d270e1ab4184451980ca10b49a2451180ca10b499a862e86134da445742c580ca10b4233845f2aae4da46a5872d208e00b4a7384f112860c5c67f42498b060924289851107ea31fa124c58309d612dc63f84090a3104f614a88610531019609e82490cca190433c8ca9166a1614366952d065a019439e4249827a1b349d582c504920c22162c2c52a590926320913f10ee1f8c09e93ab0d9a0b14366832d191e07842fc8e31072104f609e85850c8209243328679166a32a2124c24906134e5c6544249a9c604f42c28d550c82323c363913f1116316443687bb10fe0ba41798309160a32245088249192521fe09e89b710fe04fc4cb94e2936f1ac428d862a932f149c31389510d6d21fe6aa86410d9a0cb439ec1e11c5e17e66478cf50c86191c4cb8b84827b19c409e42498bf20bfa0eec0251d4904f6a71813d062e25ca09ed4e3027a04fcaa5852910fe077418693e9044b329c34841dd827a451435694e3027e14a443f954b0466485c6aa86410e7a05c40df8691228203bc682834d1952323c363822513723fac508824903b91cf639e810b221a2fcc5c48d43297e2eea09ed2171aaa190464786cd065a26dc89f8ea9027a21da4dbcb891a8626dc69b8bba9337266c7f04bf39d5608948e78e588c831b346aa86410d8a139c6ab82c50cf219f454c94e70c5a54dc3118d4f1f6e2fcc0d782f519a2235463f804b289d353e362916b0236334a316c6c509ce2a64196862c953318a4312852702860c5ca3f8fb68c5b139c6a981bb25860e242bd916b271e54a478e42c585622a6409f9537086218b4119823110fe0b1463f817119622c3a316c13f09ce353c31681bb0bda0b142bd939728312a6615884e7065a0ef431885270c4e4ca4362952919d118c611882b109ce050454c802e877b18c41de92b69aaf355432084e70d8a149429194e3062e314a54cd3292a511906366864116fa190c54c4d558ce24eaa6a9c31b0642148496840658cfa19ec6a880cd0286019429486292591354639192930d29353e1de9126827b1f8c09e46418c8e19042998aaa9a971c8c6a54d4d9e6e175a4bcc5370a6625e26a5cb7b1142349a6a4c6c70ada16247944d478d62147c3174517978a145a582cb050c822c326a2c67b085618c26a1cb210c822d0a5c4cbcd0c822e225ddcb810c822eea4dbc9b70c8226724d1c4e9134535061f8802e9a7f05044a14d3d827e1d5421686b1268618bc2d1859f0466033403c940684570db41154d3b8ade295a69cc2310c5d34de2b993a093471b144d14c9399264daa699c0fb063d0dde1bb80cc99b310b4a9b411f81fa047a1b7c36f19b134b633294769a5707646934d298b2e1de243ec4bd10f9349e3918be89a3f318c51c4b5b8a6e2d6a1dcc7270771347634286870199319699883228d131c5c33986890b191c6e3398c6486e70d4c1b991e50e363354aa2917e92d3176c3648968980b0f5c085915e92d31ae44b44b8b8c7a2e2a344c6891809346e25b8512970f15fc38c84e922d653bc2cd934e820304045c34d15946215d45154d0d817a3bba541ca831a1a121c2428d8c9a1b3a5c2478d8e9507364474f848b1d3129d6541820f14e92c767de8b1c86f748dc1bd4d0983b6033246dcca10d29018603088da9a0f01849704d0580c24c0a4a1c061128513de03084f6915f018445748d580c22352465c0611195284e0308a12858b018416242b580c20ad25e2c06117892ef60308bbc8b5f01842d7479580c21e52450c06111411e4603087908633018418c478780c21e1a116c0610459340603092ac99ff0184a17418f80c2063a1e6c06107990dee030837a956f018455b4cf380c2536a677c061279133a6030924899c301848354cdf80c244da66cc06127f519fe030867e86fb01841be4cd780c23782669c06129010dbe030836e99a301846864ccf80c24fda665c06127f1331e03093ec997b01848a14cbb80c2482265ac061242532ce0309030996301848d84cab80c2464a653c06123653286030902c992f018488a4c8d80c23c0a645c0611e61033603080cc805f018401744b780c23b42100c67308f612dc10082bf0b19265e0e18996990f16ac8f246cf8aee0f8c36786990d3647f48404b5d8a6e2d7263ec673203931960308717283a4cf2344c2bf04021a24a884c05a17a3014a634a9f8c8618d454f4c638ce655b25aecb5d265d1a261e8855b0d110d0603085e308f6196c134834109ee102c85f434180c211ec2f1865b04d253c404c8f2b0682102c1fb906a825f1024097409980c253c40c3914908f60d1c3c886591e06026419e4c5584c24f540994b7f96fe1b7c51c4c4d881a48a428b4c4393363caa19fc0610bc6307c19f8f2a980f15f423d80ad21ca15925c6c57924452dfe60388c98e2e310a19fc0ad081609a419f88c896ef2dfc5bb8b8c825f) (ReplayFast.packedGroup 6 0x3e25f3c6d10cef21b4437883f0ced1a8e351850a97bf4a7c2038ca5042a01825e9d22d19f1264606e806c930327d42b889f88b37166c35b497d92fa14bc4c04775a63a1dd44c84a99a71a27ca367c5e11531190629786ce8c7f190431f48a981c622a229dc0d10a750dc634b8370830312bc0c04b8581c22e120e5c0e1039504b606c812c977f179465e4bbb83662f4a5d8c35518a92a7e2d1958088ef15f423b45a78e32169a2f2c5e5153d251e0438946975713ac60d4b9b8d8a0c622b4c5690cad19de35d86768c8712ac5f343eb806a0faa140c65f05011096321842481f3037407c488d854e22321b8c6e506e11dae2be876a972f037c6144011833600420c0c19b03012e262be953e970b12b485641cb8336072a570c6e31e111cde39b8ae095db288c4a781c314bd2b7639191308e6f2b7439b853915d9166e35a859b29dd2dd682d841780aa105a5b8c6b720b6143489749ab8a6614fc4d54a6189de165c9c34a4f949e15cc5304b6d93ee15dc4fa4a9d80ee11a22d8c0cd219616c429240f183aa0b9403c80f094272e6c5cb8571175526b65df852f179d09ce13989ac93a3294c2bb8a46937328742bb8a1a906f20dc4e349a5949a15dc52049438e4a456c4328d0886df0d4c1b74395872a272231dc63b19ee2aa22e9c5790ba51c4e07382988c3318648b5459b8b361c4a3c3c5e109ce2ff493f83f914251c4e1a292be8d1f344468984471d351a0652b8571148118ee2b989cc8c4b15cc53245e7970a0a521d9c53f0a6626921d8c72507620ecc0e78c8a8ba71ac42cd8c67186d08fe8e8823e8b3b026c2514517a71627da210c4f32945009e6318026870b0e14340942482cb0fe40b2439d8b5643ca1cac577138d0a3e30488ae847f08d415b8294836f0e541ce41658bc210343124065a41e4a245dd9406804f019401387870bc64b3c475823e804f009c39180650d9a05942bf94970a2e33442ce948f096e179c98586950d1a0cb42e9842122422ecc650828f036e18322f3cc7f2571174e2bf84c90b991676013872300ca3fb434a81650afe3534391868d0d2a15fc36181f90b3a13241d285d28b3b1c8c34a82e51fda525c2bf80cd1db2074c240859d0ba5145e00e840d16da525c361860b0d62145a215d4a30239059603280270e4610aca47846326161a5417185e7042a059431d8f2719ae427231dd0bf00c9179e9678064836f023c0db8b7088c71c8c36186950b024b3c1478592885701940138d4b08c600b4215446380ca009c6a585e3171110ae01082172929100686c857b08c614921f9c6c30bc63a52184c1bb0b65089e8e88226856332ec66f860a847f1b0c2f190bf1d2a1e5435b84051db23fbc67e84c30cad009e18482b100ca1b34013823f080252cca4b86110d620fcc31d916087e71e1c36183f3190508fe01382b1047e02fc2149434847f0c24013823f0d9a2a74985806505620c249678f5d07e6050c6458b74847f08fc31e842b13a214f44af442b8a5e50b21f9c7870d1e26e41cc8b74826f10042f340278e260c241588065027e009c4c4842b2401009e184806505620ff43c386c3027e4b3c013840507e618246698bdf0b5e523c09b84f3031e449c231c1bb283110ae06480cb0f0e1b0c09f84291312471c9b49343128613cc27791270992398c9839141215d04de8e391d11766473405e8c511709009e158806517620c241fe80650b5e04dc3058b710c221ac43c38027085605b4234442ba28a04dc0848469036a01e487c84630856328497782989763019415883fd17622f7e1f984050d864b3c3048cd324623b625d8c06505621b0c30586110d6217948898bf908d127465d8863d15511c4e032830905620c943c389d086130c2403282b1241e4a243c386cd0e260194158930b1f690c261588065295a0c225ddc45d08c6491a1fec3fd217d2e2e4ee866114552e2630590a70c1918ee07d811d00a62db2158c2b10c76309a5c2d37905312c1666892148d1f1c94347860b00ae334458283228d1f1acc34745e7a92e182c35885e711a92dc635989b896db1844306840d19bd2c163af8bb32602085a347c5e706462ecc8e6868e953f0fdc3054a9d865a07840908dc11c5e55f431e8cf493730c7c4dc831c953317943ad49d1a8d21d7c7aa4647856e547231dc6470c7627424dcc75f28cd0f1e05f80c903c50ac6032920f2512015c2f086c3078e0ac2389c5e10d86448474a80c11a8e4e521e3d20f2512015c1fb8cd10d86178474a80c129c50ac6158949709ce33a2158c6c308220f1ca7382b1085e2a6429145a7870e169c38949ad935a14bc4d249b78cba52f233dc2f30cf5265e2bc86fa8cf72db4893406580ca19ec4e7887f8c7a299a430d1d1238e0a5233ec1d922b519ee36687ac8cf308fc31e863504e6258a320cbdf153e2f7c5c58a9c8c3313a42bd861886bb1ac42b0406580ca1c941ae4631817602fc2d9462d86ae2dc21dec36d28610b1636284e90d6d019616280650d9a0ef228cc4030a3211a2315d529005d189636284b719d114660238514877b10b466c84e7065a149c9c38143077a19ec33e80cd280e03ac33c8a910c590ef62739387085a149c31883bc858b019418482c488570c6c0b38322862f0ffc04e84a0861310b409f8d3d26861d5468784f309de26dca75862f1f6e08c40d788cb00ee)) (q (ReplayFast.packedGroup 6 0x94e79c835f04a5158e4e88a0b117a23043638f3906be07b439982a104aa4a0c43480df1f3a12f40cd875085e3197497d8027173e0ce41eb810b22be19740138b9f07c62d2c55842d3951e09b467a8027137e0b4c1788b871b390bc60138cf5151e09b44df82d30cba1ae45cf83d707c60bc44f786e310f21bb434e87cd1abe1a0caa18251066a0d6c38886f121b10bc65cf86b9161221b49b793971b3d0b4e32e89ef1502358c2b589811156229c50184e91f8e0d7c0f6886d10ee4a0c43487c70fc6161425e819b1fb6158c16982cf02f21d4475f91651f3a0bc412a4b87a7822e1c4c04d5f8d9227fa547c65d004e1a041ac8a8f25f6357c344865d1b3a34bc5cf820b07c62b226afc65d25f62a043628d5f14052a3e547802722d226f26e0cb9f180a0ce2547c68106b2009c54786890cba2db45cf83e315091a2638b8688951f009c54086c5151e357e32e8b4b0ad6164c9e04a818cba2db45a58a81173d33d63408cf50cba4bec4f846898d8a54cc34447158e2a531a67ac68113852f9e4fc917313ed2e7e35c8be70d321a5c8f04b059abe14bc66c8b22857f031c15f8d3695eb2e7c3308af48cfb45a44ef43b9960a33d433e86f9077125e64bc943698f331e44f34dbf8cbe19745634cff93c215dc4ef433986721a5c3509296912f17c444b418989d20622210c02b08412f963918be496d317b45b444eb8bde33fa0c8c4eb032110062738400867f1b0c19f4baf81c22eba321c3bf0c8516f62c285bc87d7114c1f54cef81d233ba080c57b020245aa471c8e30cbe4882323c64706451a0639486809b7719845704dab8cba291a6cac5771b2934f61308f77152e34f400e8021167e366c3598d53229d366e099886309011a0698586809b2b19749dd4d918ce24c02540c3e3166d08ae192822a94fb3f0ca984a7785c24b5a340d2cf0d0229dc53e8ba7004e45a497d8a809a5f0dc4697887894fb280c53bc681259e29f46d58a77004e4fac6cd89df004e19746ca4a77804e15fc9f586c51b2229dc61a8f211b2d36469f589bd0cba4fac6c84dab8d0229f46dd80271f8e21b441f86df137e480c1eb8daa9b772b1c32e8d9114e529f634092cf14f9367e59483e3166529f60138a7d1b3e4fac6c8865d13bd367e6ce80271f8e21b436f91d313ad1a069678a6b259e279c6cf80271f8e21b43dd86c70dbe31e443c89cf13fa1a041048e349b3f009c9678d9e9b6f45a45014a7d872a29f26d5d1731302474a6d0c3e30c0d367e4d28c79169536769848b6c9b3720dc53e4d978e4a1bea6cacb4b25f64f026c9d5510839364697d89d69b1f508c4414d8d98de31ec11c8bf4904701e44114d8b969629aa6c4c65d0cc2279a5f2c57925b5059636184e922e62f940b24c4b828213cca0c48898282222248ec0d7123916ae33294b8873b15ec62585ab073a4f4c326933e9b0b18441f983f89b07139c46a4d6f8afe0ccc6b74d818bc6196c14b94c89adb08c41914c778d6231da582c32503b212321fcc40d07f22c1267ac1d9027e35b467a81769aff0c9443d4d77873e512a5b4c2f516d135d628f83228857139c8ab9529085535be8f68bfd09ce10ae121842a9adb07646b5c13f02e535a63618cd298cb0db46328cd49acf19844fa4b09a3ba2c226b2c0ed053909de13b8d769ac72d2c5014d618e4e4aac2eb886503b7076c1e64d5f964e14e458a456986aa09842b44a979eee014423849b383a2075c1e649ab8dc229721b7c52f1365098e131836e933b26ac5c085371339125e24b8a96954b14cc68c4a7d8d8e1b7c7e3887910da29f48e9865d14ed29f653e86611549357665085f49ab73fec23347158bde19cc38a90bc9ab3012c77c85d68833106491c86589aaf30ac0b84d538dfe062a6a7c53d28d9263e29b898e9a9b0cec88d825108d642726a5ca5b0ae229126a3c20b1a11019e1f180669a8b1b843718ad696ef09849cf43df87be2dda6a1c6bb20c934f67bb804d08e1041e01a81069a77176489c4d37879a195a5d3c3a1174d34d69a68e630ac51c5638b94e509021c5406492a49a63070c4f24d2f8d323422694c5db0c3d18963128a52989715ec62546898e2e19cc344870e9a4b27842b789e29a470f5c3b54d218ce217a49ff4ae78cba197c5734619a79e186268bca270386298a5d3cba70cc22bf2689cc3905892c3e587849e9a2310648398654974b15e45d24c798cc229025dcc02d177112ee2f784bb19fd2ee62f78d0096fb2df4aac92f89733394414a43df87be2e645dc4c5198a229425d2c59718f12e661ee83e117490f7e1ef83e11731342635d935e9a034a5432a4189805615ec23f818888ef11dc0174cff88f2196a67bc4c10cb126ce29b89b299eb011c7764857a0e6215a65ece3b088238e2652c857211a112e652844b08b6113c22a8d209977106491c914c995317a490a4ca58896329422884491a61329669284571d71324e0158414990705cc91e444b9906324c225844d1a69324e69784531d91323e6478cf882a339ec0a88dea971f2e3c3a980d11b21323e73a84411cf1320e75e8eb708b2348a633c055082931660698f7a98ab00cc0188006839b03640e6468f8d1e345c75184411d3931462b78a5a986f519c18f4c29827e34a2582ccdf1609212642486d0984f27e42b789f69837272c2b789c897e734ec52640f9895e) (ReplayFast.packedGroup 6 0x416c5e2423b847617ec3088abc94eb149c29484ef0c61263e57793991661082e1058a7492bf009c69745ff95ce2bd22e8d2390d1914c635f937e877b17442ff85d1190e0dbc4af80271f8e21b43dd86cd152209cc36183bd0a624fc4174898e877b1744643836f12be2a44139802705b20ef42d5943f040a2582548c027186a4fac2d5957112dd257e4af853d0a6e2aa24b0c7590d01257e4af852f12c117462cb85790ba12a3e28d8f06906b12e4a1992a88e9f21b443588251dae0e7206ac0d50cc512e62558485110910de21b883487573e6c3f984b92b0a0eaa0a5cda50e9e2a3c0a5815519992a3e3a78c85197d2a0600e8c9294cf12dc28a4a41848604746688d328993132481f4a23804e21a2502cc9705390d2e8e8946706952746a47802f042a2efa444ccd1111200ba389c7130bcd26e623d8ed8936f46ac69b4333a2c6453218cc319066526962f193d2931f178ca3f497d83e2089a162c4e90af6178c1628189189a33424bdc60b0c1a015c45743f787ee102c66843b9a2fa0ee23c8c46b0f2125a61e6868c92cf2b0c31c8bd692b31aec4db48c98afe1b144644957aa4e3b8ca7148c995220e946b0420b841a082c56247af8f5e27923d8c7b112ae08344b348bd85ee5282453c2431755104e84884130a29225e17991248eb717bc3ad485986aa2dda3d8c20f12b11ebe2b989e08e43347432b471b827e4fa44d481728e3313c40174717835e506238acf590b060cca387d2d525791b9eaa4865b0d0a0f42371c6b5115d1a2623d8c4288f311e4017467f88f20fbc2f7941486df0dbc58d467d8b862f12313d2a10cae09a401745ff92fa14dc29e8b2e8b8700b498745ab9a9e263c5a945a784321a022d2c65f1a8d0b7e392835705bd16861eb860284f71aec32f820f04f5167623a86588b371acc1ce45998a6614e452540b988f615f4277847323b645240da84a3013603341e680b8850b1c8c33895270d2600941428422851b0314211802525ad060e391858108f60b7c79584a300a2026c149828d0d261ec43c88183079916362c28aa085bf15f423d8c1f0d5a1aac2b0910f24ee06d42ce83cc847b4f7435d885305be08f41078d448ac70d5c3938edf22e913f63f29066874302741ff84a4873b54c42d5920a813311ec0998bb10d6202621cac395243234ec3b54395a4ee45241c3c66517a10e161f08aa483b7074c0ed435d840a24ba183c46b2415094e967825303662902178c2f9112d06ce0d98253259e0bc49e28307004e2d2c535839d004e297c52b86e11f9a21e429e85390d92253c5198cd914cd0c1e1ae81b3060e009c12992cf18f2031469e838707410406614859702010c1e967825313f90bc60d9826f8e4641344508a9083670e540d9826f04a64b3c4d280271696297c5268a6b0a5e3f34370885914ad09be0d992cf04a60e544d28027169629ac2d0871904de0bc20d9d2cf06ba06cc6c480c5004e4b3c340825313fa297c526852f0daa21b443b87c70fc6158c50882eb09fa29ac2c6838511920d6c18387148ac70bcc2e944fd9e724dd47ed41b386ba009c12992cf13fa31e406281b30bfe0e865088a6b06be1b1c79c93750e650e5612992cf134a27f44a7940514990d7634092cf04a6288a19cc0c506b10916122921085e3169c33f870f0e22169431342d387c6142a129c25305e20b4c013833885e30b4c178825306ba009c1ca92fb106e37021cac027160e4f0459386e310f23f34364853d16522c144bd435d86ba1a041698253072a291c1c3c58d070e48dc6ae439586b21a241d0435d8cbe0b4c013839485e30bc412982d32952291a178c25305a6009c34089f506ba45a469e82f0867334f41ae425385a613f45238a0504a64dec1698027067213f412982d30d02197c9bd8027143628fc5238a0913ea28ec297871705d619cc2c686d524de1c3c1ad886d10ea0834103858519f61f1c41d85c30f5e425a27ec25326f6158a129c2d3004e1a042cc8b6d137245a467f81b304a6274451d8b8d257506ce17981b284a73f1c4358ed70d8e1b9c35c8a0914760bac7a7825309fa213a2ccc2d3004e4b3c2b1859b05e606cc1aec67d13e906ce2388f77229e44949408cef003a06cc0c5952f10c6166423e835c8b37009c2cd8339973e28244fa8a3b0dc60ce42808fcc8b37166c6d585ff8b4e1c6a2cdcc7d174d158e16980270d8e2d2c32f856305e6166a2e9d1250e424a022cdc6811436277c892928106b60b243994563804e2d2c32f82d3072b1a04178cfc710ee1f8c43687bb143628244fa8fdb28c63ce461a8fbf01be4172169c2d3140a0b4c179865d004e0bc42b883950ac645a42cd8fd905e634f44f189e90bd20b122cdc02722d215c42ba83d71a7a278c96c89e48ac719740138a03278226047e384e910da20fc2b185ff0bb20b122b1c3d722e90e566ce839485e3009c2b182f10cba358a2b1c0271502009c32e8b4b25f62e7c1f18ab085e319742b142d38cba0b4c97d82f1114e15c41ca883713961b1427485d30b35229e32e82d325f6009c5cf83e31392158e0138dc085e30b4c013865d19ea497c10392fb151e09b417885710aee158c4e089691612229c9e188bd27992c2652e8a59117b3ce41af825110d21994aa448a78cba4bec4e089690d8a15ac01384e903124ae4a94810b1e9e29bc341c5e919d1))) (q (q (ReplayFast.packedGroup 6 0x120c243843e80eb06fc2298c7500b233e4076845508ba01d42e788e91c962ed4213851f1e0e222222ac5cf123d114e73c8e7b088f115473f443f9dce39da208c43f1cfd102e2298e7e87bf116c73f43dd8a4239d21dacc4106a709c41a0c6511cd10cfe0498271236e39a2181cc251cd9025e04b8db28583201c92242bb985a1bea14bc20928c10a060139282848f15ac123871d2772009c14087af052e189465c8302852f0a043d7856b048e1c749dc80271f8e1b1c4358ed7057616147a382c119121c9428b927d052d0b062b582470e3a4ee401382810f5e0b04181c98722d2145a160d3a306824dea15dd3a326f615ac123871d277211ec8a48aa10d5a1ac427a86651b2e196c6038a231912128c24f826900a23382140c2bb130e15ac123871d27720a0428b42bba7464dec2b582470e3a4ee40138cb90c4a3f1c4358ed71e56178c056825f22b2102c27b42979636261a140d3090c75091e28b82970576091c527937b090618ec16882090606261c2ed863922f20a0442387c327e20c1417782c086070aec9bd838b04da0d64379833f27450b0616887e30f3626c47ee824f02a6066484d85730efd0aee123886706ae0d4c28b94870c760bac3d78a4f27e21f0c43b82370575091e123886706ae0d4c28b82c116e61892160d4870f5e0c9c9dc8027287e082431d42bb864e4ee2123c247052f03143d742478c761bcc3758517048e261c97d8f352771091e136838b06b20bcc37b93a30bc251fa11dca99145908a69618bf70cb1074e2c587a4830b0c0c9b987c10c0a205435140638452018c5bd818504a6074c85f86710b8648e2114c7231aa23fb415d85ce80c708ec11485cf16f61c8c2e6818504a62aa40e980630af22ab42da8cad00ae0a5c20880070786091c0138dcb1b9e374c66483df095a121c395853716dd0aee33a90450a51091e0138dd48477173c39181d316f606141298063155a08ec02b8ca484772dec0e985cf030a094c031844a84531c8c55681d30452173a0c2c71f030908a651689b31531076e42b844a830b28043918aad0b9e08ec3918aad14a2074c51b8b7b0e462ab42e6857903a608a412381850b9e0f740ed881723d614d44d989a0848f2eb45ce83dd170508a639185cd0af2296c3918aad030a17342e78229047726cc64f42298ad6076c40b8e6714a1076e1029298830b173c5bd8723155a074c114871f1366076c19681848453074c94486110c1a41cc99a41d38b9e074c0eb81d90452173c39185cd16f608ec5e381d32b020ed437c829d15e6328211dc5cf03a6560439185cd16f61be422f81d7098e08ec65080cd05821c4a11dc1d703b208a685c92d683a74b5c0e9872316f62ab41da822908be048412982c925260b8423480691f0e007c9da8f35193e0cb46dc8dc51b7a08ec6d941d38b9e08a412392d705764a4c17381d30199091e263845e845308a405f84c7286908a696b8b7b0e46173c5568121076a094c15d9293286a117479a8c9f019a074c0d5832d0452369c6e28cc1048e25921dac7230b9a1be42e792d725260ed402b84472092119c1e18f350576131c6828b91199646b406681d3035604d41968320888f56042e792d725260aec8348aea87bf00c401c8cc8876b4b5c39182bb0b9e117c23484c720920764ac088db1e6d0d2e019872a84cf157ca7241098d621acc08441b1961206c4223843f19cd06c671b845919c90616090840f04a60f7c64f8dbc811f33548bf826704d20bccab8836d06a60e2c39287290e5e0864047865108fa12fc95582e5191634140c281b104560ed434087b7135e4e8c94d8121004e086425e834b1b520b0c4718b4a897b120c6388e251bd236c437d94cb093635ea1dac72508fa45fc1338cd506a60db4047865125560b94682822b05e61ca425f86532ae21cbc10c826904a20c9c1c58569076a0d2c90a8121193e36c21dac2c90e4a317c7298c610df615ac2ac9331074e12f421183b4897b0f44773852a86970cbc25e834a897f0d4c72292a319162b0225ec2b3097a402c380947486970acc1978c6d0df615649988de503460d9c3eb87d9069612c472f434b85660bcc335861306960c8a23ec08f19aa032425f84c108fa4c7a1dace211cb6395c2df8b3d15ee09ec5e5408f86a645fc13482f32a4a0d2cab8872f04321c9466a836d064e0cbc1da86ab0c9e023c37d8323064a4cc42a39533183e155c09086810ad2327c6d48db11b5a402ca5a8594876b0d4c8bf82f32ae21cbc10c872504ce33541b683270caa19d443481852a66322c06683b50c6a325c090833d0d0215a464f8c1d28fd21a61a9917f04d20bcca92834b18c91cbeab88ed90e4a45fc328868c8ad32a342b48b4127c22b3a31ac1d5045515a655e8b4115f510962f182610c2215a40568a9683db1cbca6440df86be109431a81ed1e7245a443492830e66037c0cd82ad10f92c6e01393ea8883110458d4b4d8d6a35b2597cb211f7e2d3a57ac6d11f8e2bd2593cb9516be0d7c5a64af58d922e4a4b4cb8b169628e2261d33915ea120485f92cf019602fc06484c31b0225a434882830e4a0b9a58dcc5500d92c2665e8cea8c8f1acc3234af58bc618342f18af4960b11742944af5a672182c02b8d6895df1c8c346864d0986182c5f2923095cf1adc783810519e52ac606c80729553039c9bc4a9181f6) (ReplayFast.packedGroup 6 0x33e4076804b075e39ec01a8cf901da39b41c682a50332000c6be8085000a114c73c85c10086053c6f585211cea334402f83bb1b25010e0428c591236245c411889c806b06640018d7d010a00142298e79019e01640188e7b0b8205640fd87390e7e3e6c41e878305562f0c8dd8e091bd60d24878400388a639e406780e501d2039c67c8e6d1c4e0e340cc8e7b006a000c08140358b8205647d681fa800b39e4021800518ea12c425684ab1d0239d473b851b2449001604b8d7d1cf602cc67c80e71c4e056473c85c10e56035473980971afa039c71380b319f2010c73c8c75000a00cc01a8db31c860b0473a812d1bd6147454842c1812e35f40738e2701d202cc67c8e7b0086114c06785211bd651540cb87de820701645cb82c081ab39ec0598cf9012e35f40738e2702b2010c95b80d4812f02cc67c8e7b008639e404b8e73020605448b883dc8207025c73982cb017e010c05e81031c4e32c473680b319f239ec2298e79181e310439c874304e21f944088e69203e3a043288c211ced025e16580bf008602f40818e27196239b40598cf91cf6114c73c8353181e31043a18271102239a480f8e810ca2025c1d4c4ab1ced0d4e16580bf008602f40818e27196202cc67c8e7b1cf231d40a881571b6603ec290851d20b62f140838e74859702fc02180bd0206389c6588e6d016633e404280590b0a114c73c80cf18e6120c24384910926123c73b8e73078a54541338e0906a63a0425882a70596303c39c87ff107a19b4335819f0e0d0b2e0598cf91cf631d40a881571b66015416580fb18710d4e24180431cf2121c73b855b18ea4892165c05519a5040e0598cf9006239ec02184531cf217040fd81590e761cfc3a38783178638241a98e730596120c243810286a702cc67c8e7b0062114c0fd873b0e8e0cfe8498e78843739dc2a384ab09fa4aa2059c0e51afa39e419f8e73091e086c73a8e7b01d6389c2e0804308a6033c849874b0e9a1e0c40884d70166423c0a783418a4237aa19fc21b1cea03b40218c7507861174a32851b21c21a4210dc0e51afa03ac7138e7b008639e463a821b1ce6012c19f8483090e39dc1e2855b2a2a099c2a38e09032a0d040bf80f318790d063bd881102c10cfe73c84ad01d6389c73d8453170a202c40487f70e8e422c195c0e51afa0b2e0678090843703ac71380e51afa39e4247895d1709084673c80cf086e202c3fb898c820f39b472181071fc60ea20f3cfab042106067048103aa2e39da06ac0e519f239d422980cf006e01b439c8e790fe6263204bc4531cf2033c8ca82108087010c73c80759cfa01ae2dd8e7a808739e473e84af08a601ac73a821b1afa01d471380eb01de33e47368031002e39dc2438347123a0b2c91f401781d633e40778e6d008639e42578453019e005c26b88090e8e0d4c42f401781de39b40758e79095e114c05f8c750906123c328864d1ce639a41e29231002e1e847d5810700ae334a00bc2710542017c12a918903ce005c7218cf3220603540d081a51c12040c6f54075810a017c73c8453175e010c73c84af08a6025c67c80ed1cda0a84734807510161fdc32894d11ced025e0cd8e79095e114c06780bf012e202c41684d70906121c2478e771ce60cac91840978062114c7d5809680873a040218e6d01de389c02f84531cf20cfc441880b100e0d04415866903010d0622987f710990cfe71380851cf2114c5d74043810a017c73c84af08a6033c05f8c7505920a9c4548baf101620244038e271f561d1c41e80430f8a03ac08381a51ce2382467c83471bd600c473b8103067e120c2478e7319fa3c1c679421b80d639d473e83411cee039467c8e791cfa10cc10d8e72886712e440488011841086e73b83c101ce389c0cd80e91cda017c73c84af08a6033c10d8e692206198a10dc0511cee03a40728e790866041c1458ed90435041e67c8d0b020e390a219c3c11cf212bc2299262868339e42578453019e13740738e2700be39e425784531016201c3fb834122160042035ce7d087e01ac73b84331afa0d060748340886739f421f806b1cee10cc67c80ed06830d04736443380d639dc1a08e6d01de10ca1a0c2a705420d04740443380d639dc0588e79095e114c06784330e721d0c41588110c9110ce713803108a6025a035ce79095e114c22a880b10123eac400874700d639b407480ef01da35f47138cf90062025e0fd8e7a80d7114c73c8c75054a0a9c1508e711d0239a40358d7d090e0ea472181f3088a39cc02b821119f203ac21980971c4d111695485470a962eec7044433817e0f0c22e802f0866188ca214211984a3032035ce690592114c73c8c7501ca039c67c8e271cfe5154619844500d622047218db30516084222ac4531cf2033c26b84871afa03a460a8e6c887f39e473e84af00de35f407280e700ea33e47138e7908a6033c05b830382b239ea05bc0591016201c7d58011000601b203ac4531cf2033c26e406f9cf239f42578453019e02140378deb00b6069405b406f9cf239f42578453019e02fc05e80751c4e03ac60b8cf91cda00c41818bff00dd0c0e1818cf8868f33e401880591cda021473c84af08a6033c05e8487123a135c91f826d04e2201c6858e690f8a010c8d58e09068e39c203ace7d0336021473c84af08a6033c03a80b7907a02dc403854709ae)) (q (ReplayFast.packedGroup 6 0x2ce03780b1800226a2053c0010892115c7398cf900aa01fa04bce7b1cf2111c73d8e79012639d403784f90006148473e85bb132a15040ae881d0f66389a049ce7b1cf2000404b80930b8216ec7138e7d035e05740ef409789ce106c29340959c4e3e3c30b8e08812739ec73c843d00de13e400189950a82057c40f8d8719f101be21a8e7b1cf213e400180011cfe01bc7ac86db0bd635f404a842718fe025c40f873f181e33e422e816922e6389c2e08092812f000c63a85410a8616ec1298a8f1cf9025673c80011eb217ac6be80d7086a39ec27c80031cea119c25681691c4e17042a0881d12b5024e87c8ee71506009c5d0406f9eb201bc73f8e7b09f20004a1a8001205235f421a800308ba33e4607873f103e020e013854280df39ec73c80031ce611a48b9845f1dce39dc242899f0b8216ec7138e7d035e54ea035cf8f1c1100f62218e7e8007000c73c4011a1ee3e62001c011028a415400880031c4e01bc6d98fbb009a185467c803d028a000403581ab216e3bd42b181de80df01bc67c403d8022000c713800118ea00f40378db2807b051430a8fbb093a43dc0d581508023004401e806b82a233e2008c0111ce60514000822e8087121c775403d807a010c6d980031c4e06ac0a2902b0dba47b464f80271cfd010e0088e7300aa000c78f8e26807b39fc0008145002239cc1178cf9287200f422c89c4807b35f467c9439006233e473d846701f2010c73e403581ae32740484011828a00040088435089a020c67c40119afa00440018e27002e123c06b84d910121d1c8494011802233e47368d7d006a123c3a488031016217c61782711d0239a43288b671ced00d673681e719f100466be80110092011c7218db31cfe17ec247803d006a1fac1f685011cf500d63a49092802305140084017896212bc740837d1cf9000e0a28001060633e40018deb028e3fd46d9401180023e1a002c48f1061000e1818cf9000239ec0aa807b1b65000601a8e27000235f40728cf9000605140a98db3009a2902001c0011afa039467c80e91cda000c73e80351c4e39e422980111cd200141458d0b1562029c3a1401180b202241508bae800b00046be80e519f201640748e6d000639f401a8e27033639e42df84af000a1acc35a80cf017a31d40ff826b146a0d0c7048e71010e0e34a874001800639f401a8e27033639e42df84af08a6033c042801709ae2024403880d0e8e1e0c0e581c901220514000803b006200447218cf9209239b41668094802f39e42478e73002e39e405f8483090e48c473b4035800639f400280bf017602f464b80ef1afa39b40358db3012e1ddc049826d04e200d47348e09034207fc13580f720f1024e04b8749017602f405f8c971afa03ac67c8031002e39e406790e7136a024c7398e77090648c204bc06b1b6602ec05e80bf192e35f40758cf908a63eac607806f82ae39ea035c0eb01de005c0018e7d0c2e38240d09455000a01ac0fa80bb017a02fc64b8d7d010a03ac67c803101de39b473c80031cfa12bc2298c0d171e1cec15282a705421d1c7388e811cd20d0c135865104da26d473b406b817602f405f8c971afa02140758cf9006203bc7368e79000639f425784531a16390c6068b8f04ea1cec15382a10e8e3a0473489b50ca239da00bc5471cf2000c73e806b0166389c07780eb012e35f40018e7d01aa02c403783471cea005c73b40d5819e39e422980031cfa12bc2c8882f101a1372059ce79000639f42578005019e16fc0cd80b31ce20c546f5859110661e140e4814f1cf502ce0018e7d1cf202cc0e5838d1cda03b467c90331cf502ce0018e7d1cf2114c6c740979cf2000c73e84af000a03a40738e6d1c4e16fc0cd8097062a39c41c681cb0efa20ac2c840979cf2000c73e80e71c4e16fc07280cf1bd622043c787811f56025a01ac0050d661ad405e8c7504da09c406a4003800a39e401a8e730006040c67c95610e721d0c3f98f9b0fca20444c68e750a4239ec6f580b31f1e39c47049563020a36cc0838e27025b185c2a3855f255239da083c5c10972336c73b4103800600d473984531cf2033c07280eb020635f47138e750a4239ec6f585c1032e330c6d98047067e1d243b4881d1f1e150470484f925e9000e00180eb1c4e040c73a85211cf6053c6f54103806a39cc0728d7d007a39e4247898d0fea1d1c1954003806a39cc0028e7919f2010c73a84ad020639ec18a91711ce2000c6be4103806a39cc73c8cf9008639d405f80bb017a220464b8d7d091e0842021c52102a100d673c8035095a39d429080430641035651a8e68812f33e42298c0f156235f40749454808739e401a84ad1cea14846f58e7b1cfe114c0218cf902a2025c0598e270ede170441080270a8900d673d8035000a010c67c80d5062a0542021c0050d6a012c02185270786334206ac035000a33e406a83151bd5035673c80971c4e02cc3b78811248902ce04b8c3b1c4d025e0028453017e02ec05e8c971afa303c39c8f9b008637ac7c783451c11010e18a8004806b001435986b508a639e405f80bd18ea39c40018d7d006a389c0758cb119f239b41528e7b0086067c0d18e091bd6148473a8097181e1ce43f98ae929a20eec73b826715ce120c083409782ae36cc17990ea808733e40188e6d010a114c0678c250ea500d673881bf006a) (q (ReplayFast.packedGroup 6 0x1ce0188e73001216d40b48e79106a33e2035c03703f5010e0048043006249fa021c0431afa01ac0498dea80d704a420d80311ce6002400185290b2e168c0098e0901fe39e2021ce791cf600c47398439001216d425680f901ae257426b403d807a39ea018ce79006239d473d8003000212b421e80431016201c7d5806b1cee01cc6be8c0f19f201ec7fa81691bd6389c0cb811e80e712642f54043806239d402180731cf610f425680090b6a029c67c80dd09ae120c233912e814f00c473a8e7b00023fd40b481611c4d01ce73d843d095a00041e2934b1cee01ac405807319f255cc0b483ef1c4e40a40968b8480e700242da80dd02a204b426b406b9cf610f465b40439cea39ec21e84ad001216d4000806b078a064473b90291afa035c021406b8a1a13e473a8e7b087a12b400485b50006150440c881d0fe6202ca688e770a46165c26094e52466120c6be80d709ad00c602a8e7b001216d4001800101e600c467c845d00fa3c4c5fd815f09f237ac73c85cf014e150440c8a9f0b2e3e6c009806a806339e40398d7d006203cc73d80090b6a000c0688483090e39dc773872b095e165c73e40d1800639ec22b8c0f0e86204439f878301a200242da84d7095e12c42558e7d1d0239dc66d83b51c1239b45e180171c4d01ce73d80031cf2053c67c80dd08ae05444058fab2a3e01cc7218f7128a9053e02a800108ba01fa079c0090b6a000c00080f301f603f46f58e09033a053c6be85eb1cf202c47d3876f10220544ab98cf882a339e400085eb1cf600242da80dd08ae03aa058c003086a117467c8e7f01ba03ac4058fab00e602c4a1c414f81f637ac07e8e090006053c21a845d116e33e20a7c0fb1bd603f4704819d01e639ec00485b500063e9c3b48f0d0f021cfc5e18e271e2633e41ef8c0e824f00242da8003029d041e6048cf881d7120c24c83a909ad03560688003181e03ac39f88951cf902de734853b1cd902d673c8cf908ae39ea054c1970f1e047c3be4097981e0344864409381f62fc2038c483091643e46be406f99f2000c0388c0f01a900260378e791cf6041c7398055001217047138ef51bd639ec04b80931cf200242e08d5b1c4d025e0498e79020e39cc0048e7b0b82389c05b8435000602d405484b1095a12ac26680171d0239d473b8e6d08ba39fca2a8cf918661d043da83b505aa3ff46be4009820e39cc73c809300de00240938deb012e12b473a845d1cfe005ca2a86db004e2ae2093c0551de9025e00481071ce6015403780b71cea049c0ce8096825b121c6be40b7816e39f40d781071ce6015473c8093000600041e1845d098a33e406e80cd053e49c470480fd21d64bcc131802e824f39ec73c8093086a000c788811f0e72049c4c88cf8824f3fec004c1071ce639ec73c8093086a000c0008e270012117403d8e751bd612b40cb811f100e058208fc7f31f36306420e40099cf2389c05b8e7d020e39cc73d8093086a33e400480eb1af9002607080010bd6120c24c8e770956135c40588091f5620040fd800908dd03ae07080030062303c39d873f0e8e1e0c048919d1786120c0c040b79cf212bc73d85bb0b0a041c7398055012601bc05b8e271dea37ac08f80eb160a33e2075c43501d5047e0d280031f3620ac7c785911c12151c30b40eb81ba12bc2dd9024816f39e42c281071ce60154049843500de000c07080b71bd6049c08f85291c1211740758f8e824f06fc2c28b0502ed02de73c8e7b0b76024c21a800100f633e4441819b01c2000c405880d016e3eac3c18c0f00e6547c0e68d7d059e390c7b88e6c820f39ec73c8093086a000c00081071cfa16ec25781271c4e04b46f5807b19f2053eab08743102203e4442412d8336038425785bb000603e426b90bb1015049e73c81071cfa12bc73d85bb000600040938deb025a069470486170352151c0ef859102d220b467c8fab2ac104b60838e7d1cf639e40938deb0b760f5c049843500de000c7c7876f1e1a208439f85452ac233e40b48e7f176a42fc33c4127800205740d581de820f041c7138ffb0002024c1eb81071c4e049c6f58e79000633e4ab087391f361f94096806a820f0f5c0498001020e37ac093c07b134d041e73c8e7b0b820384049843501f2041c70480fd036a336c10d818a820f39e407c80931cf6170407084350207000c7c7876f1022137a07fc6a9131903e60008483091e17ac6be40eb99f2000c786873f181e01cc06acd7d28aa02c67b88cf0812701bc36d8e7b0126318c27f80010e3604fc9d8944b035a52bc15f83888127024c7398e7b016233e4631806f0db600dc27f800300021c6c45e887b027e3d54a25892b17e24af46058deb1c1223146859056816726a467c4093812601bc5fd4097a5ea382204acc0f17e235f2049c0931cea01bc00180fb01fa3c9c6f58e0909063e3c3b78f0d102239ec04a8cf91e26389c5c28e78812b000c6c38e78812701540378c7520c22fec07f80930bc23312049c3c3197501be73c8e7b00de029c51880931cea02541e1850f0a1a39e40598cf901ba39ec03780971bd6029c001800118ea17042dd8e271cfa06bca3280d51c123e3c786873f2a3e390c5478c8103bd035602a80fd198e049a04ac0b319f239e473d806f012e37ac05384f9000639cc8b995610e723e6c06a85c101290356001950b2ac1) (ReplayFast.packedGroup 6 0x3840108e77096a136c052880a806b00c40028d7d001639e42df80211cee000c0098bd28063002c73c85bf01c2008473b84b5001236cc21a80311ce601041df848509ae202c3f594cd1cf500c60188e75000a35f40058e790b7e00040589028806310d40028d7d001639e42df80e1004239dc00083c1006a39cc57487f7006100d60108e770782002c73c85bf01c212d424284d710161fdc57440319016013a005c0211cee002c2558e78801739ec73e81bf00160f7c67c8e79000a00e46be400b80163a040218e71033239ec73e80211cee022c0048db3000200d467c803301b207ec035873f05561e0c68380310b8239e201ac0091b6639f40058e810002010c738807100b600d41558d07036a382407b81b91bd6066473d81bf000639e400285c10dfa35f40548e73008a39d202dce7d00be39d402d8340806b010c7388e7b0332008473b808b107a1df4001908f1cf1002e005803480d70164035400b9cf639f40df800b07be33e401c8e788017010c73882b3033239ec0108e77011600246d9800b19f2016401980d900d73d840fd400b801639cc0218e71056639ec73e81bf0012011473a805f1cf2008473b808b000203842e08e911022013e0759028808b11742908c828017010c73882b3033239ec0108e77011600246d980030a02013c67c806b001601ec6be8073008a008473b83bf001236cc020800307ce1fb43b0811480f7122c84d406b804239dc0458e7b008639c40cc82b3009e33e40048db300d601cc6be80d3091655ac3a84073886a48b2035ce7b008639c4035807181c239e2035c0211cee022c0cc82b3009e33e41df80091b6614040208fa90fd601c41f3404f80b2114406c8f6100d5011624190f8808739ec0048db3000639e42e08043069633e2021ce7b1cf2000473e80051afa323474081bf007203842e080431cea008473b83c11cfe461c3fb880b02c1010e0008c8d1d0206ec0108e77098a033414f82b91cda22a4407864310b639cc33583c308ba429201cce7b001210d421e923d011a39d201ac0051af9005e0638e7919f2037402c8001006a39c40d19499002e32cc6088e68806b0b1c1124021800a35f401a8045004239f401c8e091cf600246d980030002028424c8e791ce611242dd85010a8200246d980f70006206c3ae9086806b008401a8e7c804300840028d7d001236cc73d84991ce614040208e790892120c01c8e0901ee000c0218e43210e1d8c3f88e7f0bf60fb2021c0051afa3dc40028d7d0042010c24c8e73000201cc71392d7261634341164043801236cc0028d7d004212647398e79253a120c01c8e0901ee000404f80091b6639ec28080410892000c022804f19f2390cab0873b0fd21d741f69253022d00860028d7d0002028c0048db3008639cc26080391c1200146be8e7b00060004136807b00420114027848119f2390c2a384510f1a389c116829f04b639a40f582550f423eacab08e7880f700146be8001014101ce0048db31cf600e470480f7032a1bf473c4043800a01ec6be4039800a35f400080391cfa13042af81b5019a336c0c68029003a041404f912504b20d5464682b9241a04f201cc0051afa39e401a8e7b0b7616140048db321f21264739929d0a022dec52540378002302201ace7b001236cc67c803300061c1473c4015a02201b2002ce7901ae00246d98039000639ec01a8e730892140484980050e9200540c940359cf639e40048db3007200dc73b84870956111c01a4037806e0f0c73d8e79001236cc01c800300e6010c73e85bb095e00d4395848319f23b9c025845d0745010e01b80731cf639e400480010086389c2e080d519f2012c22e807d011b14840b94043806e01cc1e18001020e00246d980390006303c04b84831dce099c2a380431c1100de73d8e7901ae00246d98039011a000c73a843d095a00d424184871cee0f140498e27006e1554133855b2a2a38242898547012a33e40218440812b0f14261872c806f39e473a84ad1cf610f400180011cfa16ec39584dd19f2201c1d580371bd5024e25680091b6600e421e8035090e39dc24180d7000617040b0880d0f0607245e1819b1c12099c73e407b8002262a039c435000255cc05a4043801236cc07b87390e761dcc3a3817f000206840cf8e7d1ce2130465a8ca7016d00de0b1822e8063000c0dc81af1bd61e3c7134013aac2401425c40098062002401b927f002637ac07d80311ce639ec9588cf908a201ca01bc0131bd600c47398e7b001216d4001873f103e49fc9588cf908a2151401880131bd600240218e7524fe148407d92bd16f6094a009c0311ce6000c00980fd1c1201ec0498cf9006e408403740938026000400480311fea05a47138e7901c239cc07c807b01fa38242da810280f700c47398e7b089e39fa009c0311ce639ec0008013086a11440594013825200c400480131c1201ec0498cf9008e49fc09240939c4e00c47398e7b001216d4001806900d605dc39f878317861f446be407b8026382473d80090b6a000c0008f8f0ede3c34410873f0a8213e40398ff719f101ce0018094802700c473980131cfa01cc30b9173024205a467c8e79095e049a039c0130b9e0022009c05b008639d40188e730012000426281b519b64b9c00980cd1cee45d42a3829f011604840398e27032e39e425580e12841))))) (q (q (q (ReplayFast.packedGroup 6 0xfe0a084f301a605cc0bb803f0a4a411c0a084f30f3e05fc76681b518c6228439181e328324a8c073833c82ff0074279802b02821d5401490d7111105de22e94dc82e7061c967403f82e6034c3cf84f3028214940da801d005253743aa815f08ba0fec01f855f02ee0dd4066817f030a061e30486c31d2906160149047043e026c19e417f86ea05040148235117a0c941cc839b19da052c49d417789e605043aa94dd05ee00a40bf832282e7034c3cf84f3028214940da86c523da45ac27d83731895024e0a082f70052024cac940d382ee0504279875502e60484362850f030a3a540a094dd030e0bdc01480d3036e0c8c9da8690830f13cc0a0802b003a00a474a88890732191a0c2c141005213cc3aa82f7030a1b5c049418582820bdc86b831c8303345c4a9417782e600ac0bb8c672a02050417b86c529ba13cc2c1842b18a60c8c87081810d220e6486b418189e60bdc62988bc82ef1b0c0b9814105ee048420386cf16e105ce015802918fe05cc7938a8102ee0074014816882e70fcc014801d043a0504a6e940d09e61494014801d119600ac63f80fd02e60c940b592cf208e05fc17b94830282537426284f31a4e0604a78830883031c34ab6417f846a4ed415b869082ef00ac00e88ad084105ce17b8141005600740148c7f29ba51a421688ac82d31b0c1fb828e823304644fd41638dda3d043e182eb060a2a541048ad882c3176c31c85a482bf10a4a6e87190a4d057661186fa82af1c9c8bd415583ea07cc6a98f2482a31054028829c829f027c0628294829315dc106865d07c6061209cc6650cad04b682a80490c5904a6375925e824f3f045074125927a34c44ed411f8dda350c3e1897682333efc507404397e2010c2f541178d3a045601386d082132f244a741078d7e107c57086ed059208143e694850529041641f820d1599040e8ab86f10db103fe08d81190312334468940f982921e2a004c01d001103de2f4875a81e715dc16940eb80d6080206ec5ed1a7103662b78e66801f1a1400740678d76019a06bc2c705b5035693f840081a71aac63b40d1864a3a9a065c6f1063102deaa79156806f0bcc01b861a80eb2e545af807514d902d60138fc681674b540c540b18a22225a057c4c32a4902a617486b6814f21e49e0806b27b902961c182f327ea17549f740a38bc6517c1e98481019602fc06489b6814300dc21240978bca274204ac58317bd024e1968c36811b120c0d94021894a13a459f802129e1020e2c0913080f73de430640638e46018c34640758d964952037d2d700f601d403785810d860e942f1872324ae3cda03dc46300dd01d6693806e80e7198442a406f8bc601bc57781331db101c693d94e080df178c96792d70c162f948d68d8080db51ec8fc406b9e5601ac028857d08f6128a035c2f3008a1bbc035802d079222ba035c4ef08f6443c0c380af005d016e39a8abf15fa08245a140598ad23172009c7b10025013e0c8862a808b11ec19e80990afa403416b40438492229a01ec1c52976171a01cc8270f92353201bc5e30266084c10a82fb08fe00ba01ac325077100ce271874e80631b1493f8bfd09ce3d641fa86831add00860269350802f1b24424861e802b0d7c511401392e2260c1048962802316041294005800a1844306845d080a529466f400b8b7a25349fe4005800a012466f860b056207cc01688eb0d86334c6c04009805234fa002c6c3217e182474a4003836a04240174001800a389c0018483000239cc73c8021006239da001c003002233e40058435001236cc0198e7901ba01b43a18811004253a473b4001801610d40048db3002233e401980010e7601ba000c0091b6639ec2808003002233e40108e77077e002c01984351cfe0fac72180010fd20f9c241848b26f235f2005c01119f2004c739840b002639cc0108e770016121473c400b80060024009915f1b6639cc73d8501132600440ba81391576008473b800b1cfa12d41df8cf900660f9c3f387e508da1a7c2a3818b1c11002e0098e73002233e400580091b66000c290851b02ea39ec28a850108a2264a009ce791cfe00246d9801119f200cc00580211cee000c25580dd08b201b43a18811002637ac290807509b9004e001801119f239fc22c80091b6600cc06e806d0e723e6c7d5800b07860014713800112523e3c0d28e091cfa1314a3280171a09004600580371cf639e40108e77001236cc0018e7300820efc22484850a020f9c3f6881f010639fa005c00b1cea001471380211cee00246d980031cf2004477d8cf9191e00cc06e8014802339e40028e27001606ac73a80211cee000463a85b50026058c0088d7d01ae121c2089566802343e4008849d1291004e73c80211cee39d42598cf9191e001471380211cee00246d9800300660374009806d1ce61d0c40884d7090600c62438bc71af9002e73a80211cee37ac005803d29a1002e0048db300061fe47868a78800b00040028d7d006a39cc00584832051002e0028d7d0062002c02c8bd28017002c73c85bf01c2008473b84b50336022c0018f7d000a35f401a8e7300161614000829f007237ac021804f008a3a0415382ad1cda486c734404f9cf239d420880211cee0f043fb8ae91cf1011626380cd0a3e2a1a021c00b1cf216fc07080211cee202c77e4039801236cc0058e790b7e) (ReplayFast.packedGroup 6 0x22459f800d11f2516c473400d904a1e9c043808b010a02242a986eb04fe2292003c0a902e6001c20486110f4e021404488cf17da2292003c0a903221eec054817702e6046c0068583000e09a468d400d82ee001c134802f001a02ac043808b021603f407d8305002e3eec7cc8f5f00c2381456f8cdd1c26053406d40618d8a194ca21401784d200bc07e89470ca64f4a003c6a5000e027c0308c0101fa005c017409f810e022c0448e110cb603f461c406188ea005c01780fd013e3ecc1a880bd0185001e3528583000e05fc24c801700c105fe04580891c8e0bf46da4007810a02246b982fd000d005e065802700520bc42f88b690c4e088c4688665002d046e06580a910e6212c41287c70f760c04085929f02fe1ac427684b70c4e09a417886650446009c5b488d10d9234a4a63811a82ff02a43dd8301021642420bbc6b505d20c040858bab076e333a0b9c02b015302a446040e58dd6154a054c0a902e62094043808b223622ec463809901c905ce07592cf040a03fc45281558116021c412911b040a1f1c3d38103010a022413c82d111ba238447392e300d603a207fc7a70206021404488f704f20b4447240eb81d61e9c0818085011222945f6920711b903ae41287c70206021c0458089125a249488d893301d601ac49c9165122502a63d380cb0d72021404480ff02aa15dc0548173259e23f4330827d10a60b2436f85f5127105ce3d3820502822292054c4830152035612980ca8153120c0b988250f8e021c044890701aa1b0c2f18215042600dc27b890101520cea0b9c4830f8e4b8c46780371161055624187c70f4e24b49678205028223dc48192e3006e243a0a0c085011255da07fc80501fe2302093c5710aa50476065933303f2248429989308237040c043808b011224e4a23891300d624cc88d93d31259040e08d88b30206032c0438089011e02d4394811c8237040c45980cb016a046c0aa890b16e6049a08dc0cb020602d4013811b116624e45b9814082ab08340b9411b8206032c0b9811b02e6040c065806f046e23440aa89371da6019449041738206032c63180b511d9055605a80ca82831b4436488d0824f4dbc468411d9216448c48a411ba72e08dc4684103916621b404780e481ff022c042865d0929039607288aa81ef241c971891281d323c441287bb0f4e021c04580850112081413f82ff0dd61984353890d0aa6517c23d891081ab021c04580d481cb1f1c9ad4095921a025448740d59206446c48240cb8dae235a061c0cd010e02246008e0f192e0394074830f061a16a205bc1c322d9029e4fd92fb14f5020603e8c63004e36da03ec08100fa1a0413680938be6086203ec081016a21b441f802700fa197c04984e90729024e0408b1b016a21b4013807d0cbe09b490c823c8103020436386df0cbe009c58d80b510f221ac76b89f113f627bc2dc85b724e5020636386df0cbe009c58d80a680fb009c1238c630cbe45a46b1407586ea0dda02ac12713f50136026821c80a73fc414e404d805a17c412f808080970554017404780aa010e069811c805700ac17a82f70096011c021802f079654dc08e404380560bd417b804b008e139c0178043078654d408e404380560bdc359804b09ce1b14021860b0cf9010e029802b0d66011c17a82f7005e505436280cb0652012c17980ff2a5a0f54217927f0caa199402680c504a619cc3188043053a2fac164807f03b62c9c03a405380560bdc02580470239013601782490485011e0258055009a011c2c184a6808f012c02a817f0096014c1298055009a046c5fe804717d60cb40f081811c3e38ac6b88ce30c9638ca025d16b009600ac03e86b309ce0edc773915f08065494688404b80fa012c02b915e8103195c061865a8097139c03e83b70056094c07b915f09ce100c0258a370a4e0c2c347407d80560bd417b80c5016e00bc04983c301ee54dc06a8bab23da094c04081e1146e060403e40f789ce50f4081408180560bd417b80b7005e024c1e195370d66335c32a80d517560c9c040407d836248f46b2807c81035494129808117660b8467689d281ab0fc48af40b780560bd417b809307f20872049c02b05ea299a028c2ff13f900ae049802b242a17bc2f185f1195203148af916b22ae1bc406a814102864cc48a79315005e014414e8ca1047e50247ef80b72905035601584e722be485436280f7007e100c61e4093a42a0b842f185f1018a04f432792aa8057024c90a85f10bde00ac2f18ca9018a139c362867d047e31fc61e8055008e0134a948bfd27ce1cf437886531e6a094c0f0832d030200047158e1f19c638b46b8823909162a9a049c02b242a178c27386c50cfa30f40268bea805748542f185f1195203140a080d30056024c1bc80d48057050490a84e70a4a034ca6e84c50bc632a4362802b0c8e0ae406a82e30b61024e191910d047d00ae0a0802b0052139c0b9803f11aa1d5436b809282e705cc0bb817faa9e43620bbc029005605cc6c182f709ce1b14049832d117a311434841738056007427380d30825029664f8da2807f00fc05280250bf102960b9803f0d8a411c3558141005213cc3aa80d30f3e14940da82f7014a460c32b80ad0e1a555c7db40a58d56089c191403f828213cc069879f0a4a06d401f91ed22d6455c27d8c4b0de21be41c180a50e21)) (q (ReplayFast.packedGroup 6 0x29cc5ad836681f319944a8407f804a1b0c02280130d8a263c29b86c7004e086403a86af19220e6419181431b1a1b0c01285a71512322c36984731565011601286af00ea449c86a82b91eaa0c94abd86c3027e1bd437786c50d5a1a348a2953503024b0c38680231a6a01142e8841708d101d601280f9056e1ab492880ed003e01fc79182e7027e3d6c4c4807481f3473415b80250d861b143568235003e00a4016818506224714292852728ca10d40c381230296565c0098c49186203e460e41878d8a0adc0c291c5062252c20c2c6af0d8a1e2409193e921aa45420c1c6bb0cbe4ef2075c7bb05d24fc205ac6d7030628cc51b86b916fe009c00b886f030a03ac68f818710aa19740c480b5128a27745158a19050a062c9d58d2d112d062e391868d146e005c4358ed70cca2d6400a8585169226cc4d741899466197463189dd146e009c45a89f3146228ac50c8189140e01ac44b94fb26410626363801710d63b5c43687bb004e3efc9398f39002a037c10381d2830f28dc51989f326122712075c0eb0056062451b818318c628cc0c28187004e0b64090823b1ba9062617083251806475c0ea83cd270503ae51b818318c628cc0c2808f002e21b43dd802701d5061e047801710da1eec01380b5128a0c940ec91d701d7082c0754185802e21b40138a330ffa27ca0c1ca37004e060c1368c6300de27cc0c28d1512d106166318a37002e21b43dd89c528b201bc0c2806b140d061651b801710da1eec4e293f10d4e178c51c8a2f0e9e28c20c1c9f313ba28dc00b886d0f76178c361948f0c1a081417f82e912f50606752927b238a355a0bfc35b290505de17c8a8a82e7081408c41659a4a309c8b48bf282ab20e42e2415192aa04620a4d3a902a1041e1af80c5020d04e63658f4504a204e20a0c3551a1a0f1c68281e307020d32093c2e32ad10496013889113f6162458880151615047600b886d0f76280c08dcfbf142d045e39283570d86094c5f586fb093a184208ac5e305f6098484e879522dd02ae10780aa820701ac04f40ff802e21b401386b910a62d2c4d540db842a4b3a032c36b0faa036a00bc065022a4f2c6aa801681bb0bcc1bf8233224d019663e8017804e1b5408a86971f8e1ae463180ff005603740fc92cf040a019429c89fb15f22e8c9e1801700e5019663180dd01fe045436480270daa3f1c0328bcf0a7a040a032c02718c603fc06e92cf040a07e401581150d2e3f1c35c806502ca2de459093d9002e01cc5714103937604dc5c940dd81fe00ac01386d5022a1b247e381030a72045c06e8aff01022f5208bca3301022b8a081cbcd01022be206ec6c5085a037400484e70a3235045da40ff804e1b5408a86c91f8e1b3458f836f135a04fc21680dd26d2232a07ecf0728523cf428a40179e6621bc00b4007800e42d206fc00701bd03ee003888681ef001c44640f3800e3e02074c00720790396003875081b7001c3ab4019800e006205ac9f3016a08344e240b5816a036c0188252816b05142f98c63004e02d45908b1712f22d7458a823b048a2c640c1847b00d62ee434440b5828a009c07280b510da08ec94240e5828a318c5c0899d021e4c9a06dc0db040a1c8c01380e501d215fc362802701ee318c57a80f310d903de0158ac481e71eec7df8a0722622772075cac5165e50fc56940e9a2d2197c58e40e581b6051411d820518c6009c57a886d250a27ca06dc7230be6549c338821901b30a0c349404397fa010a06ac12501022bb2065c9fb212a283a061c3e3041a19740a486a50d4e181499d80f28157197c3fd40a998c62972052c6d714b5027e10c8252812b1b4443687bb1f7e2832045c5e3217e23ac9184089804e327a029c0531131021e1eb80d8810b01bc10c4061865a04840f08181014900362c586671121001e065800710da045436488d1272e018400680cb000e21b408a86c911a21a7401386d5016a04749678927040a05040f7890a80c30034065800710da040c08a8699016a009c0428c6312721524476400d8196001c43681150d92234401386d5016a003447f939311f614bc29e853911ee226c66c88f2801b0034065800710da0454364939711a10036065800710da045436488d1004e1b5405a802b126214bc6aa8936800f05cc3d3800d00c2001c0a080eb01fe05549674061840a4b3c102800d019602340754007800e1eec06588ef002f045c17f400d800e1f1c0658087011209bc4528081119e4b3c1028017022a1a6c34e800d058a0cec4884017800e032c00b88d10d92045200bc26f0196229404088cf2512005c907400791561f1c3d3808501124b8c003806111e22fb407b80e9259d0186030800701521f1c0458205012a080c07b40958152001c030808b0f8e4b8c04f408b89061f1c97180cb09f220943dd883f010e022c18282ff02161a94353869d012a009c07b86031dc20f5c375876b0aa62442030c0070f8e4b8c054890d00c200ac478409f841a237a030c7c70f4e02140448bed0282153c07b4007815220943dd87a7010e022c042808902e6001c030809f040a0c1417f810b0d4e2cfc055814104fe039449140ab810e022c47a812711f1027e00380d480c3001c0b980cb0152094c00bcc1327a5001e0b980a9000e005c2038218802f02a43dd8103000e0814182810b05fe1a9c0b987a7010a) (q (ReplayFast.packedGroup 6 0x37e4a08537141502460648005001641540488049043a41248378bdb03e602f405f894322fe16aa048c0c9000a002c82a8091011e2502048c0910d010326002800b20aa02a400b886d0f763efc10286810eb20424048c5370a7a292c00887271ab23bca005c6cd000a0cb2004c0010d621b8a002c32500ee05bc0b6816701be002c00280090a5101e644b82610162323467b400980021614179801710da209406482472a6a0024687947f115e1384012826901f1001629480df00f201dc2c28005000203241238c63002e21b44128d212a6a00246878b6328fe22bc270802516ae024407cc7910a99002e054816f02da037c03c816700ee117406490bf004e002c10c80f912fe14bc929898e81f339746d78e231cc214042e08a4a80170c94005889708521442005c001217e318c00b886d0f76009c21380f919a2000c0178c3d0fc2146c332800b149604645078bb7002a2662001c00100523a5462580031dfd03e67958001084e10a4062877919a616b42f880cd043a096c5cc40ed818a144433d409198c6005c43b87e310da1b348e8893506b6316c6558281227a19bc3d1825d048e02448e9873081bf457c22e95368153005c436883f015224fc192807702de05b403c8005019227ec29780df04a627ec29781e913ed037e2e18219043a07cc66887e10be234dc32d94c70cca1bfc06f81e908f6049459b40df800208742f882190b86334c02640c9a2b601bc69380110af2013410c40a98d9a051429b853d20aa0cb44fd88c91aaa01bc5428b31166645e4564812d17d502960008bf8814315f4012409596461ff4572409195fa26c455f408994d6447c526408381320282012c025014901fe1f080b4804b00040648095002e21b4041802518c6297436f807f0b6a095c4618a5714922c6c6ca89e3147a16041428add14b2037c506408380fe02a40128c2701122c446318a5d00fe005c07f886b10ee197c32e8ed70fc62b2c59287230b02020c5859463261a49ca012c07f01da005c013886d004a094c102809113022c9432e895e81231eec41f928505fe042c35285a11231009601282490122252a012c00101da009c00b886d01f21ff403f857f0122045c0128add12d9009603f80890049045e08b80ed004e005c43680f90ffa00ac56b411780fe03e400b886d0f76522a07ec8770fc621b43e394631fb61354a2340f980fe0224048893f004a0922025c3550095009600084231a4e26cc0124091812203b6076807e815301bc59c409193f202940138091016a02a47ac825306ba28f2054c001014a02a458d89e300fe16d412b8a49280a2d6c2b58add22b90326037807e81231b5c03f85b513f2296c12b853f1e7e21b440980c9012229248fa86a70a120f84076c06f14ad032603f8145008747b4021927e80ff1b5c03f40958112287a03fc089143e295452d809513f201fc5068c6305e6032412380ed1492278ca02835504c2225c8a7894b26ce08a476a914481db020452b40c994ae020401589e280ff025450685e327a6318c52e86c70dbe178c4fc8247019228f452487a90cc201fc4f140c9949203244f1809787e6025a064c0010bc623ac05a8c6314ba1e7443a883b0a7221dc3f1803d0a0e044408688c310da204c3dd802705e6133c35b84e1139614149f88fdd13620f6417681c106c203ca04ac9f9012a081406440cf8f8621dc00b4095812a03267df87c310ee005c52d4095a59e2332041c0010105022606489f9011e0c9c52d872914ba1b1c0138089012903264fc808f064e296c3948a5d0d8e009c04a8205022e2332056c3f30bc6139c2c18c4d056902460878a488113278c10489ca80ff0d5444b82611b360e049d7407d870202ca02cc00104a600ac27380fc808b17c4014826905f205dc0569360804b17c4014801f0fc2189c1ac401385924b5a000c5f900260094022814300021aac31784311915011601280130d5e011418f403b874e0e7c18e40258446004c1c582c90d8200ec1cc83a7064a0c440128c9918ae30fc0cc805912a624ec09880170ed221cc3c08799038e093202cc6f50dee1bbc0a6814717ea430c15d402580760c440098325074e1b0c360802712a6009410c8569189230c40a6814717c6430c60e403b992a009c01286c30d82086402c401383ba1abc360801305720adca41401380021b0c356802524f63fa410c8f3705ce30ac0678013028a04fcabd8755016a01f45ec8be317c22f745f7803b12aa065c2688745012101f60128f3724f630ac009813f0d5a00043aa80b50d8608644b58c6908ae31aa009c6c304321b04196958f1536313c03e801280eb03bc0f1405b84e602044b7400180b60004076955a80b7000401286f50dee1bbc36086c51d4a050c02d80751f4205740448c9480eb032437b86ad1f920ec202dc02502863a9403a86af008b0e64191400180ea011400086c1004a1b0c10c8a9b2b1e0cb4009805b01de313c03ec1591921016e357919706350006172837b0d820114361802504320b74362800112a615a45f18c5d238a31240a99388800300943618219004e31bc01286c30d8a016c03f800106621eaa000c07f008a009c03a86af17ea03e418d8001073e01f207cc025004e0b7403a91c518f601f601286c3002614dc36385a7071608e407c889116d616140d382af256626bc3c9807d0fa6) (ReplayFast.packedGroup 6 0x16241ad82b3112e017c0038c9b1a91017e1b183651605001e07b800701c23f2c1c98a1c80bb017402f81bd121102064368813016a0e144fb406580b200842c0815102a60ce202dc25f09510166010810f13f60d5c00b886b1dae0b8439282df0f6e009453e89fb0e52005c43688130be62cdc0f2810b05860c940018d6a80870f342ce4031802e21ac76b802714463d4498b86650321008601087290be6010c32f80810b4e00c48a98092808717cc94d89d70042023c00b886d0f763efc4ec403b8ac20092010c03b0b6a020401089d9007616d40408c6313da00ec2da808113ae005c43687bb007616d404082eb1f7e30d407e89da8027004c7ed403b8076010c010835902a1010e00b886d0f7620fc437802704a608141b880430cba180430386a507c60bfc02c8b6d23a62b2202cc65d0d7203b2021c02704a608141b8801710da1eec41f80210be6010c30086a505fe2b1c8e9898113462db2021c65f15aa36fa01dc5f3004202a400b40218be6010c01d808100b2008437580a68043091c2ba856d004a00844ef40598be600ec021808101de02dc02c80250cba005c436802700d6094c06e89a30129016606a801710ee1f8c43a883b0ee2009c1978c6300ca45b402d8539016a3d6402c406595b601944ba40b78086064a032c53d2276489c8ef81c3016e038c152815502b6069c2c3806481df005c43680270d7219dc4298d2f07ae081437080251e56094a021cc630076010c0778027007617cc04981650cbe278449e940513ad00864538f5909d204bc01040ed87ae2b4496c80248127009c0b280fe8077024c129803b01da04ec04089e082770bcc0498253020732a438a40ef8be6040a076c4f90d72009c00b886d01da094c102837101de36fc09acb6d10a503be1298205004e45a449789de81db037401dc5810be600ea06ec0270102064c32089df0a5e005c43b87e310ea20ec4368813004e318c4ed89ed007a01ac01283851e7634643218d4881a319746d0403b8022456a016c70f04a500766318025002e21bc35c8ad101fe284c596856f26122a8a008c003003a17242e5859f03b2075c0e8813f019a00b40088359079a495c28880dd0d2600063588000805b03140a6401d80c6000a008c003043200440a54003805a061c09f8027000600746bf813b078e063c753401d800600b40c38c63027e06fc00e81d5039e00ec076839f072e034418f92c9295e24ac4b987552832161411684c9016a443c65a85e7032903460e7802d030e009c0688231062604fc2cc818f016a10c40af807708c205d41ff815881db04fc0139401293a2d8c75384c5031d00ee1ba8764803b000c016818718c604fc0138d0d2882526c3aa80b50b323a9a001c02d030e318c09f816f02d60c94686803b2882000ca93826b169a050a001c3c71a1a0ce4123801710ea20ec43687bb037e000c3bc8585035e32c464b818f053a17140b9400380061ad438b897280073434a208003003a007c19c8027064603b40f181af0a5210b431480b50b323abc0c5811c81db039c0778a75053a10b40a28057889602d2001c2bd19a2000c1918231005d00ee016818718c606fc01d82f3002e21ac76b886d104a040c0128d210bd202d4064819509c2067c025ca6b073a297a01dc2f3064a00b409f82bd02de061c63180c5028203bc53a842d016a0524225402d833a00ec1e3802d01da039c07787ce805b00b401d8d0d046a318c01d8d0d288200b41e3819d018a061c123801710ea20ec43687bb027e06fc893893505d214942c281af1962325c2d9829d0a8e081410e805702320bfc0cd8be6805b00ec686819d18c6007c014802d05ea04d40fb81f1024a449c0259440826b0bd401d8d0d078e0674062813f029e449c8e8886119422ef429481350fc1053e0d68ca7140900ee0ce813f064a07540d0801f05ea3d5401d91d12086053c4c241a1864a067409f81a105520c940628253013a08fc6bb829c83430c940d082f728d106860e78d7f18c604fc01784f1043a094c23b9418833b318c0ce858525d200940cf8a6b0b12297a0cfc081032616244f6419d830e005c43a883b037e067c040819c833f091c00b88770fc621d441d886d0f76279c52f819b16622aac7ee9459143a023c5aa419d848e27844f2819b8a5e17120cac247004e16640aa8a5f032702044f2418798c604fc015952d09ce06bca0c818713461c5412941918b1a00920c7cc630b3202d43aa842d117d06366ff8e3d1b32532c6ea418b9332280a0c4c0b5141e282ca0f8a108197032c1d689fa830f15ec5cd4185862e00ba0c0c0df043905de0358024821f160408740018002191a0b6c0011111059e000897a82bb00045a2415980022dd20abc001132d054e0008adc82a30004211414d80021bea0a5c0010b25051e000868a81830004060414580022ada0a1c0012a3104c60008e94825b0004a094125800251fa091c0012885045e0008cc6821f000478b41098002472a07cc0010749037e0008f068193000435b40bf9416043c4f740a990da1eec0a840918a223cba002c01710da1eec05480050016024405f8205009240ec7df81570192250429e8a0e819345fc0158fee817f02440058f590d010246005809112c20324002800b0e52012481d904920de02ec05f80df06da45fc92581f30e4e00240c783bd0b65)))) (q (q (ReplayFast.packedGroup 6 0x318c09680c909c2005c4358ed710da20943dd80450006366c5358253073a05ca02ac5e9024a04b406480551b361b9c12991ad2a4a1c8c9b883d080ab17a409280c9008a17a42d395250e4601c41e840498bd21a1c1198632808b17a4944952700f63fbc94495270ce20a0c3484021848e000c6c540138006297a003cc6313aa004c01080450106004c0228021000e00942c485e30aba218c0998665166a14e404580b4808b00840228177008a001c02480550a7202d47ac89c880ab012400385890ada01140098021065e44fc6a4888b166a21b443a84b10566209441d916d01c2066402a846b0a9a1544272817d1f26227c07440559e5a2722024c0070b12004c297911f166a11ac332914c808b001c2da8837137a271c33080271695008600189cf004226fc4e080270daa21b43dd858e8043001c29c853d016a24ec09b80070a5e272200dc585002b1ef40124007800e004e00189ce800f01bc4e64003808a001c009801710da006c10287bb000600545918fbf00422d4200ac02706e2005c43680030d7219744978134800f004c013801710da20fc00d820518c6000c068800700ba2caa003c01710da001c00d8205004e20fc00980d100921c8c001805d004200545834021804217cc1aa82f300a90176013801710da20fc10280d100421eec00185f31f7e0bfc50482e906aa015644b914f02ba01f2024c0031435004e013801710da20fc00d8205000e000c02480d11436000c00d8205004e005c436883f009203446318a470d8e000c00d8205004e005c436883f0092034401088770fc621d441d87bb002627d417f8b3b250a22e451f82ef05da0f941ed8501112e0f3c01e835b14861ccc5118391001a0a9c0e080f2802727d400b886d0f76004a024c027002e21b400d820506e2000c52589591475006e0018252800f000c340872500420d5c00b886d0f76000c2f98205000e006c32e804902ae0072024c01710da1eec1028027000e006c1b889591495006e0018b23011e3efc5a84007840a00840018027002e21b400383e3011e27d400b886d0f76000c009cfbf1411001e41f8b3b0c06181c2ed865d1b222ca2001c5f300264b5401080550036008405c8151004217cc009802500ba0a2c1418797009217cc00380130bea008496a801710da009c1028b3b00aa000c3dd8fbf141e04a42e180b507c22094032945d2a4a00ac23580a680cb000c05a8539004e001c00b886d16760f5c3dd8fbf144a352450b405d800602d401085f3000e004c00b886d004e081459d83d700ba02ec820844a80bb549c2e1841900ba04f414c87e101360f3202ec0b520a6088202ac35505e601ac1309362802700840158012808b00ac01040138026000c010805505c6016402285810e464eac43283cc80b30f3c13080b100f213ac20c84750cea132a022c247000602d42cc8c63000e005c43688130f7600842f980b9004a03fc1c28a4b008a3efc0c4405580424b5c05c8247000602d42cc8c6300260084940801710da204c013802501fe0e145258e65008b005c4368813000602d4012838518c6001c10685fd156a125c0184013a6160082001c007002e21b440987bb1eb20164001810b250a3f0410680451a56004c012808f00aa0794549405b8742026423d805b09ee2e22022c007002e21b4001810b250a083410287bb1f823d6463188770fc6008435c83010d420ba40098c1b10a617f4032805c802702e401040038042000c02c8007002e21b43dd80270be6004c59d83d71e56020402282ff0d4e024c0128c63002e21ac76b886d104a1eec08c811d2a6219941838b0e808b0d5413080450279020604d8293050e054404080b108ea4302040cc63004a005c4358ed710da20943dd8119023a54c417f86650d4e0c1c32c40138042000c7ac8007041a004c14982e102a2091c4e480810129004e02c8013012716048ad89b31581004e01080590006026c0098093012b02e4012401380264aaa049cf59048e024a001c0590042000c17092ab01e2004e60183cc8007004c02c8f5918c6001c00b886d104a1eec0138483004217cc2b585810afa009404a928516760f5c250846b014e140409f80030319029e52582ff0d4e0ba42a9920b02f2453c08d40959eb2024e003820d1392020663186e10d72005c436800710a617f4106886b1dae209401085f300ca138c0c5859b1399004e7ac8c63000e005c43b87e310da009c01085f3094e0f5c1ff83ef020a334459d808106aa272403289c30316270400982468103009c00b886d000e129c1eb8b3b00420ffc1f78cd1020a3d646318151048e2724032c20510ee1f8c43688130f7617cc97689c303160bf407e85d31381017650e85d3152501667ac8c63000e005c4358ed710da1eec010805900ba023c16f82e1255600943328065250a0154106953113a90196631801710d63b5c161953100bd01766318007004201743ba82c300be00c41ad835f112e02fc4a0405fa5fa292a02ec007002e21b401086cd250a081402e826105e611c48a783cf09d60cb404e8355008a02649b28ed502d9017600b886d0f763f0450794bf141501661468020802b005c43b87e31fb63f1400a4007804202e400b8021004a00ac0408d21002e01640328025004200ac040843518c627ec02e8a03002e21dc3f1886b1dae120c36380312a62) (ReplayFast.packedGroup 6 0x101c7954049809a0144035807d009a091c02886eb002201140058f59016a19141068d230ed9010e631800e80673efc00840278cbe00da011c0230066109403e83830106010c031930b04c2549c0398033084a0d5414a82c9260a008c123835b004e01f412380450c72019c00340338706008c1308063022a010c03e80830065010e36f800e806701f4a9380730bb6081412387ad1a11009e7728048804709841aa8023024e0e0402180b08047008c13082f306aa0ff4035936501660d3a011c023012e01f2011c0b500d6009413080632a4e01cc31b85db0046001c01382050c06211440a941f0079009e1aa812700b1008e1f08006802f00cc01380170186008a031d2d700c601d40dd85ce80eb0b8c39180d700c619bc0664063835a0224045930b00ea054c2e48062811702240d6930b1fbe022ca0e8ca081174c2c0d68075011306b498580890d2a1c2c3484089a5ae06b498581e301ce1f3a041c65d00810206037807c8007000c065407d800629a2030c00300c101ee001895280f3000c0b14073800629b2038c0030ad101a6001896680cb000c6a5405f8006314202dc0030fdd015e001870880ab000c15140538006327a028c00327bd013600193c68097000c469404980062d92022c00313a501060018a44807b000c5314037800627aa019c003158500c60018af0805b000c580402780062ea2011c003178100860018ad8802f000c5a340138006289a008c0031429003e0018a70801b000c53f400b80062802004c003155d001e0018a50800b0bcc0644003800e000c0028253006e0014001800b000e094c102801710da1eec7df8c630012285a002c003217e4b3c003948f01b605a2001c0070016000c00b802b10da1eec007800504a600b410292d50b860c14910800d00ee0294277804c800b001c0158003000a488400b886d102600ac062800301720544012827323d62932002c00f002e21b43dd80070056009c09f8011091a004c0068005090610d463180031baa32bc0c68dff1c7a29ac09580f5032e1d9c0108ebd08ba12647628c471d8d00863f486c7000e09b4001804107da140c42888788027001c00580030216016c7e0830105d22164508400f800e00ac00780130046319c210829100ad004e003802b00260084008813f09061b340138003051a2df40b8922d0319008605a80270006048491083b31ba9004e003802b018a094c009922d20a6014a009c40f00ad002e001800b13f9003609f801102e1002e003800b00134b3c85f948f01b6009c1f9802b001205a42d78cf3211a148c1c381fc8017318c50140078006002c4fe92cf0016275c005806f13f6178c007897d18c61b34003800d011e0bcc501817f006100360058c6300de005c4358ed713f6280ca2f847b004a54c433281ec800f001c0058c6300de4f045018d671695001e005800f000e18f44ff400b801e001c001800d002600cc104802110fe002a010c0032442033c182400b800e00cc104800d04320234005801710da1eec182810b002204fc7118de7299635e491681708017001c01982090026318c006821904a600446938021002e21b443987bb0f320c140858d6b027e0c940b880691f32002c13b824e8067003400189e68027003400189e7001a08641298f59002e21b43dd86cd001e18fc0018007041251649f88e5505d2284490c8103065900360098007001a08242f18c6300de00cc00b886d0f760bfc08c86a7137200943a7811a8067094c00980a3000e00342f18017024a03ac4364013800e003410485e3001e1b3435c872f002e0bcc436887710de1eec3f182ff0d421a9c631806f0026094c4be89a5048e01cc0929483004a0d6c4d88a470e9e2d82009c06f18c60034179872f0bc601ac1fe8025016a4f4c2cc8247000e082400b886d0f760bfc17682ef0d3a1a9418288770fc621d441d887310961e644098027001e004c5148a6f11b2294c53282d113623f740888aa5007a092c12782af03820f64079843b29e61872009c0070412005c43687bb05fe1a9c18288770fc621cc3cc80270e9e288402f82d1136204fc438824a801b004c006808f097602b40068729002e01bc2f189ed13ca278401989b9004900360378013004e178c4758c63001a4b3c7ae80ac801b1b34123873713c2003c00b88770fc621d441d8483000627b44f489db114627945a5800d007a00c4428836106c60392009c4c31db1003e022800f013e003c00995270ce21c8c025400f8026003c17a82f3003b0a14a9386710e4651e43494013a72e011400b886d0f76003c17980490ce20a24012805100260bdc17a952508f211ac17486b510d63b5c001801d05c201541808b4316262c342c4927280ab000c08583b701110076024800f05ee0bd4a92847900a2027433882e9002e21b43dd80450d261bcc00e829c80a3003c1798956809703641294049801e0ba400b886d0f760114129801d80060814028400f801e17a409280250192138400b804518c621ac76b886d104a000c025400f803a0a1400e85e9008a049406484e100aa004c02e800f0bd2032405e80c704ca08cc0248721012235d202ec5810ce21c8c34985d701f23cda02ac5e9004a318c00b804500061d3c535401d8bd2049490a80c909c2015402e804518c6009400b85e9003a17fc3a78ba680bb01542f48125004a)) (q (ReplayFast.packedGroup 5 0x544000813100c219fc01783ff1539000635880c502a2348463180612a6a451409f8429001a02741ff84a106d2005c326805f0d2606ec000400d8d6254d421491450be21acc06281511a42318c0c08c39047e00fca4180170376017a003c097000a00340028011008600a4392800507fa002c037806d00e6001c175803d00960114031801500d6328c088810d0032516401b40198b12138c36586e50dd21ee47998ed7109e00e424487030bbe17740bd801901f500a6002800b18c6003c00980370047004414b8044801b178c00640158bc61bac2c484e3228e3d2423583d728be183a006c04f0051002600f8023112d0016047800b002a003400f802b060a1f0440a8007000a18440438074800b002c00a800d0bc6002c889801500560c143dd87dd0f82205400682f30092007c002860b09c20f5c060850b290600240188ebb143900ae005803704120112006c6bf009201f403883050f7e3ccc421800d24ca009e013807c802f028402b849e801b01c418287bf108601f400f80170a62197c2fb800d0482019c6908072802f318c36f86e1002e01a402b9524802b002c024801f006e014c009804518c604fc10482d1001e1b7c00a807d0432058432f80ab04f601cc02c806704a22da4465842d07ae01da00ac00b05e600dc009804518c6003c00a835b2906178c3af8166802b1b7c35f80490c424ef44d881830d3a198404087db00fa010401e8ed707d2005402b85850665007e00f80470056139c6c280df042d007e023804d008e1034015801f10ba457a026c40d0c21011e02386f11e6a011c2c1802b00aa01f40058037041e0144370856b0a62301402c4047a2ae013486c940d008d0136046802b09ce013401b408da2ae139c04690d92a520fc406982b4811b002c01584e7000a17641799157021600dc03e865f23e232a431f404d8092002c631805b009901de03b84648103197c040408b9a060c9c029872703b208ac6818327008a1c9c02981d917d229dc01b80490016010400882091b75022602485310015016635d811e807701f4106800a8053015c0508d0100b200ec014950680eb178c0278004804b028402b802480d7134c05a40678c8a02d2032c5350169018e29680b480bf151c2d940258aca009202cc5670049015e23d802480a315ec012404f89de0092026c84100f90126026804900ae014427391ed0ad617a4091804f0212549a02bc05700a20134024927f09ce2ff48f6806514c243b423f85e90246045c30c4057809a012493f8051080e01943c38ba480a30134024805102020192028c04d1eb235bc024404d80ae01248a9805e80930124028804d048e) (q (ReplayFast.packedGroup 4 0x14123800115c20042006c045000601bc045803b1b4e00d4090400980b61bb43e180328007004c001800b006e318c00780050045001e002805a8007318c004805b001601240008011020e003a000c0030002198401b400180020102001c00900224c2c0098001000e4b3c00140078002318c1028041001e197403e800b0bc602bc7a1813900e5000e041807c8003318c007801700160bac000832f000e01f4375800d002a01cca93952504a211ac02b8003066a16243e587cd1052224c9a9854c801b005c006930b06be004a00ac6cb001600349858001002e0cbc003807d0cbe005400c8f47111e224c3dd87c70fc600cc84b8013071e518c103820d210900660bc8585004a162401e40158d96005c00582eb00020cdc3e68893007a122400d8f468003005c1978c630002001c03e865f051a00c401684bb1336015c00a80651a4e01ec4d993aa802b138c03e807f065e1bac372801900e6176c36580150d79006600e826500b9005e003807d0cbe005c0028020802f0024008401585d6002a000c0012616003600380268003001c03e865f006e001c33f80010262003432d825f030900360628d2100e6318c00687e104be00540f8829b052a126c0a340158fc2199417a800b0012044ca41820506b600cc3dc8ed7236a003a006c007018a) (ReplayFast.packedGroup 2 0xdae007c001800900020c9402940018016318c001930b000e00140068247260a000403c400d8022318c001808b00de4c2c038805b00020222004c00f00160034102930518c60004004801180064c2c002400f801a000c9858085048d0036005804500064c2c0068209006d003600680032616)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32963 : (runProg 6 (evenMask 217) (s32963,get4 s32963 0) p32963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h69 h78 h84 h90 h91 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1752,Z6050,Z1752,Z1752⟩,⟨Z2582,(R Z7289 u108 108),Z2582,Z2582⟩⟩,⟨⟨(R Z191 u84 84),Z3875,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1102 u30 30),(R Z5072 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1919 u69 69),(R Z6478 u108 108),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u120 Z2860 120),(R Z7596 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4259 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5312,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2151,Z6820,Z2151,Z2151⟩,Z3231⟩,⟨⟨Z625,(R Z4792 u90 90),Z625,Z625⟩,⟨(R u91 Z1591 91),Z5671,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u126 Z2388 126),(R Z6978 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3732,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4984 u14 14) u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1789 u43 43),Z6122,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2637,Z7402,Z2637,Z2637⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R (R (R Z4050 u14 14) u78 78) u84 84),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u7 Z1132 7),(R Z5136 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6634 u104 104),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z2944 57),(R (R (R Z7759 u28 28) u104 104) u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4511,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5362 u90 90),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u107 Z2233 107),(R Z6858 u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z720 7),Z4857,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1643,Z5736,Z1643,Z1643⟩,⟨(R u107 Z2433 107),(R Z7064 u108 108),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3778,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z980,(R (R Z5006 u14 14) u78 78),Z980,Z980⟩,⟨Z1825,Z6238,Z1825,Z1825⟩,⟨Z2680,Z7490,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4083 u14 14) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z5185 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),(R Z6738 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7823 u104 104) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R (R Z4737 u14 14) u78 78),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1481,(R Z5406 u90 90),Z1481,Z1481⟩,⟨(R Z2264 u43 43),Z6888,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3357⟩,⟨⟨Z768,(R (R (R Z4907 u14 14) u78 78) u84 84),Z768,Z768⟩,⟨(R u1 Z1672 1),Z5788,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,(R (R Z7133 u28 28) u108 108),Z2472,Z2472⟩,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1058 117),(R (R Z5037 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6367,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u62 Z2792 62),(R (R Z7559 u104 104) u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4147 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 Z1223 120),Z5256,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2083,(R Z6775 u108 108),Z2083,Z2083⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z575,(R Z4761 u84 84),Z575,Z575⟩,⟨Z1562,Z5601,Z1562,Z1562⟩,⟨(R Z2342 u125 125),Z6908,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3417⟩,⟨⟨(R Z807 u78 78),(R (R Z4927 u14 14) u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1726,Z5970,Z1726,Z1726⟩,⟨(R u121 Z2535 121),(R Z7198 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z875,(R (R Z4968 u14 14) u78 78),Z875,Z875⟩,⟨Z1756,Z6070,Z1756,Z1756⟩,⟨Z2596,(R Z7322 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3879,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1107,(R (R Z5082 u84 84) u90 90),Z1107,Z1107⟩,⟨Z1930,(R Z6538 u28 28),Z1930,Z1930⟩,⟨(R u117 Z2865 117),(R (R Z7648 u28 28) u108 108),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z436,(R Z4293 u90 90),Z436,Z436⟩,⟨(R u91 Z1369 91),(R Z5330 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2160,Z6826,Z2160,Z2160⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R Z4798 u90 90),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨Z1603,Z5692,Z1603,Z1603⟩,⟨Z2404,(R Z6987 u104 104),Z2404,Z2404⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R (R Z4990 u14 14) u78 78),Z940,Z940⟩,⟨(R u107 Z1796 107),(R Z6150 u104 104),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2658,(R Z7430 u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4058 u14 14) u78 78) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R Z5150 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,(R (R Z6682 u104 104) u116 116),Z1977,Z1977⟩,⟨(R u57 Z2948 57),(R (R Z7765 u28 28) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z493,Z4562,Z493,Z493⟩,⟨(R u91 Z1430 91),(R Z5368 u90 90),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z6864 u104 104),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3318⟩,⟨⟨(R u71 Z733 71),Z4866,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1650,Z5752,Z1650,Z1650⟩,⟨(R u107 Z2438 107),Z7086,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,(R (R Z5013 u14 14) u78 78),Z989,Z989⟩,⟨Z1829,Z6294,Z1829,Z1829⟩,⟨(R Z2689 u56 56),(R Z7508 u108 108),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4093 u14 14) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R Z5198 u90 90),Z1182,Z1182⟩,⟨(R u71 Z2023 71),(R Z6746 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R (R (R Z7844 u104 104) u108 108) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z548,(R (R Z4741 u14 14) u78 78),Z548,Z548⟩,⟨Z1490,Z5521,Z1490,Z1490⟩,⟨Z2308,Z6892,Z2308,Z2308⟩,Z3375⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4911 u14 14) u78 78) u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1695 65),Z5838,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2484,(R Z7154 u108 108),Z2484,Z2484⟩,Z3593⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨(R u117 Z1067 117),(R (R Z5045 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z6382 u104 104),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2843,(R Z7568 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z363 71),(R Z4161 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,Z5266,Z1235,Z1235⟩,⟨(R u121 Z2115 121),(R Z6789 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 Z3188 62)⟩,⟨⟨Z583,Z4772,Z583,Z583⟩,⟨(R Z1578 u27 27),Z5637,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2347 u125 125),Z6918,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3425⟩,⟨⟨(R u1 Z814 1),(R (R Z4932 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,(R Z5990 u28 28),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7214,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z887,(R (R Z4973 u14 14) u78 78),Z887,Z887⟩,⟨Z1760,(R Z6086 u108 108),Z1760,Z1760⟩,⟨(R (R Z2612 u116 116) u118 118),Z7337,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R Z269 u14 14),Z3883,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1114,(R Z5103 u84 84),Z1114,Z1114⟩,⟨Z1939,(R (R Z6554 u28 28) u108 108),Z1939,Z1939⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R (R Z7695 u28 28) u116 116),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z460,Z4391,Z460,Z460⟩,⟨(R u91 Z1375 91),(R Z5344 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2183 u108 108),(R Z6841 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z651 u69 69),Z4828,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5700,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2423 u43 43),(R (R Z6996 u28 28) u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3755,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z958 91),(R (R Z4995 u14 14) u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u107 Z1808 107),Z6178,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7450 u28 28),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4067 u14 14) u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R Z5156 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),Z6713,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R Z7798 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4587,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1459,(R Z5376 u90 90),Z1459,Z1459⟩,⟨Z2255,(R (R Z6876 u104 104) u116 116),Z2255,Z2255⟩,Z3326⟩,⟨⟨(R u71 Z742 71),Z4887,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1654,Z5769,Z1654,Z1654⟩,⟨(R u107 Z2446 107),Z7094,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R (R Z5019 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1833,Z6318,Z1833,Z1833⟩,⟨(R u117 Z2761 117),(R Z7520 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4103 u14 14) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1193,(R Z5207 u90 90),Z1193,Z1193⟩,⟨Z2041,(R Z6754 u28 28),Z2041,Z2041⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z555,(R (R Z4746 u14 14) u78 78),Z555,Z555⟩,⟨(R Z1499 u125 125),Z5532,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2319,(R Z6896 u104 104),Z2319,Z2319⟩,Z3384⟩,⟨⟨Z791,(R (R (R Z4916 u14 14) u78 78) u84 84),Z791,Z791⟩,⟨(R u65 Z1703 65),Z5852,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2503 u108 108),(R (R Z7163 u104 104) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3609⟩⟩,⟨⟨⟨Z165,Z3861,Z165,Z165⟩,⟨Z1079,(R (R Z5056 u14 14) u78 78),Z1079,Z1079⟩,⟨(R Z1897 u53 53),Z6398,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7588 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R Z386 u104 104),Z4199,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u57 Z1253 57),Z5275,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6796 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z594 u108 108),Z4778,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1582,Z5655,Z1582,Z1582⟩,⟨(R u62 Z2356 62),(R Z6936 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3437⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1740,(R Z6014 u108 108),Z1740,Z1740⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7233 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4979 u14 14) u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1764,Z6106,Z1764,Z1764⟩,⟨Z2623,(R Z7366 u108 108),Z2623,Z2623⟩⟩,⟨⟨Z286,(R Z3979 u84 84),Z286,Z286⟩,⟨(R Z1126 u118 118),(R Z5128 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1957,(R Z6594 u116 116),Z1957,Z1957⟩,⟨(R u57 Z2939 57),(R (R Z7743 u28 28) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z470,Z4422,Z470,Z470⟩,⟨(R u91 Z1384 91),(R Z5355 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2188 u108 108),Z6849,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u7 Z713 7),Z4844,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1637,Z5715,Z1637,Z1637⟩,⟨Z2429,(R (R Z7032 u108 108) u116 116),Z2429,Z2429⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,(R (R Z5001 u14 14) u78 78),Z973,Z973⟩,⟨Z1820,Z6202,Z1820,Z1820⟩,⟨Z2670,(R Z7472 u116 116),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4077 u14 14) u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R Z5176 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),Z6724,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7810 u104 104) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u107 Z523 107),Z4691,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1471 u30 30),(R Z5391 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2259,Z6884,Z2259,Z2259⟩,Z3351⟩,⟨⟨(R u71 Z749 71),Z4896,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1658,Z5777,Z1658,Z1658⟩,⟨Z2458,(R Z7118 u28 28),Z2458,Z2458⟩,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3822,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1051,(R (R Z5031 u14 14) u78 78),Z1051,Z1051⟩,⟨Z1837,Z6350,Z1837,Z1837⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7535 u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4117 u14 14) u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1210,Z5233,Z1210,Z1210⟩,⟨(R Z2053 u56 56),Z6767,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R Z3120 u108 108) u123 123)⟩,⟨⟨Z564,(R (R Z4752 u84 84) u90 90),Z564,Z564⟩,⟨(R (R Z1547 u78 78) u90 90),Z5579,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2330,Z6900,Z2330,Z2330⟩,Z3390⟩,⟨⟨Z803,(R (R Z4923 u14 14) u78 78),Z803,Z803⟩,⟨Z1714,Z5954,Z1714,Z1714⟩,⟨Z2507,Z7176,Z2507,Z2507⟩,Z3613⟩⟩,⟨⟨⟨Z185,Z3866,Z185,Z185⟩,⟨(R Z1097 u30 30),(R Z5063 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u117 Z1903 117),(R Z6434 u108 108),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2856 120),(R (R Z7592 u28 28) u104 104),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4223,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5297,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,(R Z6808 u28 28),Z2136,Z2136⟩,(R u126 Z3209 126)⟩,⟨⟨Z599,(R Z4787 u90 90),Z599,Z599⟩,⟨(R u91 Z1586 91),Z5662,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u126 Z2377 126),(R Z6957 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3446⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,Z6034,Z1746,Z1746⟩,⟨Z2573,(R (R Z7253 u28 28) u108 108),Z2573,Z2573⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R (R (R Z4951 u14 14) u78 78) u90 90),Z859,Z859⟩,⟨Z1753,Z6054,Z1753,Z1753⟩,⟨Z2584,Z7295,Z2584,Z2584⟩⟩,⟨⟨(R Z192 u84 84),Z3876,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1103,(R (R Z5076 u84 84) u90 90),Z1103,Z1103⟩,⟨Z1924,(R Z6518 u108 108),Z1924,Z1924⟩,⟨(R u117 Z2862 117),(R Z7601 u108 108),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4275 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1312 u28 28),(R Z5327 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2154,Z6822,Z2154,Z2154⟩,(R Z3232 u64 64)⟩,⟨⟨Z638,(R Z4793 u90 90),Z638,Z638⟩,⟨(R u91 Z1592 91),Z5685,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u126 Z2391 126),Z6979,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R (R Z4985 u14 14) u78 78),Z917,Z917⟩,⟨(R Z1790 u43 43),(R Z6130 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2651,(R Z7409 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R (R Z4053 u14 14) u78 78),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R u7 Z1135 7),(R Z5138 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6638 u108 108),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z2945 57),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z490 u90 90),Z4523,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5363 u90 90),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z6859 u108 108),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u7 Z722 7),Z4861,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1644,Z5737,Z1644,Z1644⟩,⟨(R u107 Z2434 107),(R Z7072 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z982,(R (R Z5007 u14 14) u78 78),Z982,Z982⟩,⟨Z1826,(R Z6254 u28 28),Z1826,Z1826⟩,⟨Z2681,(R Z7491 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4089 u14 14) u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z5192 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),Z6741,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7825 u104 104) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R (R Z4738 u14 14) u78 78),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1484,(R Z5407 u90 90),Z1484,Z1484⟩,⟨(R Z2266 u43 43),Z6889,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3359⟩,⟨⟨Z777,(R (R (R Z4908 u14 14) u78 78) u84 84),Z777,Z777⟩,⟨(R u65 Z1689 65),Z5818,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2475 u64 64),(R Z7134 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1060,(R (R Z5040 u14 14) u78 78),Z1060,Z1060⟩,⟨(R (R Z1867 u104 104) u116 116),Z6370,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z2795 u53 53) u56 56),(R Z7561 u108 108),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4150 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1224 120),Z5257,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2089 57),(R Z6783 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z577,(R Z4762 u84 84),Z577,Z577⟩,⟨Z1563,Z5603,Z1563,Z1563⟩,⟨(R Z2344 u125 125),(R Z6912 u104 104),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3420⟩,⟨⟨(R Z808 u78 78),(R (R Z4929 u14 14) u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1729,Z5974,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7204,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3691,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z877,(R (R Z4969 u14 14) u78 78),Z877,Z877⟩,⟨Z1757,Z6074,Z1757,Z1757⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7328 u108 108),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R Z5083 u84 84) u90 90),Z1108,Z1108⟩,⟨Z1931,(R Z6542 u28 28),Z1931,Z1931⟩,⟨(R u120 Z2913 120),(R (R Z7678 u104 104) u108 108),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z440,(R Z4311 u90 90),Z440,Z440⟩,⟨(R u91 Z1370 91),(R Z5332 u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2161,(R Z6829 u28 28),Z2161,Z2161⟩,Z3246⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4814,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1606,Z5693,Z1606,Z1606⟩,⟨Z2409,(R Z6988 u108 108),Z2409,Z2409⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3750,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z941 u27 27),(R (R Z4991 u14 14) u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1797,(R Z6154 u108 108),Z1797,Z1797⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7445 u28 28),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4059 u14 14) u78 78) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),(R Z5151 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),(R Z6690 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),(R Z7772 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z514 u27 27),Z4566,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1439,(R Z5372 u90 90),Z1439,Z1439⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6865 u108 108),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3319⟩,⟨⟨(R u71 Z736 71),Z4867,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1651,Z5762,Z1651,Z1651⟩,⟨(R u107 Z2439 107),(R Z7091 u108 108),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z992 u28 28),(R (R Z5014 u14 14) u78 78),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1830,Z6298,Z1830,Z1830⟩,⟨(R Z2692 u56 56),(R Z7512 u28 28),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4094 u14 14) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1183,(R Z5200 u90 90),Z1183,Z1183⟩,⟨(R Z2024 u104 104),Z6748,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3029 57),(R (R Z7846 u104 104) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z550,(R (R Z4743 u14 14) u78 78),Z550,Z550⟩,⟨(R Z1495 u125 125),Z5526,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2310,Z6893,Z2310,Z2310⟩,Z3376⟩,⟨⟨(R Z782 u14 14),(R (R (R Z4913 u14 14) u78 78) u84 84),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1698 65),Z5841,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2490,(R Z7156 u116 116),Z2490,Z2490⟩,Z3595⟩⟩,⟨⟨⟨Z162,Z3858,Z162,Z162⟩,⟨(R Z1070 u69 69),(R (R Z5046 u14 14) u78 78),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1871,(R Z6386 u108 108),Z1871,Z1871⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7574 u108 108),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4170 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),Z5267,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),(R Z6791 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 Z3191 62)⟩,⟨⟨Z584,Z4774,Z584,Z584⟩,⟨(R Z1579 u27 27),Z5645,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2348,Z6920,Z2348,Z2348⟩,Z3427⟩,⟨⟨(R u1 Z817 1),(R (R Z4935 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1736,Z5998,Z1736,Z1736⟩,⟨(R u121 Z2547 121),(R Z7217 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R (R Z4974 u14 14) u78 78),Z897,Z897⟩,⟨Z1761,Z6090,Z1761,Z1761⟩,⟨Z2613,Z7347,Z2613,Z2613⟩⟩,⟨⟨Z270,Z3886,Z270,Z270⟩,⟨Z1116,(R Z5105 u84 84),Z1116,Z1116⟩,⟨Z1940,(R (R Z6555 u28 28) u108 108),Z1940,Z1940⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z7701 u108 108),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R Z461 u14 14),Z4399,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1378 91),(R Z5346 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2185 u108 108),(R (R Z6843 u28 28) u104 104),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z705,Z4839,Z705,Z705⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5701,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2426 u43 43),(R Z7005 u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z961 91),(R (R Z4996 u14 14) u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1814,Z6182,Z1814,Z1814⟩,⟨(R Z2665 u123 123),(R (R Z7451 u28 28) u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4071 u14 14) u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R Z5166 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z6717,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R Z7799 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4627,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1461,(R Z5377 u90 90),Z1461,Z1461⟩,⟨Z2256,(R Z6878 u108 108),Z2256,Z2256⟩,Z3333⟩,⟨⟨(R u71 Z745 71),Z4888,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1655,Z5772,Z1655,Z1655⟩,⟨Z2451,(R Z7097 u28 28),Z2451,Z2451⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R (R Z5020 u14 14) u78 78),Z1044,Z1044⟩,⟨Z1834,(R Z6330 u104 104),Z1834,Z1834⟩,⟨(R u117 Z2764 117),(R Z7522 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4113 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1199,Z5223,Z1199,Z1199⟩,⟨Z2048,Z6755,Z2048,Z2048⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z557,(R (R Z4749 u14 14) u78 78),Z557,Z557⟩,⟨(R u126 Z1530 126),Z5544,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2320,(R Z6897 u108 108),Z2320,Z2320⟩,Z3385⟩,⟨⟨Z794,(R (R (R Z4919 u14 14) u78 78) u84 84),Z794,Z794⟩,⟨(R u65 Z1704 65),Z5855,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2504 u104 104),(R (R Z7165 u104 104) u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3610⟩⟩,⟨⟨⟨Z166,Z3862,Z166,Z166⟩,⟨Z1082,(R (R Z5057 u84 84) u90 90),Z1082,Z1082⟩,⟨Z1899,(R Z6409 u28 28),Z1899,Z1899⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7589 u28 28),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨Z387,Z4207,Z387,Z387⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5276,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6802 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z595 u108 108),Z4782,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1583,Z5656,Z1583,Z1583⟩,⟨(R u62 Z2360 62),Z6947,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3441⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1741,Z6018,Z1741,Z1741⟩,⟨Z2560,(R Z7234 u108 108),Z2560,Z2560⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3726,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R (R Z4980 u14 14) u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1765,Z6110,Z1765,Z1765⟩,⟨Z2632,(R (R Z7388 u104 104) u108 108),Z2632,Z2632⟩⟩,⟨⟨Z289,Z3983,Z289,Z289⟩,⟨(R Z1127 u118 118),(R Z5131 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1959,(R Z6610 u104 104),Z1959,Z1959⟩,⟨(R u57 Z2940 57),(R (R Z7749 u28 28) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z481,Z4441,Z481,Z481⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5356 u90 90),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u107 Z2226 107),(R Z6851 u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u7 Z714 7),Z4847,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1638,Z5726,Z1638,Z1638⟩,⟨Z2430,Z7038,Z2430,Z2430⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,(R (R Z5002 u14 14) u78 78),Z974,Z974⟩,⟨Z1822,(R Z6214 u104 104),Z1822,Z1822⟩,⟨Z2674,(R (R Z7481 u104 104) u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4079 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R Z5178 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),(R Z6727 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7812 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u91 Z525 91),(R (R (R Z4733 u14 14) u78 78) u84 84),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R Z1472 u30 30),(R Z5397 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2260,Z6885,Z2260,Z2260⟩,Z3352⟩,⟨⟨(R u71 Z751 71),Z4897,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,Z5778,Z1659,Z1659⟩,⟨Z2459,(R Z7124 u108 108),Z2459,Z2459⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z5034 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1838,Z6354,Z1838,Z1838⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7536,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4118 u14 14) u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1212 120),Z5246,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2054 u56 56),Z6772,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R (R (R Z3121 u108 108) u116 116) u123 123)⟩,⟨⟨(R Z571 u28 28),(R Z4754 u84 84),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1553,Z5586,Z1553,Z1553⟩,⟨Z2332,Z6901,Z2332,Z2332⟩,Z3412⟩,⟨⟨Z804,(R (R Z4924 u14 14) u78 78),Z804,Z804⟩,⟨Z1720,Z5958,Z1720,Z1720⟩,⟨(R u57 Z2509 57),Z7182,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3614⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3868,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1098 u30 30),(R Z5066 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 Z1905 117),(R Z6442 u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2857 120),(R (R Z7593 u28 28) u108 108),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4227,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z5301,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2140,Z6811,Z2140,Z2140⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨Z615,(R Z4788 u90 90),Z615,Z615⟩,⟨Z1588,Z5665,Z1588,Z1588⟩,⟨(R u126 Z2380 126),Z6958,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3449⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1749,Z6038,Z1749,Z1749⟩,⟨Z2576,(R Z7261 u108 108),Z2576,Z2576⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R (R Z4966 u14 14) u78 78),Z864,Z864⟩,⟨Z1754,(R Z6062 u28 28),Z1754,Z1754⟩,⟨Z2585,Z7301,Z2585,Z2585⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3877,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1104,(R (R Z5078 u84 84) u90 90),Z1104,Z1104⟩,⟨Z1925,(R Z6526 u116 116),Z1925,Z1925⟩,⟨(R u117 Z2863 117),(R (R Z7623 u104 104) u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4283 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5328 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2157,(R Z6824 u104 104),Z2157,Z2157⟩,(R Z3233 u64 64)⟩,⟨⟨Z641,(R Z4794 u90 90),Z641,Z641⟩,⟨(R u91 Z1597 91),Z5687,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2401,(R Z6982 u28 28),Z2401,Z2401⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,(R (R Z4986 u14 14) u78 78),Z924,Z924⟩,⟨(R Z1791 u43 43),Z6134,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2652,Z7410,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4055 u14 14) u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),(R Z5142 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1975 u118 118),(R Z6646 u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2946 57),(R (R Z7763 u28 28) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4531,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u91 Z1426 91),(R Z5365 u90 90),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6861 u116 116),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u7 Z723 7),Z4862,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1646,Z5741,Z1646,Z1646⟩,⟨Z2435,(R Z7078 u108 108),Z2435,Z2435⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3782,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z983,(R (R Z5010 u14 14) u78 78),Z983,Z983⟩,⟨Z1827,Z6262,Z1827,Z1827⟩,⟨Z2682,(R Z7499 u116 116),Z2682,Z2682⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4090 u14 14) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z5196 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),(R Z6743 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7828 u108 108) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z546,(R (R Z4739 u14 14) u78 78),Z546,Z546⟩,⟨Z1485,(R Z5410 u90 90),Z1485,Z1485⟩,⟨(R Z2267 u43 43),Z6890,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3372⟩,⟨⟨Z778,(R (R (R Z4909 u14 14) u78 78) u84 84),Z778,Z778⟩,⟨(R u65 Z1692 65),Z5822,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2477 u64 64),(R (R Z7135 u28 28) u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1062 117),(R (R Z5041 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6374,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2825,(R (R Z7562 u108 108) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),(R Z4151 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1228 120),Z5258,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2102 57),Z6786,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u62 Z3181 62)⟩,⟨⟨Z578,(R Z4766 u84 84),Z578,Z578⟩,⟨Z1569,Z5606,Z1569,Z1569⟩,⟨(R Z2345 u125 125),(R Z6913 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3422⟩,⟨⟨(R Z810 u78 78),(R (R Z4930 u14 14) u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1732,Z5978,Z1732,Z1732⟩,⟨(R u121 Z2541 121),Z7212,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3692,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z879,(R (R Z4971 u14 14) u78 78),Z879,Z879⟩,⟨Z1758,Z6078,Z1758,Z1758⟩,⟨(R (R Z2608 u116 116) u118 118),Z7332,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨Z1110,(R (R Z5086 u84 84) u90 90),Z1110,Z1110⟩,⟨Z1936,(R Z6546 u28 28),Z1936,Z1936⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R (R Z7692 u28 28) u104 104),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z450,Z4379,Z450,Z450⟩,⟨(R u91 Z1372 91),(R Z5334 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2171,Z6832,Z2171,Z2171⟩,Z3257⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z4816,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨Z1614,Z5696,Z1614,Z1614⟩,⟨Z2411,(R Z6993 u28 28),Z2411,Z2411⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3753,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z942 u27 27),(R (R Z4992 u14 14) u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u107 Z1799 107),(R Z6162 u116 116),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7447 u28 28),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4065 u14 14) u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R Z5152 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),(R (R Z6694 u108 108) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),(R (R Z7787 u104 104) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4567,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5374 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2253,(R Z6867 u116 116),Z2253,Z2253⟩,Z3321⟩,⟨⟨(R u71 Z739 71),Z4883,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1652,Z5766,Z1652,Z1652⟩,⟨(R u107 Z2440 107),Z7092,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z995 u28 28),(R (R Z5015 u14 14) u78 78),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1831,Z6302,Z1831,Z1831⟩,⟨(R u117 Z2757 117),Z7513,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4097 u14 14) u78 78),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1184,(R Z5201 u90 90),Z1184,Z1184⟩,⟨Z2032,Z6749,Z2032,Z2032⟩,⟨Z3071,(R (R Z7849 u108 108) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z551,(R (R Z4744 u14 14) u78 78),Z551,Z551⟩,⟨(R Z1496 u125 125),Z5530,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2316,Z6894,Z2316,Z2316⟩,Z3380⟩,⟨⟨Z783,(R (R (R Z4914 u14 14) u78 78) u84 84),Z783,Z783⟩,⟨(R u65 Z1700 65),Z5842,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z7158 u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3596⟩⟩,⟨⟨⟨Z163,Z3859,Z163,Z163⟩,⟨Z1076,(R (R Z5049 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1893,Z6390,Z1893,Z1893⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7578 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4187 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1244 57),Z5270,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2119 121),Z6793,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨Z586,Z4776,Z586,Z586⟩,⟨(R u91 Z1580 91),Z5652,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u62 Z2351 62),Z6926,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3428⟩,⟨⟨(R u1 Z821 1),(R (R Z4936 u14 14) u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1738,Z6002,Z1738,Z1738⟩,⟨(R u121 Z2548 121),Z7227,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R (R Z4977 u14 14) u78 78),Z909,Z909⟩,⟨Z1762,(R Z6094 u116 116),Z1762,Z1762⟩,⟨Z2619,(R Z7349 u108 108),Z2619,Z2619⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z3974 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1124 u118 118),(R Z5113 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1949,(R (R Z6562 u28 28) u116 116),Z1949,Z1949⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R (R Z7737 u28 28) u108 108),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z462 u14 14),Z4419,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u91 Z1379 91),(R Z5352 u90 90),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2186 u108 108),(R (R Z6844 u28 28) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z707 7),Z4842,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1633,Z5707,Z1633,Z1633⟩,⟨(R Z2427 u43 43),(R (R Z7027 u104 104) u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3757,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),(R (R Z4997 u14 14) u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1818,Z6186,Z1818,Z1818⟩,⟨Z2668,(R Z7452 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4073 u14 14) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R Z5171 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),Z6719,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z7801 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z520,Z4666,Z520,Z520⟩,⟨(R Z1469 u30 30),(R Z5380 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2257,(R (R Z6879 u108 108) u116 116),Z2257,Z2257⟩,Z3337⟩,⟨⟨(R u71 Z746 71),Z4889,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1656,Z5773,Z1656,Z1656⟩,⟨Z2454,Z7112,Z2454,Z2454⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1046 u53 53),(R (R Z5029 u14 14) u78 78),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1835,(R Z6334 u108 108),Z1835,Z1835⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z7529 u28 28) u116 116),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4114 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u56 56),Z5224,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2051 u56 56),Z6757,(R Z2051 u56 56),(R Z2051 u56 56)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z559,(R (R Z4750 u14 14) u78 78),Z559,Z559⟩,⟨(R u126 Z1535 126),Z5545,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2323,Z6898,Z2323,Z2323⟩,Z3386⟩,⟨⟨Z801,(R (R (R Z4920 u14 14) u78 78) u84 84),Z801,Z801⟩,⟨Z1706,Z5856,Z1706,Z1706⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z7168 u108 108) u116 116),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3611⟩⟩,⟨⟨⟨Z180,Z3863,Z180,Z180⟩,⟨Z1088,(R Z5061 u84 84),Z1088,Z1088⟩,⟨(R u117 Z1900 117),(R Z6410 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7590 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4211,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5292,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2126 121),(R Z6804 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z596 u108 108),Z4783,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u91 Z1584 91),Z5657,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u62 Z2362 62),Z6950,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3443⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,(R Z6022 u116 116),Z1743,Z1743⟩,⟨Z2567,Z7235,Z2567,Z2567⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3727,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4981 u14 14) u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1787 u43 43),Z6114,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2634,(R Z7394 u108 108),Z2634,Z2634⟩⟩,⟨⟨Z292,Z3997,Z292,Z292⟩,⟨(R Z1128 u118 118),(R Z5132 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1968,(R Z6614 u108 108),Z1968,Z1968⟩,⟨(R u57 Z2941 57),(R (R Z7752 u28 28) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4474,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5358 u90 90),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u107 Z2228 107),(R Z6852 u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u7 Z716 7),Z4848,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1639,Z5730,Z1639,Z1639⟩,⟨Z2431,(R Z7043 u28 28),Z2431,Z2431⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z976,(R (R Z5004 u14 14) u78 78),Z976,Z976⟩,⟨Z1823,(R Z6218 u108 108),Z1823,Z1823⟩,⟨Z2675,(R (R Z7484 u108 108) u116 116),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4081 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R Z5181 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),Z6731,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7813 u108 108) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4734 u14 14) u78 78),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1476,(R Z5401 u90 90),Z1476,Z1476⟩,⟨Z2261,Z6886,Z2261,Z2261⟩,Z3353⟩,⟨⟨Z754,(R (R (R Z4904 u14 14) u78 78) u84 84),Z754,Z754⟩,⟨(R u1 Z1663 1),Z5781,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,(R Z7129 u28 28),Z2461,Z2461⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,(R (R Z5035 u14 14) u78 78),Z1054,Z1054⟩,⟨Z1848,(R Z6362 u28 28),Z1848,Z1848⟩,⟨(R u62 Z2789 62),(R Z7544 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4127 u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1217 120),Z5248,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2055 u56 56),Z6773,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨Z573,(R Z4756 u84 84),Z573,Z573⟩,⟨Z1556,Z5592,Z1556,Z1556⟩,⟨Z2334,Z6903,Z2334,Z2334⟩,Z3413⟩,⟨⟨(R Z805 u78 78),(R (R Z4925 u14 14) u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1723,Z5962,Z1723,Z1723⟩,⟨(R u57 Z2521 57),(R Z7184 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3615⟩⟩,⟨⟨⟨Z189,Z3873,Z189,Z189⟩,⟨(R Z1100 u30 30),(R Z5067 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u117 Z1911 117),(R Z6454 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2858 120),(R Z7594 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4231,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1296,Z5302,Z1296,Z1296⟩,⟨Z2143,(R Z6816 u116 116),Z2143,Z2143⟩,Z3211⟩,⟨⟨(R Z620 u14 14),(R Z4789 u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1589,Z5666,Z1589,Z1589⟩,⟨(R u126 Z2382 126),(R Z6961 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3469⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1750,Z6042,Z1750,Z1750⟩,⟨Z2579,(R (R Z7283 u104 104) u108 108),Z2579,Z2579⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z873,(R (R Z4967 u14 14) u78 78),Z873,Z873⟩,⟨Z1755,Z6066,Z1755,Z1755⟩,⟨Z2586,Z7320,Z2586,Z2586⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3878,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R (R Z5081 u84 84) u90 90),Z1105,Z1105⟩,⟨Z1928,(R Z6534 u28 28),Z1928,Z1928⟩,⟨(R u117 Z2864 117),(R Z7639 u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4291 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1368 91),(R Z5329 u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2159,(R Z6825 u108 108),Z2159,Z2159⟩,(R Z3234 u64 64)⟩,⟨⟨Z644,(R Z4797 u90 90),Z644,Z644⟩,⟨(R u91 Z1598 91),Z5691,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2403,Z6983,Z2403,Z2403⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u27 27),(R (R Z4989 u14 14) u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u107 Z1793 107),Z6142,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2655,(R Z7413 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4057 u14 14) u78 78) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),(R Z5146 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z6674 u104 104) u108 108),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z2947 57),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4551,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u91 Z1427 91),(R Z5366 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6863,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z725 7),Z4863,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1649,Z5742,Z1649,Z1649⟩,⟨Z2437,(R Z7085 u28 28),Z2437,Z2437⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3783,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z986,(R (R Z5011 u14 14) u78 78),Z986,Z986⟩,⟨Z1828,(R Z6278 u108 108),Z1828,Z1828⟩,⟨Z2686,Z7506,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4091 u14 14) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R Z5197 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2022 71),(R Z6744 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3019 57),(R (R Z7838 u108 108) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z547,(R (R Z4740 u14 14) u78 78),Z547,Z547⟩,⟨Z1487,(R Z5417 u90 90),Z1487,Z1487⟩,⟨Z2295,(R Z6891 u28 28),Z2295,Z2295⟩,Z3373⟩,⟨⟨(R Z779 u14 14),(R (R (R Z4910 u14 14) u78 78) u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1694 65),Z5831,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2480 u64 64),(R Z7141 u108 108),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3840,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1064 117),(R (R Z5042 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z6378,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2842,(R Z7563 u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z362 71),(R Z4159 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1229 u84 84),Z5261,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6788 u104 104),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u62 Z3182 62)⟩,⟨⟨Z580,(R Z4768 u90 90),Z580,Z580⟩,⟨(R Z1574 u27 27),Z5616,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2346 u125 125),Z6914,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3424⟩,⟨⟨Z811,(R (R Z4931 u14 14) u78 78),Z811,Z811⟩,⟨Z1734,Z5982,Z1734,Z1734⟩,⟨(R u121 Z2542 121),(R Z7213 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3694,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,(R (R Z4972 u14 14) u78 78),Z882,Z882⟩,⟨Z1759,(R Z6082 u104 104),Z1759,Z1759⟩,⟨(R Z2611 u118 118),(R Z7333 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R Z268 u14 14),Z3882,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1113,(R (R Z5087 u84 84) u90 90),Z1113,Z1113⟩,⟨Z1937,(R (R Z6550 u28 28) u104 104),Z1937,Z1937⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z7693 u28 28) u108 108),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z456,Z4383,Z456,Z456⟩,⟨(R u91 Z1373 91),(R Z5342 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2180,(R Z6837 u116 116),Z2180,Z2180⟩,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z4819,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5697,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2415,(R Z6995 u28 28),Z2415,Z2415⟩,Z3500⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3754,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z943 u27 27),(R (R Z4994 u14 14) u78 78),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u107 Z1805 107),Z6174,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2663 u116 116) u123 123),(R (R Z7449 u28 28) u108 108),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4066 u14 14) u78 78),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1146 7),(R Z5155 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),(R (R Z6695 u108 108) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),(R (R Z7792 u108 108) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4582,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1447,(R Z5375 u90 90),Z1447,Z1447⟩,⟨Z2254,(R (R Z6874 u104 104) u108 108),Z2254,Z2254⟩,Z3322⟩,⟨⟨(R u71 Z740 71),Z4884,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1653,Z5768,Z1653,Z1653⟩,⟨(R u107 Z2444 107),(R Z7093 u116 116),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z996 u28 28),(R (R Z5016 u14 14) u78 78),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1832,(R Z6310 u28 28),Z1832,Z1832⟩,⟨(R u117 Z2758 117),(R Z7518 u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z334,(R (R Z4099 u14 14) u78 78),Z334,Z334⟩,⟨Z1187,(R Z5206 u90 90),Z1187,Z1187⟩,⟨Z2035,Z6752,Z2035,Z2035⟩,⟨(R Z3092 u64 64),(R (R Z7851 u108 108) u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z553,(R (R Z4745 u14 14) u78 78),Z553,Z553⟩,⟨(R Z1498 u125 125),Z5531,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2318,Z6895,Z2318,Z2318⟩,Z3382⟩,⟨⟨Z790,(R (R (R Z4915 u14 14) u78 78) u84 84),Z790,Z790⟩,⟨(R u65 Z1701 65),Z5846,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z7161 u116 116),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3606⟩⟩,⟨⟨⟨Z164,Z3860,Z164,Z164⟩,⟨Z1077,(R (R Z5050 u14 14) u78 78),Z1077,Z1077⟩,⟨(R Z1894 u53 53),(R Z6394 u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2850 u56 56),(R Z7586 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4191 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1245 57),Z5271,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6795,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3200 126)⟩,⟨⟨Z589,Z4777,Z589,Z589⟩,⟨Z1581,Z5653,Z1581,Z1581⟩,⟨(R u62 Z2354 62),(R Z6928 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3430⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4938 u14 14) u78 78) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1739,(R Z6010 u104 104),Z1739,Z1739⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7229,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3715,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4978 u14 14) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1763,Z6102,Z1763,Z1763⟩,⟨Z2620,(R (R Z7358 u28 28) u108 108),Z2620,Z2620⟩⟩,⟨⟨(R Z272 u14 14),(R Z3978 u84 84),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1125 u118 118),(R Z5117 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1955,(R Z6586 u108 108),Z1955,Z1955⟩,⟨(R u57 Z2938 57),(R Z7742 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z464,Z4421,Z464,Z464⟩,⟨(R u91 Z1381 91),(R Z5353 u90 90),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2187,(R (R Z6846 u28 28) u116 116),Z2187,Z2187⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u7 Z710 7),Z4843,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1635,Z5711,Z1635,Z1635⟩,⟨(R u107 Z2428 107),(R Z7031 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,(R (R Z5000 u14 14) u78 78),Z971,Z971⟩,⟨Z1819,(R Z6194 u28 28),Z1819,Z1819⟩,⟨Z2669,(R Z7469 u104 104),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4074 u14 14) u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R Z5172 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),Z6720,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z7808 u104 104) u108 108),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u91 Z522 91),Z4671,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1470 u30 30),(R Z5381 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2258,(R Z6880 u108 108),Z2258,Z2258⟩,Z3341⟩,⟨⟨(R u71 Z748 71),Z4893,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1657,Z5774,Z1657,Z1657⟩,⟨Z2455,(R Z7114 u108 108),Z2455,Z2455⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1049 u53 53),(R (R Z5030 u14 14) u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1836,(R Z6342 u116 116),Z1836,Z1836⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7534 u104 104),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4115 u14 14) u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1207 u56 56),Z5227,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2052,(R Z6760 u108 108),Z2052,Z2052⟩,(R (R (R Z3118 u108 108) u116 116) u123 123)⟩,⟨⟨Z561,(R Z4751 u84 84),Z561,Z561⟩,⟨(R u126 Z1541 126),Z5565,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2325,(R Z6899 u116 116),Z2325,Z2325⟩,Z3388⟩,⟨⟨Z802,(R (R (R Z4921 u14 14) u78 78) u90 90),Z802,Z802⟩,⟨Z1712,Z5868,Z1712,Z1712⟩,⟨(R (R Z2506 u104 104) u108 108),(R Z7169 u108 108),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,Z3612⟩⟩,⟨⟨⟨Z182,Z3864,Z182,Z182⟩,⟨Z1092,(R Z5062 u84 84),Z1092,Z1092⟩,⟨Z1902,(R Z6430 u104 104),Z1902,Z1902⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7591 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4215,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5296,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2128 121),Z6807,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3206 126)⟩,⟨⟨(R Z597 u108 108),(R Z4785 u90 90),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u91 Z1585 91),Z5661,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u62 Z2365 62),(R Z6955 u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3445⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1744,Z6030,Z1744,Z1744⟩,⟨Z2572,(R Z7243 u104 104),Z2572,Z2572⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z915 u90 90),(R (R Z4983 u14 14) u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1788,Z6118,Z1788,Z1788⟩,⟨Z2635,(R Z7401 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R (R (R Z4049 u14 14) u78 78) u84 84),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨Z1129,(R Z5133 u84 84),Z1129,Z1129⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6622 u116 116),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z2942 57),(R (R Z7754 u28 28) u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4485,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5361 u90 90),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u107 Z2230 107),Z6856,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z719 7),Z4852,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1640,Z5732,Z1640,Z1640⟩,⟨(R u107 Z2432 107),(R Z7049 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z977,(R (R Z5005 u14 14) u78 78),Z977,Z977⟩,⟨Z1824,(R Z6226 u116 116),Z1824,Z1824⟩,⟨Z2676,(R Z7486 u116 116),Z2676,Z2676⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4082 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R Z5182 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),Z6733,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7814 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1478,(R Z5403 u90 90),Z1478,Z1478⟩,⟨Z2262,Z6887,Z2262,Z2262⟩,Z3355⟩,⟨⟨Z758,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),Z758,Z758⟩,⟨(R u1 Z1666 1),Z5782,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,(R (R Z7132 u28 28) u104 104),Z2463,Z2463⟩,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z5036 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z6366,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u62 Z2790 62),(R Z7558 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4135 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,Z5251,Z1222,Z1222⟩,⟨(R Z2056 u56 56),(R Z6774 u104 104),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z574,(R Z4758 u84 84),Z574,Z574⟩,⟨Z1557,Z5596,Z1557,Z1557⟩,⟨Z2336,Z6906,Z2336,Z2336⟩,Z3415⟩,⟨⟨(R Z806 u78 78),(R (R Z4926 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1724,Z5966,Z1724,Z1724⟩,⟨(R u57 Z2522 57),(R Z7192 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3616⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3874,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1101 u30 30),(R Z5071 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1914 117),(R Z6474 u104 104),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2859 120),(R (R Z7595 u28 28) u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4251,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5306,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2149,Z6818,Z2149,Z2149⟩,Z3230⟩,⟨⟨(R Z621 u14 14),(R Z4791 u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u91 Z1590 91),Z5670,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u126 Z2386 126),(R Z6977 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3470⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1751,Z6046,Z1751,Z1751⟩,⟨Z2581,(R (R Z7288 u108 108) u116 116),Z2581,Z2581⟩,Z3661⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32963 ok32963)
