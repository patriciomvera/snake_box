import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s13626 : Store4 := (node (node (node (node (node (lf 155653) (lf 14027382921) (lf 206716307161176) (lf 1103512761730449446)) (node (lf 10805715085) (lf 12396644407632502292496) (lf 3457357) (lf 7453151215494289850380)) (node (lf 12013838499) (lf 190221820510234) (lf 123159530176596) (lf 999917870841004080)) (node (lf 34638307581975) (lf 1974503) (lf 126459138850916) (lf 34638307581975))) (node (node (lf 4630585349) (lf 5302231115) (lf 3326217) (lf 1103489673596534846)) (node (lf 1243039678052057092) (lf 14430150867) (lf 3318163) (lf 999883785980035094)) (node (lf 10847144912193109418018) (lf 1008928926440472734) (lf 1867876) (lf 10847144912193109418018)) (node (lf 1564847) (lf 7584211047) (lf 1103496267042521096) (lf 1564847))) (node (node (lf 1155085) (lf 130306155323595) (lf 3162391) (lf 5460866824533992112136)) (node (lf 14832377997) (lf 9003002018649834291348) (lf 3244399) (lf 8191264183819008819232)) (node (lf 15906152589) (lf 1859683) (lf 8265105227498765598796) (lf 15906152589)) (node (lf 15235326147) (lf 974947) (lf 16442064918) (lf 15235326147))) (node (node (lf 1433759) (lf 7449731147) (lf 3391797) (lf 8191237149027105013768)) (node (lf 10805829787) (lf 53332287348821) (lf 3416479) (lf 882806693175001126)) (node (lf 12819226791) (lf 1892455) (lf 131955623329876) (lf 12819226791)) (node (lf 125908377182341) (lf 2007269) (lf 1103489671851704356) (lf 125908377182341)))) (node (node (node (lf 1161964990027153412) (lf 14564335813) (lf 1121531563521802424) (lf 134703328297008)) (node (lf 14027071633) (lf 16174948559) (lf 3244369) (lf 8781316788803793485836)) (node (lf 15235080355) (lf 1843421) (lf 136353669906516) (lf 8191327254005001420868)) (node (lf 105015777091751) (lf 2040049) (lf 1103463281693196296) (lf 105015777091751))) (node (node (lf 4630814725) (lf 13826097355) (lf 3260685) (lf 1103490773510832196)) (node (lf 47832447049751) (lf 14430134419) (lf 3514795) (lf 101166210138134)) (node (lf 126456052375714) (lf 53332690018337) (lf 2031736) (lf 126456052375714)) (node (lf 12819308705) (lf 131957436235982) (lf 1103463281961631756) (lf 12819308705))) (node (node (lf 147339658526733) (lf 130305886871693) (lf 3195163) (lf 747672307484508168)) (node (lf 120957017686156) (lf 52232775720983) (lf 3457393) (lf 765702099828031524)) (node (lf 1433647) (lf 15504023779) (lf 123158993305676) (lf 1433647)) (node (lf 55531042086981) (lf 811059) (lf 134703462531094) (lf 55531042086981))) (node (node (lf 1187857) (lf 14027448523) (lf 3309887) (lf 8781623031379431981064)) (node (lf 14966579355) (lf 1549291054346977364) (lf 117659958689846) (lf 972878685722574886)) (node (lf 7583703057) (lf 13208400242012121219142) (lf 9150611998930776129622) (lf 7583703057)) (node (lf 1468229558850871362) (lf 8121147447) (lf 1103500666968145956) (lf 1468229558850871362)))) (node (node (node (lf 1335443) (lf 14564237449) (lf 3162371) (lf 134704670638128)) (node (lf 1812111379) (lf 16175079633) (lf 3473749) (lf 936825693676109836)) (node (lf 1351717) (lf 1826911) (lf 136353804124246) (lf 7969930297422576746566)) (node (lf 16644513974) (lf 199018987405354) (lf 1103473177297993736) (lf 16644513974))) (node (node (lf 11074117765) (lf 44535388921925) (lf 3211535) (lf 1103512763743715396)) (node (lf 10256777044239291965458) (lf 46734814781461) (lf 3506533) (lf 999906875724562454)) (node (lf 2617548809) (lf 1585320401054597152) (lf 123157516910646) (lf 2617548809)) (node (lf 1507488) (lf 131407076245678) (lf 1103512759985618956) (lf 1507488))) (node (node (lf 253969) (lf 8707854109071898083468) (lf 3277089) (lf 7969732104954111623176)) (node (lf 4228128799) (lf 122610110881991) (lf 3391859) (lf 891802890870849572)) (node (lf 7449485359) (lf 15504007331) (lf 9150548947436481200212) (lf 7449485359)) (node (lf 14295802051) (lf 2007267) (lf 1103472079396962336) (lf 14295802051))) (node (node (lf 5435957261) (lf 13893198023) (lf 3227973) (lf 6051198665889813790732)) (node (lf 1297089471455674384) (lf 136903762043093) (lf 131953610063926) (lf 8191264187117543702566)) (node (lf 1499315) (lf 15504007335) (lf 131955757547606) (lf 1499315)) (node (lf 15503909063) (lf 16712130791) (lf 134702523793446) (lf 15503909063)))) (node (node (node (lf 1089541) (lf 1712265) (lf 3178761) (lf 134703463465030)) (node (lf 14161191059) (lf 1728595) (lf 3359067) (lf 8191327223218675843084)) (node (lf 15369281669) (lf 123160269340878) (lf 131956428636256) (lf 8781650092559614853200)) (node (lf 12752142506) (lf 15906676941) (lf 1103486371437723656) (lf 12752142506))) (node (node (lf 13221798021) (lf 1495239061920104516) (lf 3326223) (lf 1103512763877933126)) (node (lf 10805797013) (lf 117112149942421) (lf 3359083) (lf 828753601639006240)) (node (lf 1400875) (lf 1013431976714764496) (lf 7896161338824648720460) (lf 1400875)) (node (lf 5033746499) (lf 202317723713584) (lf 1103489670777962516) (lf 5033746499))) (node (node (lf 1216014783430770704) (lf 6376005711) (lf 3162411) (lf 8191120055436793167880)) (node (lf 6375596059) (lf 1108007568621101266) (lf 3473785) (lf 101166210220070)) (node (lf 7449600047) (lf 195719848296484) (lf 9150611997831264501844) (lf 7449600047)) (node (lf 15369674949) (lf 1859795) (lf 1103473179177041956) (lf 15369674949))) (node (node (lf 3288604689) (lf 16040714439) (lf 3227975) (lf 828743704692031500)) (node (lf 1335331) (lf 16711885013) (lf 126457528238156) (lf 999906875724562480)) (node (lf 1466515) (lf 15503777959) (lf 8855473106447699329120) (lf 1466515)) (node (lf 1630405) (lf 16577650871) (lf 1103492970520854566) (lf 1630405))))) (node (node (node (node (lf 548869) (lf 1777863) (lf 25233924184) (lf 134701583302698)) (node (lf 14026940557) (lf 12396716465226540220432) (lf 3490125) (lf 7674512144379207122956)) (node (lf 15235063971) (lf 190221015138330) (lf 125358553464916) (lf 936856486981271620)) (node (lf 11437512784544503578662) (lf 2040039) (lf 9150666049822886068324) (lf 11437512784544503578662))) (node (node (lf 1409392645) (lf 630859) (lf 3178765) (lf 1103490773108179006)) (node (lf 14295408787) (lf 14295916739) (lf 3408225) (lf 747687700647411734)) (node (lf 127005875364007) (lf 122609909481630) (lf 131956831289446) (lf 127005875364007)) (node (lf 1564831) (lf 62129856897103) (lf 1103500665089097736) (lf 1564831))) (node (node (lf 147335631970308) (lf 114912724082829) (lf 3227927) (lf 7674476113383164837896)) (node (lf 14832279693) (lf 1761367) (lf 3285391) (lf 828753601907441700)) (node (lf 15839084708) (lf 6913040483) (lf 9150548943038434689100) (lf 15839084708)) (node (lf 13624729795) (lf 974931) (lf 16443179030) (lf 13624729795))) (node (node (lf 1695903) (lf 6375989319) (lf 3522869) (lf 7969930263337716285448)) (node (lf 12819112095) (lf 66526426882133) (lf 3383707) (lf 891813892429758502)) (node (lf 16040452263) (lf 61029808365639) (lf 136353669906516) (lf 16040452263)) (node (lf 8412670172895966150788) (lf 2007253) (lf 1103490771363348516) (lf 8412670172895966150788)))) (node (node (node (lf 1204357) (lf 1712325) (lf 2007277) (lf 134703462531120)) (node (lf 936836693155217544) (lf 15101206733) (lf 3260753) (lf 999876089398607884)) (node (lf 12013887651) (lf 14832804045) (lf 1736788) (lf 7674755370644922777670)) (node (lf 135802102669479) (lf 136355549855972) (lf 134699301388296) (lf 135802102669479))) (node (node (lf 9463472261) (lf 13691871426) (lf 3293453) (lf 1103492972534120516)) (node (lf 1252030385236402194) (lf 963886882651390098) (lf 3375461) (lf 108856349163542)) (node (lf 126456052433063) (lf 53332689952801) (lf 112162400469046) (lf 126456052433063)) (node (lf 12752191648) (lf 131957436235950) (lf 1103473177566429196) (lf 12752191648))) (node (node (lf 13758505101) (lf 114912724033677) (lf 3178785) (lf 74770012094472)) (node (lf 1302559) (lf 48934106488855) (lf 3482023) (lf 7010528450110397169700)) (node (lf 3288719403) (lf 15369789635) (lf 126457528238156) (lf 3288719403)) (node (lf 11953868503918561476612) (lf 679987) (lf 134704133701654) (lf 11953868503918561476612))) (node (node (lf 1140957193) (lf 14027448519) (lf 3350935) (lf 666609712141336588)) (node (lf 14966841503) (lf 1549304248486510676) (lf 123157516910646) (lf 999900283486847014)) (node (lf 1369155862660497424) (lf 13208400242012121219110) (lf 125358687682646) (lf 1369155862660497424)) (node (lf 1468229559387742274) (lf 7986798679) (lf 1103503965503078436) (lf 1468229559387742274)))) (node (node (node (lf 1597587) (lf 1613961) (lf 3318163) (lf 134705073340464)) (node (lf 1812127763) (lf 15101206673) (lf 3490133) (lf 999876089398820876)) (node (lf 6778298403) (lf 6510338135) (lf 1753174) (lf 8191291228506517274698)) (node (lf 12819259563) (lf 199018987208746) (lf 1103475376321282056) (lf 12819259563))) (node (node (lf 13221601413) (lf 44535388921869) (lf 3244303) (lf 1103496271203270726)) (node (lf 1269787) (lf 48933972254741) (lf 3539301) (lf 972891874627551254)) (node (lf 3288653833) (lf 123710025179345) (lf 125356540198966) (lf 3288653833)) (node (lf 1597507) (lf 1974385) (lf 134700106694676) (lf 1597507))) (node (node (lf 385041) (lf 1695823) (lf 3227943) (lf 828753600028393480)) (node (lf 6375612447) (lf 122609976631495) (lf 3252619) (lf 972867685371478052)) (node (lf 3154468903) (lf 1876069) (lf 117661971955796) (lf 3154468903)) (node (lf 15369543875) (lf 2007251) (lf 134700912214048) (lf 15369543875))) (node (node (lf 2214731785) (lf 14966972619) (lf 3342661) (lf 6124985642184786214924)) (node (lf 1297089471455674384) (lf 15101272279) (lf 1490998) (lf 8191291208715307974694)) (node (lf 12282388643) (lf 16577847527) (lf 136353804124246) (lf 12282388643)) (node (lf 1035945575865442498) (lf 16712130743) (lf 1103486373450989606) (lf 1035945575865442498)))) (node (node (node (lf 872488965) (lf 1777801) (lf 3211529) (lf 134704134553680)) (node (lf 14161240211) (lf 5839167571) (lf 3391835) (lf 828753600833699860)) (node (lf 125355399856260) (lf 1008928926440472734) (lf 136354475212896) (lf 125355399856260)) (node (lf 12752142490) (lf 1941733) (lf 1103489669972656136) (lf 12752142490))) (node (node (lf 1122313) (lf 1495239061920055308) (lf 3178773) (lf 1103512764549021776)) (node (lf 10805797005) (lf 9003002018649834406084) (lf 3391851) (lf 7674593220167616217120)) (node (lf 163830319898658) (lf 1013431976714764448) (lf 8265096220299510841420) (lf 163830319898658)) (node (lf 5570617411) (lf 202317723467824) (lf 1103490770289606676) (lf 5570617411))) (node (node (lf 1302673) (lf 7449747535) (lf 3309867) (lf 101164196954120)) (node (lf 4228112407) (lf 1108004270019068102) (lf 3506553) (lf 891803990382477350)) (node (lf 11745452199) (lf 15906676901) (lf 8855473099850629562452) (lf 11745452199)) (node (lf 14295801989) (lf 1728691) (lf 134701180649508) (lf 14295801989))) (node (node (lf 5436088337) (lf 16040845519) (lf 3260743) (lf 7010429357724455305228)) (node (lf 2886000675) (lf 16711950553) (lf 131955086458956) (lf 999907975236206640)) (node (lf 417813) (lf 131407143297191) (lf 126458870415456) (lf 417813)) (node (lf 13356277897) (lf 2039929) (lf 1103496269055787046) (lf 13356277897))))) (node (node (node (node (lf 286739) (lf 14564253833) (lf 16712130745) (lf 16443179056)) (node (lf 10805715081) (lf 12396716473473078771728) (lf 3178833) (lf 7969660049559096819724)) (node (lf 11476983971) (lf 15101305045) (lf 126458065109076) (lf 8191246189211708604484)) (node (lf 11437512780695877238806) (lf 1974501) (lf 136354743648356) (lf 11437512780695877238806))) (node (node (lf 4630618117) (lf 113263389532354) (lf 3195149) (lf 1103496270666399806)) (node (lf 14295408773) (lf 14295916691) (lf 3473761) (lf 90163174998038)) (node (lf 100067236438178) (lf 1843297) (lf 1884262) (lf 100067236438178)) (node (lf 12819292319) (lf 62129856897071) (lf 1103503963624030216) (lf 12819292319))) (node (node (lf 1207006482650996740) (lf 112713566560397) (lf 3277079) (lf 8190984947447971807240)) (node (lf 120957017735316) (lf 48934106587207) (lf 3309935) (lf 7305658340891777351716)) (node (lf 15839084684) (lf 827491) (lf 117661435084876) (lf 15839084684)) (node (lf 14161633475) (lf 974899) (lf 134702925594646) (lf 14161633475))) (node (node (lf 1695919) (lf 7449731143) (lf 3359031) (lf 8191291192222633558024)) (node (lf 14966595743) (lf 66526963769431) (lf 112162400469046) (lf 909828290939273254)) (node (lf 16040583343) (lf 65428391780423) (lf 8412724221582542372950) (lf 16040583343)) (node (lf 1630279) (lf 8121147495) (lf 1103492970386636836) (lf 1630279)))) (node (node (node (lf 1335429) (lf 14027366537) (lf 2007261) (lf 134703730999344)) (node (lf 1204243) (lf 16174948557) (lf 3342673) (lf 828753600296828940)) (node (lf 15235113123) (lf 1810645) (lf 123159664394326) (lf 8191264204709729747014)) (node (lf 1107989974220161190) (lf 7449698347) (lf 1103469878763061256) (lf 1107989974220161190))) (node (node (lf 10000343173) (lf 13826089154) (lf 3326221) (lf 1103496271069052996)) (node (lf 1252047977422446610) (lf 1744981) (lf 3391845) (lf 122052099309590)) (node (lf 1035927981531652258) (lf 53332287299617) (lf 116560447045686) (lf 1035927981531652258)) (node (lf 1556664) (lf 1080995317645164718) (lf 134699570036748) (lf 1556664))) (node (node (lf 1155205) (lf 130306155323533) (lf 3211553) (lf 828752500516749320)) (node (lf 2214846491) (lf 47834326425623) (lf 3506545) (lf 101166076002340)) (node (lf 3288719399) (lf 15369789603) (lf 136353133035596) (lf 3288719399)) (node (lf 11953940561512599404548) (lf 1666396739890462770) (lf 134704670638102) (lf 11953940561512599404548))) (node (node (lf 2214731789) (lf 14966989007) (lf 3547567) (lf 5682263784414951669772)) (node (lf 1318945) (lf 1549304248956297302) (lf 125356540198966) (lf 1071957877524906022)) (node (lf 450611) (lf 13208400238163494748198) (lf 126458199326806) (lf 450611)) (node (lf 1468229559387799623) (lf 7986798647) (lf 1103512761596231716) (lf 1468229559387799623)))) (node (node (node (lf 1597603) (lf 1777873) (lf 3350935) (lf 134706147213360)) (node (lf 10403094675) (lf 16174948497) (lf 3178841) (lf 8191246158425383026700)) (node (lf 827429) (lf 53332690001951) (lf 125359358771296) (lf 8191327257303536304202)) (node (lf 12819259547) (lf 16175177933) (lf 134699301601288) (lf 12819259547))) (node (node (lf 11074183301) (lf 42336231399437) (lf 3260687) (lf 1103500669249847366)) (node (lf 155033153003538) (lf 1531272257522516036) (lf 3359079) (lf 828753601236353050)) (node (lf 3288637449) (lf 123710025179297) (lf 126456051843126) (lf 3288637449)) (node (lf 4765294659) (lf 62129856716849) (lf 1103473178103300116) (lf 4765294659))) (node (node (lf 647185) (lf 5436465227) (lf 3326247) (lf 7305658325498614562824)) (node (lf 2080595991) (lf 135804653068487) (lf 3375481) (lf 8781623046772594769956)) (node (lf 4228243499) (lf 195719848542276) (lf 8412724220483030745172) (lf 4228243499)) (node (lf 14295867589) (lf 2007219) (lf 134702523744288) (lf 14295867589))) (node (node (lf 3288473609) (lf 16040714443) (lf 3162439) (lf 6272559594774731063308)) (node (lf 1297089471455674384) (lf 16711885015) (lf 116561923440716) (lf 8191327237512327004198)) (node (lf 12282388627) (lf 16040911047) (lf 9150612004428334268512) (lf 12282388627)) (node (lf 14027382981) (lf 16577781975) (lf 1103489671985922086) (lf 14027382981)))) (node (node (node (lf 1409359877) (lf 972891882010476680) (lf 3227913) (lf 134705074077790)) (node (lf 945853788618653843) (lf 696403) (lf 3473755) (lf 7674755343157132083220)) (node (lf 6912598055) (lf 123160269340830) (lf 1835104) (lf 6912598055)) (node (lf 1432179319744348190) (lf 1941709) (lf 1103490769484300296) (lf 1432179319744348190))) (node (node (lf 145136608681988) (lf 114912724082885) (lf 3195157) (lf 1103503968992739416)) (node (lf 10403094669) (lf 9003002018649834406036) (lf 3457387) (lf 8191120068630932701216)) (node (lf 1400995) (lf 1013431976714698912) (lf 8486457149184428113996) (lf 1400995)) (node (lf 13624713411) (lf 16175194321) (lf 1103503964429336596) (lf 13624713411))) (node (node (lf 1433745) (lf 5302214727) (lf 3244337) (lf 891787497708060680)) (node (lf 6375596055) (lf 1108007568553951430) (lf 3187075) (lf 972868784883105830)) (node (lf 12819226795) (lf 15369543845) (lf 126458065109076) (lf 12819226795)) (node (lf 15369543813) (lf 1108019663920054450) (lf 134702523777060) (lf 15369543813))) (node (node (lf 5436219409) (lf 1712209) (lf 3293511) (lf 7231790286609372577804)) (node (lf 11208532131) (lf 1117015867454570708) (lf 1671244) (lf 999910174259494960)) (node (lf 169328146415636) (lf 9076870067985174806694) (lf 131956428636256) (lf 169328146415636)) (node (lf 14564335815) (lf 206716307161176) (lf 1103500667102363686) (lf 14564335815))))) (node (node (node (node (lf 548883) (lf 1630345) (lf 16711884985) (lf 134702925594672)) (node (lf 14026940553) (lf 15101206735) (lf 3211601) (lf 8191020978444014092300)) (node (lf 12013854883) (lf 15101305037) (lf 131955623329876) (lf 7969930296323065118788)) (node (lf 101717107957927) (lf 2040037) (lf 1103458883646619656) (lf 101717107957927))) (node (node (lf 4630683653) (lf 113263389532354) (lf 3244301) (lf 1103500668712976446)) (node (lf 116558232961156) (lf 14430134467) (lf 3490145) (lf 91262686642198)) (node (lf 126455515504802) (lf 53332690018385) (lf 1966192) (lf 126455515504802)) (node (lf 12819292335) (lf 13503521126143398363182) (lf 1103512759717183496) (lf 12819292335))) (node (node (lf 1207006482650996740) (lf 121509793849485) (lf 3326231) (lf 738665108095549448)) (node (lf 120957017735308) (lf 52232775721031) (lf 3408241) (lf 7969741127546529169444)) (node (lf 15839035532) (lf 843875) (lf 9150593979034708475980) (lf 15839035532)) (node (lf 1613893) (lf 811091) (lf 134703328296982) (lf 1613893))) (node (node (lf 113261375897744) (lf 7449862223) (lf 3162431) (lf 8191327221019652587528)) (node (lf 12819095707) (lf 66526963769429) (lf 116560447045686) (lf 936849888703545382)) (node (lf 7583703087) (lf 61029808136231) (lf 123159664394326) (lf 7583703087)) (node (lf 1468220762757849154) (lf 8121147479) (lf 1103496268921569316) (lf 1468220762757849154)))) (node (node (node (lf 1597573) (lf 1777861) (lf 16376496348) (lf 134704133701680)) (node (lf 1543675923) (lf 132506252353741) (lf 3391829) (lf 8191102043237306908684)) (node (lf 8338730055520019054755) (lf 1810637) (lf 125358687682646) (lf 8781560015069509140550)) (node (lf 16711622839) (lf 199018987405386) (lf 1103472077786349576) (lf 16711622839))) (node (node (lf 11074084997) (lf 1679437) (lf 3162383) (lf 1103503967650562116)) (node (lf 1252047979033116695) (lf 48933972369429) (lf 3457381) (lf 999903577189629974)) (node (lf 3288653861) (lf 1585320401457315920) (lf 8855446061760190873654) (lf 3288653861)) (node (lf 1556640) (lf 1080995317645164718) (lf 1103490769752735756) (lf 1556640))) (node (node (lf 1679501) (lf 8707854107422429315212) (lf 3244321) (lf 7305649318299359805448)) (node (lf 2214846487) (lf 52232641372183) (lf 3359091) (lf 855774093315014692)) (node (lf 4228259887) (lf 15504007363) (lf 8412679184486756958292) (lf 4228259887)) (node (lf 11953940565910645915652) (lf 2023669) (lf 134705073340438) (lf 11953940565910645915652))) (node (node (lf 3288473613) (lf 16040730831) (lf 3195205) (lf 5903624713299868942348)) (node (lf 158331889238032) (lf 14564384981) (lf 126456051843126) (lf 8191237165519779430438)) (node (lf 417827) (lf 16040911075) (lf 9150666042126304673878) (lf 417827)) (node (lf 12027736550504854511682) (lf 7986667575) (lf 134701314867238) (lf 12027736550504854511682)))) (node (node (node (lf 106663500726404) (lf 14564335753) (lf 3482023) (lf 134703329247300)) (node (lf 12013707411) (lf 8855446076609906966672) (lf 3277145) (lf 7969930265536739541004)) (node (lf 15369281699) (lf 12913153249393488019486) (lf 126458870415456) (lf 8191327260602071187536)) (node (lf 12819194011) (lf 1974509) (lf 134702523547656) (lf 12819194011))) (node (node (lf 13221666949) (lf 44535388872717) (lf 3293455) (lf 1103503967784779846)) (node (lf 1269907) (lf 1531272257522515988) (lf 3457383) (lf 8191210137324945391642)) (node (lf 162730942447652) (lf 123710025113761) (lf 131953610063926) (lf 162730942447652)) (node (lf 5033730115) (lf 202317723713616) (lf 134700106907668) (lf 5033730115))) (node (node (lf 647199) (lf 5436465223) (lf 3522857) (lf 7969741112153366380552)) (node (lf 4228112411) (lf 9076798002144061571270) (lf 3408249) (lf 828755801064947750)) (node (lf 4228243495) (lf 195719848542244) (lf 123159530176596) (lf 4228243495)) (node (lf 13758931077) (lf 2023603) (lf 1103489671583268896) (lf 13758931077))) (node (node (lf 5435957257) (lf 14966972615) (lf 3211591) (lf 666609713886167052)) (node (lf 1843361) (lf 15101272277) (lf 125358016593996) (lf 8191291210914331230250)) (node (lf 1466531) (lf 16040911015) (lf 125359358771296) (lf 1466531)) (node (lf 14564253893) (lf 16577781943) (lf 1103490771497566246) (lf 14564253893)))) (node (node (node (lf 2483101701) (lf 1663051) (lf 3260681) (lf 134706147819630)) (node (lf 1220629) (lf 712787) (lf 3277151) (lf 855768595756695574)) (node (lf 6912663591) (lf 123160269275294) (lf 131956697071716) (lf 6912663591)) (node (lf 1564855) (lf 1957999) (lf 1103492968507588616) (lf 1564855))) (node (node (lf 9664798852) (lf 121510062301387) (lf 3227925) (lf 1103512765085892696)) (node (lf 10805747853) (lf 9003002017000365523092) (lf 3162479) (lf 7969903254934091546656)) (node (lf 11476967565) (lf 1013430876934635680) (lf 9150539935839179931724) (lf 11476967565)) (node (lf 14161584323) (lf 132507124990160) (lf 134701180551190) (lf 14161584323))) (node (node (lf 1695889) (lf 6375989323) (lf 3309873) (lf 972852292208689160)) (node (lf 6375858207) (lf 1777753) (lf 3219847) (lf 855785095410728998)) (node (lf 16040452267) (lf 9003074083391570215076) (lf 9150666041026793046100) (lf 16040452267)) (node (lf 125908377247941) (lf 2040053) (lf 1103486373316771876) (lf 125908377247941))) (node (node (lf 9731940489) (lf 62128917192781) (lf 3342663) (lf 7305577262904345001996)) (node (lf 11476967587) (lf 6375956507) (lf 117661971955796) (lf 999913472794427440)) (node (lf 1499191) (lf 1892581) (lf 136354475212896) (lf 1499191)) (node (lf 1712327) (lf 25233924214) (lf 1103503965637296166) (lf 1712327))))))
set_option maxRecDepth 524288 in
private def p13626 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x206e1e983cf05b9206606780790ea9205e06e8815859e02b2409c1310da11e6e26c8402879b0f3426a46d382661b4a351c2cb0d451b6e0da879a8d8b1b1409a86da902305b408a87628cbf04bc098865e8e8b05b408a83430f9a0fb43a2480f85420b6a406c41103951b3609981310d991e1e20f847b0f0e079a0cec0d10339043e1ec83db021d202e18682ba90130de4230480780be01741d84805848a200e0de82268857052c2154801835206623ffc15302411ff615083f907b90f261e4817c8ff70d141aa47f986120cf23fbc0e302b91fd624184b0871f0d1425584a1071d1fce1ce804f02891fc636b86e5071a1bb23f7c28b067d1fb624982b48fd70bdc15d47ab87ea1eaa3f4c3a7093e10da3f3c34506ad1f96111838e86df0dbc1ee477380361dca086c15b020a049a085c10b021a0f723f1c14b086d1f86190805b052d1c5619a83208d83097c25446bf8d821c5419586be8d830c9c19686c08fbf039403343b98772105c26c47138e26079a3eec08901021a0a3edc01b046601123ecc035014d10ae021842b0275137e01384de82bb057403347d785660ba221ec2b3087a00f23eac08f012619b221ec43d014109361268397052d0d7601c835d02351f4e01c80168eaf033c3ab80ae8fa3067c0b881988f9f0c3c02780c88f9b0d0c1ab47cb891a12aa3b1c3430ec50f1e24784ad06aa0f1c15a47c985420af23e3c1df06bd1ade26b8400893b0d341a580168903120424e46af84c212a2350c08100cd1a7e114822d037a1caa06cc0350235035e06b80d501b1035e06b869f01ba1ada06bc0db01ae037c35040d981b2035c357469180ee01ac03a86908f4b039404487a4833b053c0ce47c587c2046a3e1c14f0f8310dc234819c8f7f01bc11a8025008d1e6e01081e90e271e7401e470d80e200943cd470b8e1a0964131870a8e1b1c4c12b870c8f7b0c3420747bb84ee07ca3dcc25909511ede00d82370ee700f43b98044816b035c05a41a38346019a399c0eb0e651ed619682808f4306d40f344e184f61382399c1650e651e6e11b80448f230cb4078476d86ea07ca3a6c329059203c43b680ac81630b3c05844e389521d32270c165075d137e15980a089bb050420744d3805e00fa0e0c1b503d106fe0e081bf07b9133e06c84a8899701f43d044c584ba1e6a261c077050112fe0ab8790897b033c05644b984ae07a211cc27f047110fe269843e89531374270400989ba0022236c4dd097d118e236846288af11b422b44a78952129a249c4a90925120e2548482896f132c25e44b5899612da240c4cb090112be26584ae879b138c1e644a189c612e2246c4e3096911ae235848c88e711ac239449f8942131224bc4c3093d11be261849688a3130c228441189be11ba1e6c4cf0799002620880088e9f024c3a742bd87c60af21afc3e106bd0b061f182c085770f8c15d42bf87c60afa204c3df08111ece19b873088d3128423447b1822a1c8a3d7c0fd02c61e7a3d6c0fd02351eae0f882da8eff09e43bf474982be0ec221ac2db0631016621a8058805700ac3a447a9805e1cb23d3c2f3067d1e9613680668f47003401f475f8ebe011a3d0c3b505051e7e1bb81268f3b11d420c479b882a1e2a3ccc2c306451e5e3b680f48eab01643aa80ac8eff058c3bf47958ece03d23c8c0d70f211e4e13683228f23024c3c7c1810ec91e3600d80468f1709540dc81e8885f016421784dd090a0a0a3c4c38107611e1e001803c887310e402c431d86560c723c2c41d09111e0e1678263082a07b2270c42f00b1134627084d107991e0624282808eff0dec1d8477d804200f2238c4d308e11dee07f814488ff11ac23f475f8ebe0162218c43100b10c7602c8285063a10ba3bcc189035d1dde07e87508eeb01ac021803d0ee710742134771853e0c4c1804577862615da3b7c29d05691db6221844e8ed700b4396445b891a11ac216442b88b61284215449b89c2126a21bc43700b1123e270848e8ed303dc0d7443d887a137c20d445989ba1162229c4d308a51d9e227841d89a610723b2c0590eaa02c2212c4df08491d8e1ab8745879a1d14255476181ee06c23afc42f09ba108a121c2690485105623f8059082a10e2219c43300b11d7602c81e9086611e6269847888bf117c02c475b805a00fa3acc26900cd1d5e3aa80588ea71d4c02c444389a6110a3aac44309a610ca3a9c435088a02aa22fc437082705ac209845e88831374220474380b21d0c20c475182c20624092474f81aa02aa224c4df089111d626e84748e9b112c078474b80f203bc02c874308951d2603f803e889b11343a3c4df08791d1627184ce8487090c11444bb89c212ea3a1c4dd085d1d060b084c981fa0492230c0fd024d105e20b84c88213041c08483dc87e71384230418f87e60f7c0c784088e7f1cdc00b446589c6119224cc49909c6135239ec29b056908960e182248e7709c40e1822c88cf1374233473988f6111626184448e6f040408183dc8e6b09cc116473384f6019a398c26d0e5f039418d472d810a00fa395c30704a10c7626e8484844b09c4112423d837a08f218cc31d00c60c62394c0e5066e1c9e136831e847b08f413482248e4b0c3c207439384460e4a391c3ff06ae1c8626b84ad89c212b238fc22306051c76143829300cd0a9615182a5002d1c6e082815b0259) (ReplayFast.packedGroup 6 0x1d5c167868701d21f543a948718c8201cc03080fd1012118433f836106ee1a2413286db06ba19f23f1c64109920dca007c2070cfe003c33b472d840a1a12234c36102b619d4396847906f207b433f442f876a10ba21bc43708d205fc0ce431d84b20c723e9c1ff0d051e2e33c87770ce11cd6068814f09511cb60aa8432837f06fc3e944c18292052c0a681510cea19cc4388688893f0374335446d810a0b5609a8640801f003c33987a9025e19c2007c00f0d12058c1bb8127001a1cb2007c677010a00fc109867d08da0994007821b0d0a08643d0868308f20ed403e848905060a14117869d064e0b52236c66b0596117e10d868486df1cd4339807d08da12142608479093e0994142836f06c20434230867502c21f8c33d80db0cd50dbe132878b03da0dbc340831508be1a1a0e2c273038921ee0c4867890f304bc09986710c821cd443bc2190d051cd609986410f5219bc365836e8d9f08bc11246cb819e19aa22fc3b500fa095c22f81e908f212241428325075619b406a866a88bf06cc39a436f82a20ed41b74373826a19c21b7c07d04ae117a16ac8410d0d0b4e1b9836e82130b4c16a81088d3b1b2c34e82350d051b2e11b82310d011b2636786c9029e1b2a367c14b02aa1b3a413c59b0066167a3e3c2790f8d1eb61f087ac8f8f1f1c1bd801503e51dce06782cb015d1a7e16580c4848b00e40f141bd80d61dca019c03307c20f8c0de82448c6f08c434f457580ee0a143c2803c86230314157c3e107be0c4415782e3022a15d2188c3e107be0f8c17082e5062116ee2e486350b7618dc06247f58eaa10543d3c00703cd0cc613f83308e4b0e7439241e187360784413449587c20e6c2074481811e0374056435980ee01d43074311822a156211dc23b0fea0d62180c47509290abe1f083e3022a1552062c87707c6142c28982e70a3a0b7c159887906220abc04f80f7081a1e9c19f80c9018a13f413e8041016608ec240830090f310341e783d305ae07fc19c479d8f3a218243bc3df0a51217e07b833a848b09140f1484981b6153a3dec0770ef91c1e17385188d6f009c42f463785960b2431b465b8cb614721e3c3ed10910c2e1f187bc838b071411641a383461c1a15dc3c70d6d077e18581df05752146074885081e70cac079405980ea052c02c40d981fa036241cc08f019e20e225bc30d096d21d61f483fe857f0c3415f40c5881a0312439c2cb10b5024e04980ac90e304143cf486f837209740f44797803600f2055c0cf0f2e02aa239c47308591e4603d8790814f04140ad8124805b00b4053486d837a2102435c26704b60cba434c39702851a7e12a8282896f0a9415d44af868a12bc25b869f06ad219e06e82c90a9d219613187a090c7095c16587a090c309740dc81e6887b007421e40b181ba02c242fc1b510bb0acc0e5476780e603bc3b3803c8d3f213408883958272050a147c229072a0a3c34f47c786f6214a3c3c2570f0d0e661cc87c68f8703443e1485b819e153a389c787088a12f400380010e2500be017873e90b312b41ac48578192031c04a87d890ab005c05b8492854f0fe4153485181d6066a366c26d06411b0e0cf81908c9b06f400b454f811e02b21fbc05b0a9d0f760b283b082e70fdc0b983dc8133026432686cd0d8505ce0b988548133214404c485582ea005a429c163024d214609a812f0ca51c0e18682a5002e028c15e465b8626144a04cc6d90d9a196a01bc037014d025e04b809907b9068e2038702834306840d1484f8612103a120c241081d088e11185428fdf03dc0cf81ae8f4f0bcc3f7455181ee0c243d3454f80be0c8a14fc29d053e1542287c2e50a1d0d46172854e869f0d3c1a8479b8f360d5a22dc45b050108e611182388f3712bc3cd47218e42100a421c3fd0e431c843f3450d85c614322bec8430af9126617084988ffb0c343fe484d868a0e42425c34707da0e84424c11f06d50c6e139831a908f0054155484584f60c6a266c4cd065d1dc61398228854f0a9c1ee47478e8e11da266c4a709991c7e3b885450e3e154a421c3a10af521061398226907f136425a836a8e3f0a7438f483d87d20f9429a483b90020322249c177033505e602f831a82ef05dc0bc8016849f124c127483981421134078481f85420c3440f48378542207a3fec2a105e20aea3fdc1710ff91fb63f684b0851f09a4147449183920ad63fd849105690a3e147822889ab123426a483586860f9439147fb895e1fea419c3e507fd159617182e70ac920c60b8819f033520a613488288e7b15d417085688933072439e4493845a09a4128430389320c0a1e6c34707ca0f321e5c49309610ade1e582b6905f04543e6482d8072046a217c07d085d20ae007811a905309d41df455d87421572413c11906bd13fe17284fe8f13057c3c4474d81a61d323c3c0770f0d10ae037842a902701cc07847e184da1f82265c25b0995131603b84c48ffb0f8c3fe424d8106093238ac0e50e291ede03887b68eeb006c3ba47eb860a1faa083c10710250eae07483aa8f1b01ac3c6482584f6057c033482384fe0cba3fcc0f70ff1208608a8356903f0bbc15d481d8022002c08d4813830e04a23ffc0fd025107ae0da81ea81f703ec3ff44fb8a3e13ec0e4850686a30d4400b46c58d8a04cc40943ab84e60c7a1d4c3a900ca0eaa1e6c3cd07fd)) (q (ReplayFast.packedGroup 6 0xed409a867106de0e9a073c677001e19042308372815f02bc002827900cd03860fc867d04061a140078641093e0382071c1510865003e36786770982086434187a3001e19bc335845f04ae033c16587f48163095c0e040af824202c2055c2770b5219dc05581f305860424335874f0832110405740b58f4605840b1867b0d12036c07340af8252049c0bf8161015e036c33d40ab802a070c340810d10a619d41c68688813b19dc0aa86cb00e605fc09a8671086e03f404e803d00160064010867d0c9a07e4340825d0cfd027620c84670339026e1328151102a05cc34287770cf619ac16580db0fe9023604680870c8219dc13783bd0e9a017443e408d8cee09bc002808d0ce604cc442408d82c6019a02ac0d30d81004e33786410cee015402b81330ce6004c0bf808d064a02ac07a8001089e1074006408d84a6001418f40138c821f8c0b1874c8017004c071867f0016094c24b400b801619cc04e8125016a1a1c096809b0cd6060404680cf0ea905ce43c8672824b002c33980e30cfe08b409281750d11049604d800b0ce619ac0c0808d02ca19ec06d878e813b21dc337409b8cd6002c33980e30cfe0b2c3428677026612fa005c00b013602d43438677102a19ac0b0867b01b60194002879908d1026e05a86870016060433b88150cd6058433d80db00ca023400880050f321cb2005c09d0cda026c009800b002216a4092812706e205ca0bbc2730e5d04b600280690f46019c1368682816b19dc33580dd01c619fc1678181011a20543aa409d81c619fc335818101aa19dc0f7881506c202743c18686813b19dc05a8005102a04b403380b30026002c0bb809c825b04b4344866b01aa038c33f818104a609d413d84390d021a1c23f831c83df04b4344866b01aa038c33f81810cee2054154843908fe07bc13a827b0d021a1c18ec1b9059e079a0f7c005025a1a2433b80b503dd0aa633b80b5025a1a24002825303df201c03340b5902a04b434480e30cfe004c03281650cf6125c05a412d81c619fc096867302eb21e433b412d845a02cc0f7812d02ea058405a867a82eb07bc18e412d81c619fc008800504a6099413186890d0e058c096806702ea027604e82a907ed07be00881ef02c221ec09241ef83de08b640a867683df0d8433d83770d1207bc071867f04ca19ac06a81810f8102d633580d5011a06042188449016907be071867f0d12099433580d50302004c008800502fe19dc40a81250872019423f822d0d0206e417f81ef0f321a1a071c0e30ce619dc103827d82661902071c3790fa619ac13e87a30eae1a1c103864101c6015c06d867b0cee07e433e877d084211ac2708283045e089434e44e187660ed4270868881c7004c3a981f3040e19043d182c30cd6023407180ac8eaf1e8c33580dd04b2004c3a981f3058619ac0c0808d0ea91d4e3358181011a094c13b826b0d0e1a0c06e87a30eaa09ac34187a30cd6094c13b868701ba0604254841905921a140fb82050cfa1df4320474f902a1d5a3a6c1330ce51cb63b2817f02511b3e103867e892f09741168680863b0044093418183020524008812503020c743448159092d0c760c0814900221e7a0c0c8890ce5038619382590f4612a424284c30d9e0382090c689020a19d439d838d0d010476069831c81cf096c0ac843281c31e8c13e86810d3a095414040cb80ea00f2006c0730079001644086830f46038433f800d0ce6001412c868701d603a4335867b0cda060406586410e9e038e222841f0ead032e070867f0e5a003433988810d06001412c868701d619ec335818101ca19bc07487d50f460cb4055400591021a0c3d188870cde001433d80e701d619ac3ea868701961d3434240cb81c6190407082050cfd001644086830f460474335800d0ce6220434187a30196055c219845303020484002875281c7003433980e31113053433b40e381c219fc0fc867d11021a0c3d180e28eaf1df43ab4887801a19cc43bc00f10e321dc32047a380ee01ec3d1411d81c219fc08e82070c810476438800d023a19ca438c0e10cfe038c3abc1f90cf9038e06587430ef9038633588810d06095c006867301960384337807b01c60b3c34380eb01d219ec3ea815703021d4a25fc21b0c81038e440868301c219bc12b807b0e2619043ab845e81c322043418257001a19cc00780e101ca038c320866d0d0e19ec03b82cf097d1d5e440868304ae003433982cb0eae19bc00780e101c61904336867b00ee12fa3abc8810d06032c3ab87738886113c3c84757801a19cc3b9875710e12206440888584321902440c00d0ce621de099867690e3060433d481580f201d43d1c66f001e19023abc0cb01ce03ac33587d5102a1a1a24bc87b0cf502c61bc8126807f098c440400d8cd600340588496801b016c0308125001a03f401f887f0c8102c63d1836106ee0de4344867f042619f40bf800f0cde21dc13281b500f61d5c0f4867b08f6039c07584450faa02c434347a380b601843d18126892f0184320849708c221fa24bc66b06ee1a241bc867f04ca221424b868701ca21c2442c64100c2049407e887e90e321c433744978cfe0b3c1b080cb02fe125a441c739015d125e057844708fe220218bc2c710ca0c5c24b847a91030b3c0f648718c8221c443fc671026a19da43ec37707591d5e065815904ca) (q (ReplayFast.packedGroup 6 0xbdc18281a901d60cfc0ee8287106e0c8a08ec15904cd028e03d811c813f013415b822d0a42027c2a48115068a05dc41a87b10f3615142a583e905be028c295409f83de0c3408a83450fce1e6c39184b109660b7c1e283e70906118c0be809f05521f240e385710472159a116c2b7045a013429042b787f61da4361876083a7168c30881c1826a17a20d6c8510641067e0c881ac82c304ac0b081ac811b0cec19f404d8382067c1cd8143028e013409e885503a60d2c04641dd841e0f2a0e0c3b90382102413e81c108120e1429b840309b2136c20b84a70a620cc429541d383ba074c42a41c1877207041c2839b056e0dfc1f483ff09ae12ec2338143093204e41c9853c83830dfc1cd83e1109e07041738385097d0ade0e0839b070a0f8442782b683830704046834906820fa41fe84d709760e6c1c283a9072a0e421d4c3e907fa135c0b681c1011a0d0414e84d0838313241f483850426123c1bf83a908ce083c0e08669026a1b52247c1c707fa135c247876e89930e141f483fd09ae05b426481c7011a0d04268829d0ac113261f483fd09ae123c3b7856088130fec20444c185ce14721c8c467072106fe0df82150ff112fe28b8519093f1264275449d8d8a1954097865c87870f0c3f3449990ea1354425449185360b8424844978e3a0cfa236c46d0a8d11ce39e855888db0b842a1424f861e093a234c34306d508b627e850b045a14721b4c4e909ce13bc27284ed01ce13aa1abc34306d21f2c1ab43af80ba017c1d744678aba1582230c57b062615b222fc57f062615ca16ec2d904060b72226c83d07fd0ae615c865f0da6194215cc6dd05721b1a1c7c38f0fcd001600e801b00090cee136833a877713341dd444983f20b6a051c0a30ff50cc613f81210662208c1dd886b02a2034c3a542e58a760b9429c443d838e027c15444398a2e09fc27c410f827a043a116c2e704590d3e03e834e87e701ec1f9440180f603ca0b1c07302c50c760a8831c87eb01e439a400b81a6002a18bc263062d0fce12b87b481e7034c079435185be0cfc04e42518a1e14520eac1d504a1069e2b281a685c70fd40f882ef101d09f629882e70a59099e133827c854f005c24e82a6856f1c1c28342978802135c24783f3056e05f2032c05d00ca0a5a15ec2e705c615020e8c1d10e0505e602d8178834f0d442aa4067834e019a051c30d07b2028c15e443782860c7c0a244318a260b8c285442f8a260b9428e4067834a019a204c1910ec10f0e25584a110990d5639b882c845b072411683c107861fb41aa40118022211a053c189014d0fc609785908797082c19f43c982621a9a1e3c25703cd0ee61cd830a81c7013c071405180a200f21d3c3f108110e661a1883e85830e841db42b9826a195a154c30d0581025e1f1809705720aa21cbc2330f1900fe06e82cf110600fa02ac32b00a907b613281ec86f706d41b942c985960b2437d437384ca1d721b8c2b30259073e1598027039d05de1f38176815f0e74057425b84ae096c12a870e86df09ec191434f84b60ed4142431f8062046a02ac25500f601543c0431d84b610ba18dc14b0865093e027839d049d0c0613a880283bf077c1ec839882af0d1c1e34123824606320aac15702aa1b5a174c2570f410b56035879685770b1c43242a9806a1cfa049c0d5012509f606f87e881470294051834e84df0584095422d83920b9c15d40e7868612641e580e683df0e5c18541c386a60e2a0e0c3b907fd06fe184885e833b0a4417e418b825605840cc418784ae0a0a0c0c025039611cc022417785ca210a0bac11b072e1dea0b9c27b07b9058e12b871282b7033c078412d84c60ca416381e706020ba2094c791089a137a093c091087904963a483dd0331048613f83b6821312b41f983c906ad039e0e4835481c70e740a340e184e61f7a057c28b0e55027604e851b0a120b8428840ab81d20c6a04ec09d0a1a140204ec2e709fd02361cd835e811703ac190401384b2037c254400f80f2038a005c07b0f71001600780130016001433b808b02a20232009c0050cee002c0a7867b029a19cc236878a8017002c009809d0ce5004e009867f0fa6004c33f800f0c82096412d86870d120dec05540138cd60014007825704ca098c3ee868900261a1a005c00b013a19cc43d800f0c821d0443f400b8cee003c320874d0016001402e84c9015e19c2005c67b013a002c33940b5866a05da057c00f05a9002e0bf866b01b60014034805d001e19042198479015e002c33b867d026a19c440484610cfe0d8405840af800a01a43ee866f0f8619da005c00f0c82002c2d486770cf2061c0c5837301fa06fa04ec00f10e1026e20f877c811b023434440058cee0014339800f04f9001633b80050292026c34180b50cfe02bc04e40b5801e19041bc80e101561a1a04ec67d001e190433b800502c61a240ad867502c219ec09a867101361a0c12d806503ca06d410e80e70ffe0274337866b016a11e40f382c3059e1c5434340e786c212e423c80b50cd5026e00281630d1219dc0078641026a19c433c81ff042a026c33f40af801e190409a867101fa0d72002c677102a003c320800501ce1a0c3ac8681015e19fc12e81b9026a023433886790d1211843bb815106c219ec33580db0eb9039e33b800f0c8202bc33f825701ce0d841bb868902a2) (ReplayFast.packedGroup 6 0xc37580470d72020c373832b04b201a402a828109161144200405581061b9c11b86e101061b9c02f822f0466200c372404781ba109c02d805d00be1a8434680850ca6006c04186e700d21c341cb80470dc2015437240dd80b6017402f86a10d1a021406e865281db08dc22d870c8007000c1fb4087840a1b8a040c2cb02c5000e04186e70586000c37080810ca61ef420c841f08ea110422882e90dc60b4437486a901da024c36f86b51092036c34d808701721ae2043c32d1025020600186e101061b9c034807f010a020434686b90dc60b4437486a9065a021c214845102b5021e041870d0dcd020600186e100fe1a3401280830dce08dc16182e908ee1094172404983f21b8a001c2c30006020c3738049010e1ba416886e30d5208443298787088a0202043c08705be000c1eb83db03f60b6a043c0490ca61aa404186e7010e1ae4067877301db021c35c80cf0586020c3738069097a000400540878586000c02f805b00ba1a8434682d50832110435480818126065435a404980921ae40428003013204041ae404981da06aa005c32d0f2a0032001c00b05860bdc34680810d72000c32980830dce012416986e280170fdc00540498326021c37480030ca60bdc34680810d72020c373832d0db2002c0248241083e1084228846b03aa015c40942f785ee000c0de865285ef002c04186e7045e0bda177c5f1081d000e00182070dc507160fd86e2800701fc34680870dd2002c04186e7038a1b8417780830dce095c04286b9010e1ba41f98489090e11e421282e50006079c16586a885cb01fc172868c838b021435c807f0d1a020c373823707e6122423c88630d51021e10d80870d1a080c3718653060202640e281110db2020c373801b036a1e34213842d08f211c423582e90162073426583eb08d21f2c3e64301845e002c043868d01061b9c17bc2330dca08dc43686e085df08bc119886d0dc90b96034804485a7058c35440878016080c0e280498db201fc32980830dce1b8c12b806900be017401086db007a0d8420c8421083a11ac02483b3076a0eb4376404981061b9c23a82e90586020435c86d904ae01a42f88637050a1b9419280ab0d6a03341fa800f06361b7c37680870dad002e04186e70dd6002c19386e90092089e10186e28093016c02e805f01061b9c375832b0d721a8434680490dca089c02d805d00be020c373832b0d721a8434680850ca6006c36c83270dd20964034878d084e10b423c846b0506059c3af831505d2071610786e08093020c373832b0d72016c02e805f0d421a340428653072e109c23c831310c1002e37581c50dc6002c024868c844f08bc11b88030dc1012e10986e08093012c04186e704b2089c244848708f2109402486e510c2052e16786a88093020c3738069009208bc11b814a844f020c373806900be0a04117823304521b920a5c3010dc1012e376804b0db1037620e82d481470a0402ac22f1005012e04186e704b201a40a8834f090a12a406e86a88017071437186eb01061b9c04086d90d72002c02586ed02a20ed4051404b8dca06e404086b90db201fc32980830dce1bac1cf805500961b8202ac02104ce08c42448055026a11c40a583c30399012e37281b901021ae406986d901061b9c12c8069044e1b5c18d847903ce0b1c025422780fe049609f80988017020c373825900d2017c0058281045e08a2025c20f0dd1002e04086b901061b9c244847900161b6404186e700be0544376804b044e06cc25c83610249071637581c505a61cec37242d381061b9c12c82d30912121c23884250db2020c373815102960b94346870d03250b9603f865301061b9c0fc86e1004208c40db81cd026a0f0a169c0830dce01a414082310325071604186e70dd609640e2868d01021b640ea86b901061b9c005c00b0909075604186e700d20a141a783b30dda0dd41d741c581061b9c375825900d21aa406e84a9090a0a0411b819383f21b82043c193038a0b4c403408380d2020c043868d0ca6006c01e841b084a021c32980830d1a006c0348042815f0854374403781ee013c1ce830703aa00dc05742c987be1c9215cc30f092908b611682b8857f13ac15ec4e504fe13c2153c3e5073220ca152c0a50549070e1f082a6800b001401e418788da14fa064c25d0865031e11b8095885a11ac213847108f206d40588187039a0d841d981c2805b0324063809500590ade37a87010266199a145c5770ad5075614581d484fb0d0c1b6426784aa08c4261424f888211d416782630f4e205a120c021007a1ef403986ba8023004439b423984721c0211fc23f048108e616486ad058e1aaa116c22d0472093c097849d05961922127c64f0596191a11cc6c5026a04cc351422d845a0b2c35283c90c9508b624e86d083c31b8c13186ea83b707840ed87ea83c30e6c1a6811706bd076e1ec81e10549018e07e806283af0bbc0be80a503b60afa0e8c54d0392158a0e3c2bd05c9018e42983be80c3018403183b082fb074425b4037809e0c3c3e78037018d0426260850a806f025401b40e382120d4c3f980e3103a005407f801703ae093a084c09f022208b416f817d038e0f041ff84d7021210f442c417d8812027c088834502f908b604f81110e41005600a882a83bb137442b41c78e460fa4279417d8e461e6c1f4827c82ef)))) (q (q (ReplayFast.packedGroup 6 0x6c022865300161a6c15981b7040204b437140238296001a00dc01b000e07fc37182c7015d006e029801b0ca6002c34d80090dc2009c00286e5000e097c01e8419083e11d423787a10dc607f437483290fad006e00286e500121b840db800700161a6c10082170dc60dc43744009800e002c34d86a9041a194c00e8073007a10641278008800f0014372801b04ba095437186e7000e07d43704007800e0014372801b0dd2002c34d80230ca60074006841b08220acc0db82210395008e00286e500360974371825500d9006e01186df01a2002c34d801b0ca600740398047029e1b6200dc21900161a6c375801b0dda000c01186df00ba016c0aa882501d21ad404886a901a2001c37486e7065a04a403481c50dc1016e01186df000e1ba406884a908961e4402d401b80461b7c0ac80d100161a6c00d8653003a01cc023c7430019006e02386e100461b7c0ac80070dd2006c068807b065a138a036c2010dcd011e01186df01a205640228653008e017603d805a808f001437280d102b21abc22580790db1011603987430159008e375802301d6000c136815d000a1ccc3f84023800e1ba4375800b0d36000c373832d0e661bb40118653003a15d41da86d88047001c37486e70dd60014372800b0d36008c37182130dc208c406e82310d6d008e00187330dda03ac00286e504ee05741c686d6800f1bac10186e3000a1b94005869b000e0c641618861008a1aa2003c20f0dc20014372832506661b9c061821b0ca50016002868d008e001a002c0cf000a1ae402386e700f608a413986eb004603ca022c73910b5008e02286e10046113c20e87bd0ca6021c22586eb049e1aa2023c21500450016011821500461b9c11386a904ae008c02380a1008a1b8400286530f7a1064220841d00ee000c40b86eb066a02ac07086b5029203542194047808a1b8402384190f7a0014329404785860114370802308ea110417486e305a203bc3754005808e008c0028057842e001a002c05d0082011437080230ca601ac00282d10dd603bc222809a800b194c16180450dc2002c34d86e3000a106423a84410f42015c2a786a880bb0114370802300161a6c354808f016a1bac02e806d0dc60784025406d83fa008a02ec0230d5202d4375800b0d36023c02286e10dce089c12b804b902e0b3c223847f0f4101161078023808a012c01181fb0dc1008e03686b500461bac005869b01221ba426f843b0882028a025c0230dd61ba4371804500161a6c03686b501220334025404580461bac10f865300ba0112011c77100461a34067c249048e0bba036c06d0dce1ba4011868d019e1bac13988050dc2002c34d86a9011e137c21d847510c61cec37140dd88e212241f940cf80da1b9c011868d0dd2002c34d832701761ae4069807b01e2113c22180a390ce1aa2036c02304861a32011c6e900161a6c01180a30d7201b406780070dd6037435a823d0dc20acc3548839064a0eaa06ec0a30d72001c06e86e8814703d432986e90e761b8c16a841f08de106c208841908ea087c05186eb00161a6c003823d0f661b8416182b3036a1e840f582eb039e099415340f58432001a067c21f01461ba403680d30652001c078820d089e1b8423c82bb019d028e329806b008b1ba4372800b0d36194c00e80f50dce0c9c12c803d0aea106420f842108ea11bc2358281045e044c0518044822711d412c83270dca09c413a86e30dda0b1c0f68365078e0bb41d283ff0376133c18140a38dd203d437383270ca60964005869b003a00f4210846b014503d6005869b0ca6007407a803d083211d411e86e9008b011437040f58be208fa022c2bb044a1b8a004c1f50dc5001e02282130dce1b843db865300161a6c01180f50dd2001c15880a1010e1c34213847108f2108c11b81b505d202c40e6800907d6044c0b787628143002c34d808f0d51001e3868427087e01c40118055000e028207ac70d084e10fc03882b309be001c02a40ef80161a6c16184810d510376005869b01ba194c0398127047a1b8206ec00b0d521a6c048820d0dc2137c21d844110e6033e10086e280f301e407740cd85761d1c26f40c38f7a1e1413340bd83fe1b9a056c0210019020e1068652810308243744069819e056c165803b0895006e10686e680171d84005801b0d1a0864022c7750ca5006e005801b04d2093406182ee80371b9400586a9042a07fc10c86e90dc6194c165806910c21a3423d8445017a020a005c6a90dce006c374800b0dc2011437182cb0426020432940458016064a01dc4750882079c00380ac8017002c35c876b00161ae437381410ca5002e354800b01ea194a005c0cf0dce006c374807b0042002a00dc6e70006006c092820f0dc200ec35c87b70d1a02f435a80cd01b9006e37381630dc208440fb86e70ca601dc37180bf0d1a006c16a84190836109402287db045e1b94354824f10da1baa0b1c1410ed6194a0a0c0bf0f6e1a3206ec0dd0ca502063c38081088a1ae404980b90d6904963ad865281eb000c3ad40dd80421d9a04cc7bd046206dc406841a8107024c35a407f859601a63ce82d480bb01d436c405b84321b9a02cc5f1081e050404c4055846e0602023c02b0d19000e02a868d00fe194c36c80030dd6011c35c80830dce01a402c81250dad0166069832b04b2016422880f480ab) (q (ReplayFast.packedGroup 6 0x16cc1ef83e1071608541ef83e307a61eac2e685c70566007428440038006185c018c03907c20f8c20580150f8a078c125803080070f841ef86050b2e0e2c0ff83610c32014c099800280a7181403a87af0c3e099436d40518042007c2f0404b8b321b6c3104049834e11ca016c3e107be0f8c1578115034e15a2015c02b0059011e0e38186803715ec00d8548808b002c226403b82be20a41d8400b8076002c3f781090805010e13d808a80770074201403785f60012018c77b028d002e00583e3006e207c1fc82a106a9002e1f183f905420b8c01b800b021621a4018838a806f076440f403185420fe43fe82f1089100be3bc81b08023031c386400587060012004c0fd063d0016002818f005e0b0c004802b008a0b2410983890432081c1c3803106d205b401b803b05c2140c008850480770fbc359869703461c4405484fb059a0b3c19783bb094612940b3806f09a2105c1db836306f500de01b80110a3e09fc27b40378872148a004c387005e0114002818f05920e2401880090a42004608a83eb05860da4008882f02da047c27a8507095612c4256848d094e131c3b1827d058a0cc2004c581031e00bc1648045000a0e2401885230012045428284f908720b840e486630eea08ea018c5570a2e1454008c3eb05360b0c08a836902da1d8a004c045000a0b2401782c3031e00242ab829b06d2145428b83ef1021002601782c300120b240228389000a00c428587e1002100c6017818f059201141c48065025607fc1164005800a00dc15480a5001206a440582a30172124a002c383000a00dc40582a9014a12dc0c78031021d00de0c7800900760e0c01b403b8426011c002c00506b60c2a002c111005e0b0c18682ad008a0b241ef80150092202c154822b05320a9406c84dd01f203fc00287a909a608641038383035e017c0bc83dd00ae08e401d825b0e16098438c403b80760164025802500a210ac37b403b8e2e1a640288708800b0b24115880b03de0a64022802f0586063c1c1804303ca00ec0ff81f304a6014c230828b07d61d14002835680a70aa400482ad00a6016c02a86650de604cc37f405580a201c438681a90172015421180d7036e12a437e814d0de1016e347864502661a4a029c6610dde04cc37c405180e203b402a81b70d7d010e1c1880b05520a9407c8299005e0b0c02280510632014c02b8239056e010c02cc6b105961c12021c06f004a010c21584270d7a196420e80ac80af011401782c3031e11841458745062613aa029c2c30632196c02582b680a3202c1ed88010011012e34582cb0d2901260048015061a0f7c01c811b01fe04040818405012e137441d4047805e07e41164045861203dc19f808d052606840d7403b87061eea01bc71b020e062a017c383005e1492018c26f035d00be1c48527070e0e24018802f0a4100c60c7853306c2063c1a188210956128401880370a56001400d40318686208425684c70742063c1ef83b70e4a0afa017c11f02da0fb41a18115104212ac2598465091a115c0c1818506d609f409b80db02b20e8c0b487f4804700ac2698146802f20743ec400980120e9c2924009802e063c1d38008802f063c2794011864a005440e852105c20ab4161818f07be0e0c202802300220aac017401187be08bc32d80110cce005c0de80310d31008e14d82ad05860da43a28524803b10c401d801d04a20b7c0118117023205f200ec431003a148401dc42f0fde038a013c69100fa01bc321402383be013200ec1d903b5006e1a387e480170a840eb4009823e0584001400786de1e4c1df40058a6e0e8429a40038006064c00486e900161a6c0038653003a000c00286e50566026405e40098406000a003c20700071b8c354800700060b2c374802b00ae1a32001c6a9000a1b94371886100161a6c0478005000611ec22288170126212437586b50dbe1ccc0cb87f0800f1aa437180050dca002c34d8653003a001c01d8860800f194c00486a90dc60b0c16782cb0dd61ba400386b9066a0394005869b003a001437286e304ba006c3738077007a1064210847508d621bc14183a1108a1bb200dc0070d720cd4398400980161a6c354808f000a1b94371825d000e1ae400486e700361b8411a868d0046194c02586eb01ca0cdc01382c30d99009e01387a1007711ec23f8445084201442a7402380161a6c04780050dca097400386b90176085c35a86e901aa0b2c26f803b0875006e35480090dce1b8c00d868d01060014372820900fe1ba200dc6a900121b9c00286e50dc6097400386b900161a6c05d86b501aa1b641068653003a01d404082cb007a00ec20c4009800a1b9400386b9046608c434686e10176030435a800900fa1b62004c0d50dc6001c35c80050dca002422180c902920bfc37580e50d4209ec37681510db1002606a800b0d361b8c2a782cb0dd2084402c4007800e0024373832b00f60014372825f00161a6c00d86e300461b8401381b70462030c140865309120814238885d0dd1008e024801b8012001c37380d3000a1b940dc801b0dc2083c37482c7078e11ec22887908037001437281b9000e0024373832b00f6097c11882810912008c23c83c68013001c06980050dca002c34d80090dc2009c00d8045042e07f432986e300e600f420e80c8808b1ba400286e500121b84003825f01a6) (ReplayFast.packedGroup 6 0x6b2006c00d042a000c0068291001200041e783d308690036001840b077e0e0400640018006102c1c081ff077e0004006c7af0021000600081af03fe000c20583bf070205cc0044001801a00040d48596801b0f3c1ea818d07be067a000c1ff040600040e9861100060e042058063026617f2000c001001a0b0c06280030702102c1f0801300c6005400c803502e900660278224802b16dc09985b480270004001840b077e0e0401d81428003003416181f9002a0d640098489083a00f4001800100510056001840b0efe0efa009c00306b20ecc00a801300060ecc30786370c19000606283e10032000401081750c1218b42fa862b0b8e16e405f8255029a20642eb40158c1204cc2fa4013826617e431b85fa801b000c20583bf07c2009c3e38015001d002600482150012000c146829100260f841e783df07c60f4c00e82d7005e00c402480470702082c0168039001a182430581c9058e154a006c075026600342fb85f50be6053c00f400d821a003436485e10bbe007c2f140398c2617ac09985ff021a0032018c00900060ef431e801d0c6a00bc3138611002601d400183b30c7e0e0408e83670bfa043400681d2805f00240018289052a068200ec1ff0011004e0048003079e0f4c00e85a305b2004a00ec00900060f7c1f1819d001207f440d4017842a168a009c3df07c60a4404e400980120f3c1e982dc8013005c00485cd003a0d640018017076610341ef83e305fa0c9419e85c30b82172c2e7825903520a142e28485029e004a00ec58b002f0f3c1e982dd0006102c1df839f002e044400e802f07be0f842b4840b071e0f0c09c8145009e088a017c3e10ad60e7c071800b081612bc26c401d8006102c1df83e1002e005401387af003a169430981330bfd0076167801c804f09e43b6401d8c16167409985f6802f000c1c0840b001e004608681428013103416f8339079e0f7c1f183d305b20272001c017005e0024001840b001e0514013801d0b4216442cb8593029a01f41b083df032205fc07d845508a611fc22e816b076a169c1ba8010803b102c1f08145002a04cc2fd836107c20f7c1f180310bea1ef420c842108ea11ac05885f706ea07c410186010bfa0ed4265834f003a157c2c184910add00c61f083e30061009e00b840b07c20024007843701f2051400a800307c6165430185ef06b2009c3048031809e0912013c02102a600f420c84590275005e001801701fe04fc3e28039004e183c2ca85ad0f6e1822013c01701fe1f1401c813f0012000c01381330bf616ac3db85f4804f000c00b813f004e03fc3e28039003200bc1ef85a10b0e166c3868237085a0254235859d09960dd42d340178012003a008c59d10de02c4413400f801e0044028858e802304d41f8400f8b2a003c2ed400987c20f7c004838a801b0f8420580fd086d00261bc801106c2000c1f083df07a600242d083770b4e0ed400b800d041e163c2d181150b061eac00e40178b420ed40a8859d00fa166c058841308f90026008800307c2005c31983770c7204d430c85e3001a00243bb86290b5e188c2e4823701b60c7200bc37700220d8400183e1002e00c401f8631016211dc212870d026a16c400485ec807f095c001835900220d8401f86db0c2d00fe1ef819104ae062401f86db0b8d00fe12b804b076a054406d811d063a0dcc1bd84c50c5e08bc0d988410c5500c61ac83df0c7618b40a8837b0c3606440c4862501b6172a00bc40b001a051c0a18033002e04d42f34017802e04d42f6401782a204d42f285dd098a029c2ef80db0b7d00461b080030816183c2ca837906ee01dc3058615002200c42d681430c0a029c30385c102b2036c1bd84c5002e1822018c60f00ee00442058041028d00461f083df001a1eb40048609003200442d6401780661832006c0390f59000e10a8003079e0f7c1e9800d04d609b414382d7002e007422f802d0bd5005e018800d04da0f3c1e9828704d60b5c01f80030381003600181d30062000c006801700a2176a00bc135001f04c42f7400d8006003c018805303fe082c0148055020a1d4402b800d083211d42ea80730c32185c36d81eb05760994161861d002e187a006c00d0ba604d42e8405781121fda02ac40b0285014e1b0802e8063000c2c7859507e2000c007840b0b2e029c0a1400f842a00bc1b0800303fe003c2ed858f0bc6082c01485e1036a00c420c847503d209942f6837700a304cc2ec40318196176a00fc0df04c6105415d400f83fe00bc1b083cf07a6014400f85950b321674105859b036a04bc2c883770b4e09940f48479001e169416b80df005a0c9418b400f8b2a0f4c018800f0b1a0cdc3d5802c80630344394858c803f07fc00f81350c15007e105802f00a2007c09a8608803f007c1b081b5026a181c09885ef06ee185413281e908fe108400685d300a600c405f85b70622031419b82c70c25014e0ac837b01b61702028c5a3026a1842021c0c50b6d00fe1ef86110c26007422f403180ea01ac2d6402f87c20f7c1c5402980a2166c014858e800700c40014017881a059407584970085000e0ff800307c20f441e783df07c60f4c10a881d07160d8400b87ab03221f640bf803f00a600bc0d7837d034a0dba029c3cf07aa06a409187a4807f16ec029803f0b79014e01f869f0c79005e1f083e3002e))) (q (ReplayFast.packedGroup 4 0x156a006c1570a79002e0008011001e002c26b84bb093605c43e8883105720dfc09e80b3016e013408c81c30e3e0032009c37f001d00461c2800f8a42038c001809f0016135c25681110fcd00362be801a80030004184849480031da40df80370ec2000c0bb8001013e003c136800c800303dc1848000801f06fc2a88037061203dc3b4876102ee0d440018585053e074415a8562801b0a4c033819080130bd4002400180020772003c2f90009000e39280018002000c042840b0045000e1f18001081a00aa000c00d0002000c1e7840b07a6001c1df821505b5001e004800700060e040b9400787aa001c0cd400d80220024001840b077e0e04030836e800f0024001840b01d2001c007800d0486003400780330012000410e82f30755003e004800d04e6000c14783aa801b003400780030026005c00480e9001a0f8409f8175006a006414882150d9a0b0c00a81330bfa03142da40198012000c20583bf04f61e2200bc01300060e04004840b002e082c00c83be802f00342cf859b002e003a00cc27b0e91005e00180010b3a16541f083df027e161c0ba806f004a1efc11a8035084e02542c484710b421adc00b401580861842009c00307020024009817307aa0662009c00901d2000c20583bf05221c9c004401180060a44004826d07aa) (q (ReplayFast.packedGroup 2 0xee4009800f057201340888001070a0034005804509b212d441e8011002a0b9c14b817b053a0f3429140158af215f40ab852e8023004424f857a8023011426c841700220b9c02284db094e136420b83310a95004624c82bd05810036000804509b2105c25a85570016003c1c284670a5a0ae4006812102ae) (ReplayFast.packedGroup 1 0x400284070006000400485128007000400583830006001c28584fd0a4a039c1c38520801706c407b851c800f001c000c529001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13626 : (runProg 6 (evenMask 217) (s13626,get4 s13626 0) p13626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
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
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h63 h64 h75 h76 h84 h88 h90 h100 h109 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u20 := (R (R (R (R (R Z4767 u12 12) u63 63) u76 76) u84 84) u127 127)
  have u26 := (R (R (R (R (R Z4798 u12 12) u63 63) u76 76) u90 90) u127 127)
  have u45 := (R (R (R (R (R Z4882 u12 12) u63 63) u76 76) u109 109) u127 127)
  have u53 := (R (R (R (R (R Z4900 u12 12) u63 63) u76 76) u117 117) u127 127)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u78 := (R (R (R (R (R Z4750 u12 12) u14 14) u63 63) u76 76) u127 127)
  have u86 := (R (R (R (R (R Z4783 u12 12) u22 22) u63 63) u76 76) u127 127)
  have u93 := (R (R (R (R (R Z4825 u12 12) u29 29) u63 63) u76 76) u127 127)
  have u96 := (R (R (R (R (R Z4837 u12 12) u32 32) u63 63) u76 76) u127 127)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s13626 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u100 Z1851 100),(R (R (R Z3094 u28 28) u58 58) u64 64),Z6446⟩,⟨(R u71 Z362 71),(R Z2052 u36 36),Z3675,Z6895⟩,⟨(R u65 Z845 65),(R (R (R u45 Z2318 45) u46 46) u61 61),(R (R Z4861 u12 12) u76 76),(R Z7727 u88 88)⟩,⟨Z1358,(R u116 (R u100 Z2698 100) 116),(R (R Z5856 u63 63) u127 127),Z1358⟩⟩,⟨⟨(R u1 Z39 1),(R u53 Z1874 53),Z3359,Z6570⟩,⟨(R (R Z462 u12 12) u14 14),(R u121 Z2112 121),Z3756,(R Z7185 u75 75)⟩,⟨(R Z943 u3 3),(R Z2452 u127 127),(R (R (R (R Z4893 u12 12) u63 63) u76 76) u127 127),(R Z943 u3 3)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R u53 Z2826 53),Z6010,(R u96 (R u93 Z1581 93) 96)⟩⟩,⟨⟨Z247,Z1953,Z3422,Z6713⟩,⟨(R u78 Z693 78),Z2188,Z3821,Z7476⟩,⟨(R u86 Z1121 86),Z2507,Z5718,(R u86 Z1121 86)⟩,⟨(R u65 Z1695 65),(R u57 Z2939 57),(R (R Z6190 u75 75) u88 88),(R u65 Z1695 65)⟩⟩,⟨⟨(R u71 Z330 71),(R u7 Z1993 7),Z3564,Z6860⟩,⟨(R u71 Z733 71),Z2243,Z3875,(R Z7589 u28 28)⟩,⟨(R u71 Z1172 71),Z2613,(R (R Z5787 u63 63) u127 127),(R u71 Z1172 71)⟩,⟨Z1758,(R u126 (R u121 Z2996 121) 126),Z6370,Z1758⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u100 Z1855 100),(R Z3120 u128 128),(R Z6502 u88 88)⟩,⟨(R u71 Z369 71),(R u100 Z2062 100),Z3691,Z6900⟩,⟨(R u65 Z853 65),(R u126 (R u78 Z2390 78) 126),(R (R Z4866 u12 12) u76 76),Z7812⟩,⟨Z1372,(R u116 (R u100 Z2709 100) 116),Z5958,Z1372⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1921 u69 69) u109 109) u117 117),Z3376,Z6602⟩,⟨Z512,(R u121 Z2125 121),Z3763,(R (R Z7217 u28 28) u75 75)⟩,⟨(R (R Z967 u67 67) u84 84),Z2461,(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127),(R (R Z967 u67 67) u84 84)⟩,⟨(R u96 Z1638 96),(R (R Z2872 u117 117) u127 127),Z6030,(R u96 Z1638 96)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u14 14) u22 22),Z1960,Z3443,(R Z6751 u75 75)⟩,⟨(R (R u78 Z704 78) u94 94),Z2196,Z3829,(R Z7501 u88 88)⟩,⟨Z1129,(R u121 Z2535 121),(R (R Z5737 u63 63) u127 127),Z1129⟩,⟨Z1729,(R u57 Z2946 57),(R Z6206 u75 75),Z1729⟩⟩,⟨⟨Z334,(R u71 Z2007 71),Z3611,Z6880⟩,⟨(R u71 Z746 71),(R (R Z2264 u12 12) u36 36),(R (R Z4804 u12 12) u76 76),(R Z7593 u28 28)⟩,⟨(R u20 Z1201 20),(R Z2634 u52 52),Z5805,(R u20 Z1201 20)⟩,⟨(R (R Z1788 u3 3) u36 36),(R u57 Z3022 57),Z6386,(R (R Z1788 u3 3) u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u100 Z1859 100),Z3317,(R Z6518 u88 88)⟩,⟨(R u1 Z392 1),(R u100 Z2073 100),Z3712,(R Z6987 u88 88)⟩,⟨Z864,Z2401,(R (R Z4874 u12 12) u76 76),Z7823⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R u53 Z2741 53) u54 54) u61 61),Z5978,(R (R (R Z1444 u76 76) u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z67 65),Z1925,Z3384,Z6626⟩,⟨(R Z519 u3 3),Z2145,Z3782,(R Z7269 u75 75)⟩,⟨(R u20 Z973 20),(R (R Z2480 u46 46) u64 64),(R (R Z5493 u63 63) u127 127),(R u20 Z973 20)⟩,⟨(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128),(R (R Z2877 u117 117) u127 127),Z6098,(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z1976,Z3472,Z6802⟩,⟨(R u7 Z713 7),Z2220,Z3835,(R Z7515 u88 88)⟩,⟨(R u7 Z1139 7),(R u121 Z2548 121),Z5759,(R u7 Z1139 7)⟩,⟨(R u100 Z1740 100),(R u121 Z2951 121),Z6294,(R u100 Z1740 100)⟩⟩,⟨⟨(R u7 Z338 7),(R u71 Z2016 71),Z3635,Z6887⟩,⟨(R (R Z780 u12 12) u14 14),Z2271,(R (R Z4810 u12 12) u76 76),Z7620⟩,⟨(R u121 (R u93 Z1274 93) 121),(R u116 Z2643 116),(R (R Z5815 u63 63) u127 127),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u100 Z1799 100),(R u121 Z3046 121),(R Z6410 u28 28),(R u100 Z1799 100)⟩⟩⟩,⟨⟨⟨Z35,(R u116 (R u100 Z1863 100) 116),Z3351,(R Z6542 u28 28)⟩,⟨(R u65 Z422 65),Z2083,Z3733,Z7031⟩,⟨(R u86 Z909 86),(R (R Z2448 u109 109) u127 127),(R (R Z4886 u12 12) u76 76),Z7847⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R u126 Z2815 126),Z5994,(R (R (R u93 Z1495 93) u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1945 u46 46) u54 54),Z3390,Z6650⟩,⟨(R u78 Z679 78),Z2171,Z3801,(R Z7413 u28 28)⟩,⟨Z1023,(R Z2501 u128 128),Z5708,Z1023⟩,⟨(R u1 Z1672 1),(R (R (R Z2900 u52 52) u54 54) u64 64),Z6138,(R u1 Z1672 1)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 Z1986 7),Z3517,Z6826⟩,⟨(R u7 Z720 7),(R Z2238 u75 75),Z3862,(R (R Z7578 u28 28) u88 88)⟩,⟨(R u7 Z1149 7),(R (R (R Z2586 u52 52) u54 54) u58 58),Z5777,(R u7 Z1149 7)⟩,⟨(R u100 Z1752 100),(R u121 Z2961 121),Z6350,(R u100 Z1752 100)⟩⟩,⟨⟨(R u7 Z342 7),(R u71 Z2022 71),Z3645,(R Z6891 u28 28)⟩,⟨Z811,(R u100 Z2282 100),(R (R Z4854 u12 12) u76 76),(R Z7709 u88 88)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R u116 Z2649 116),Z5844,(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R u121 Z3060 121),Z6426,(R u116 (R u100 Z1847 100) 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u116 (R u100 Z1852 100) 116),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6450 u88 88)⟩,⟨(R u71 Z364 71),(R Z2053 u36 36),Z3677,Z6896⟩,⟨(R u65 Z847 65),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R Z4862 u12 12) u76 76),(R Z7743 u28 28)⟩,⟨(R Z1363 u28 28),(R u116 (R u100 Z2700 100) 116),Z5860,(R Z1363 u28 28)⟩⟩,⟨⟨(R u1 Z40 1),(R u53 (R u45 Z1879 45) 53),Z3372,Z6574⟩,⟨(R u78 Z473 78),(R u121 Z2117 121),Z3759,(R Z7202 u75 75)⟩,⟨Z961,(R (R Z2453 u109 109) u127 127),(R (R Z4895 u12 12) u76 76),Z961⟩,⟨(R u96 (R u93 Z1582 93) 96),Z2831,Z6014,(R u96 (R u93 Z1582 93) 96)⟩⟩,⟨⟨(R (R (R Z268 u5 5) u14 14) u22 22),Z1954,Z3425,Z6726⟩,⟨(R u78 Z696 78),Z2189,Z3823,(R Z7491 u28 28)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u94 94),(R u57 Z2509 57),Z5723,(R (R (R u86 Z1124 86) u88 88) u94 94)⟩,⟨(R u65 Z1698 65),(R u57 Z2940 57),(R (R Z6194 u28 28) u75 75),(R u65 Z1698 65)⟩⟩,⟨⟨(R u71 Z331 71),(R u7 Z1995 7),Z3570,Z6874⟩,⟨(R u71 Z739 71),Z2245,Z3881,(R Z7590 u28 28)⟩,⟨(R u71 Z1174 71),Z2625,(R (R Z5788 u63 63) u127 127),(R u71 Z1174 71)⟩,⟨Z1763,(R u126 (R u121 Z2997 121) 126),Z6374,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u116 (R u100 Z1856 100) 116),(R u126 Z3204 126),(R Z6506 u88 88)⟩,⟨(R Z386 u88 88),(R u100 Z2067 100),Z3692,(R Z6914 u75 75)⟩,⟨(R u65 Z854 65),(R u126 Z2391 126),(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127),Z7818⟩,⟨Z1376,(R u116 (R Z2714 u84 84) 116),(R Z5962 u75 75),Z1376⟩⟩,⟨⟨(R u65 Z62 65),(R (R (R Z1922 u69 69) u109 109) u117 117),Z3378,Z6606⟩,⟨(R (R Z514 u3 3) u12 12),(R Z2131 u109 109),Z3775,(R (R Z7241 u75 75) u88 88)⟩,⟨(R (R Z968 u67 67) u84 84),Z2463,(R (R Z5463 u63 63) u127 127),(R (R Z968 u67 67) u84 84)⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),(R (R Z2873 u117 117) u127 127),Z6050,(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩⟩,⟨⟨(R u86 Z289 86),Z1963,Z3469,(R (R Z6753 u75 75) u88 88)⟩,⟨Z705,Z2198,Z3830,Z7503⟩,⟨(R u7 Z1132 7),(R u121 Z2541 121),(R (R Z5746 u63 63) u127 127),(R u7 Z1132 7)⟩,⟨(R Z1734 u36 36),(R u57 Z2947 57),(R Z6214 u75 75),(R Z1734 u36 36)⟩⟩,⟨⟨(R u7 Z335 7),(R u71 Z2010 71),Z3613,(R Z6884 u75 75)⟩,⟨(R u71 Z751 71),(R (R Z2266 u12 12) u36 36),(R (R Z4806 u12 12) u76 76),(R Z7594 u28 28)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z2635 u52 52),(R (R Z5806 u63 63) u127 127),(R (R Z1206 u22 22) u32 32)⟩,⟨(R (R Z1789 u3 3) u36 36),(R u57 Z3032 57),Z6390,(R (R Z1789 u3 3) u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u116 (R u100 Z1860 100) 116),Z3326,(R Z6522 u88 88)⟩,⟨(R u1 Z398 1),(R u100 Z2074 100),Z3713,(R Z6989 u88 88)⟩,⟨(R u26 Z873 26),(R u45 Z2402 45),(R (R (R (R Z4875 u12 12) u63 63) u76 76) u127 127),Z7834⟩,⟨(R u93 Z1484 93),(R (R (R u53 Z2743 53) u54 54) u61 61),Z5982,(R u93 Z1484 93)⟩⟩,⟨⟨(R u65 Z68 65),Z1928,Z3385,Z6634⟩,⟨Z599,Z2151,Z3783,(R Z7283 u75 75)⟩,⟨(R u20 Z976 20),Z2485,(R (R Z5498 u63 63) u127 127),(R u20 Z976 20)⟩,⟨Z1659,Z2878,(R Z6102 u75 75),Z1659⟩⟩,⟨⟨(R u7 Z305 7),Z1977,Z3501,(R Z6808 u28 28)⟩,⟨(R u7 Z714 7),Z2226,Z3854,(R Z7518 u88 88)⟩,⟨(R u7 Z1141 7),Z2560,(R (R Z5760 u63 63) u127 127),(R u7 Z1141 7)⟩,⟨(R u100 Z1741 100),(R u121 Z2952 121),(R Z6306 u88 88),(R u100 Z1741 100)⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z2018 71),Z3641,Z6888⟩,⟨(R (R Z782 u14 14) u32 32),(R u100 Z2273 100),(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127),Z7624⟩,⟨(R u121 Z1276 121),(R u116 Z2644 116),(R (R Z5816 u63 63) u127 127),(R u121 Z1276 121)⟩,⟨(R Z1817 u67 67),(R u121 Z3048 121),Z6414,(R Z1817 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u116 (R u100 Z1864 100) 116),Z3352,(R Z6550 u28 28)⟩,⟨(R u65 Z431 65),(R u57 Z2086 57),Z3735,(R Z7097 u28 28)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z2449 u109 109),(R (R Z4887 u12 12) u76 76),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R u126 (R u86 Z2816 86) 126),Z5998,(R (R (R u93 Z1496 93) u94 94) u125 125)⟩⟩,⟨⟨Z141,(R (R Z1950 u46 46) u54 54),Z3412,Z6686⟩,⟨(R u78 Z680 78),Z2183,Z3803,Z7418⟩,⟨(R (R (R Z1044 u5 5) u22 22) u29 29),(R Z2503 u128 128),Z5710,(R (R (R Z1044 u5 5) u22 22) u29 29)⟩,⟨(R u1 Z1674 1),(R (R (R Z2904 u52 52) u54 54) u64 64),Z6142,(R u1 Z1674 1)⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1987 7),Z3524,(R (R Z6829 u28 28) u88 88)⟩,⟨(R u7 Z722 7),(R Z2239 u75 75),Z3863,(R Z7581 u88 88)⟩,⟨(R u71 Z1167 71),(R u116 Z2599 116),Z5780,(R u71 Z1167 71)⟩,⟨(R u100 Z1753 100),(R u121 Z2963 121),(R Z6358 u88 88),(R u100 Z1753 100)⟩⟩,⟨⟨(R u7 Z343 7),(R u71 Z2023 71),Z3647,Z6892⟩,⟨(R u1 Z823 1),(R u100 Z2285 100),(R (R Z4856 u12 12) u76 76),(R Z7715 u88 88)⟩,⟨(R u30 (R u26 Z1294 26) 30),Z2658,(R (R Z5846 u63 63) u127 127),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R u100 Z1848 100),Z3071,Z6430,(R u100 Z1848 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u100 Z1853 100),(R u116 Z3106 116),(R (R Z6494 u28 28) u88 88)⟩,⟨(R u71 Z365 71),(R Z2055 u36 36),Z3689,Z6897⟩,⟨(R u65 Z849 65),(R u126 Z2386 126),(R (R Z4863 u12 12) u76 76),Z7800⟩,⟨(R Z1365 u28 28),(R u116 (R u100 Z2704 100) 116),(R (R Z5862 u63 63) u127 127),(R Z1365 u28 28)⟩⟩,⟨⟨(R u1 Z42 1),(R (R Z1919 u69 69) u109 109),Z3373,Z6582⟩,⟨(R u78 Z484 78),(R u121 Z2119 121),Z3761,(R (R Z7204 u75 75) u88 88)⟩,⟨(R (R Z964 u67 67) u84 84),Z2454,(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127),(R (R Z964 u67 67) u84 84)⟩,⟨(R u96 Z1585 96),Z2832,Z6018,(R u96 Z1585 96)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1957,Z3427,Z6728⟩,⟨(R (R u78 Z701 78) u94 94),Z2191,Z3824,Z7494⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R u57 (R u53 Z2512 53) 57),(R (R Z5724 u63 63) u127 127),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨(R u65 Z1703 65),(R u57 Z2941 57),(R Z6198 u75 75),(R u65 Z1703 65)⟩⟩,⟨⟨(R u71 Z332 71),(R u7 Z1996 7),Z3572,Z6875⟩,⟨(R u71 Z740 71),Z2248,(R (R Z4802 u12 12) u76 76),(R Z7591 u28 28)⟩,⟨(R u71 Z1175 71),Z2630,Z5796,(R u71 Z1175 71)⟩,⟨Z1765,(R u57 Z3020 57),Z6378,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u100 Z1857 100),(R u126 Z3205 126),(R Z6510 u88 88)⟩,⟨Z387,(R u100 Z2068 100),Z3696,(R Z6961 u28 28)⟩,⟨(R u65 Z856 65),(R u126 (R u78 Z2393 78) 126),(R (R Z4869 u12 12) u76 76),Z7820⟩,⟨(R Z1393 u75 75),(R u53 Z2735 53),Z5970,(R Z1393 u75 75)⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1923 u69 69) u109 109) u117 117),Z3380,Z6610⟩,⟨(R (R Z515 u3 3) u12 12),Z2136,Z3776,(R (R Z7245 u75 75) u88 88)⟩,⟨(R Z969 u67 67),Z2472,(R (R Z5472 u63 63) u127 127),(R Z969 u67 67)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),(R Z2874 u117 117),(R Z6058 u88 88),(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128)⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),Z1966,Z3470,(R Z6796 u28 28)⟩,⟨(R u7 Z707 7),Z2204,Z3831,(R (R Z7512 u28 28) u88 88)⟩,⟨(R u7 Z1135 7),(R u121 Z2542 121),(R (R Z5752 u63 63) u127 127),(R u7 Z1135 7)⟩,⟨(R Z1735 u36 36),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6218 u75 75),(R Z1735 u36 36)⟩⟩,⟨⟨(R u7 Z336 7),(R u71 Z2012 71),Z3620,Z6885⟩,⟨Z758,(R (R Z2267 u12 12) u36 36),(R (R Z4807 u12 12) u76 76),(R Z7596 u28 28)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z2637 u52 52),(R (R Z5810 u63 63) u127 127),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z1790 u3 3) u36 36),(R u57 Z3033 57),Z6398,(R (R Z1790 u3 3) u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u116 (R u100 Z1861 100) 116),Z3328,(R Z6530 u88 88)⟩,⟨(R u65 Z418 65),(R u100 Z2075 100),Z3725,Z7019⟩,⟨(R u26 (R u20 Z879 20) 26),Z2408,(R (R Z4883 u12 12) u76 76),Z7837⟩,⟨(R u93 Z1485 93),(R u126 Z2812 126),(R Z5986 u88 88),(R u93 Z1485 93)⟩⟩,⟨⟨(R u65 Z69 65),Z1931,Z3386,Z6638⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),(R (R Z2157 u46 46) u58 58),Z3784,(R Z7322 u28 28)⟩,⟨(R u20 Z982 20),Z2487,(R (R Z5502 u63 63) u127 127),(R u20 Z982 20)⟩,⟨(R u1 Z1663 1),Z2888,Z6118,(R u1 Z1663 1)⟩⟩,⟨⟨(R u7 Z306 7),(R u7 Z1981 7),Z3506,Z6811⟩,⟨(R u7 Z716 7),Z2232,Z3858,Z7563⟩,⟨(R u7 Z1143 7),(R (R (R Z2581 u52 52) u54 54) u58 58),Z5768,(R u7 Z1143 7)⟩,⟨(R u100 Z1749 100),(R u121 Z2953 121),(R Z6310 u28 28),(R u100 Z1749 100)⟩⟩,⟨⟨(R u7 Z340 7),(R u71 Z2019 71),Z3642,Z6889⟩,⟨(R (R Z783 u12 12) u32 32),(R u100 Z2276 100),(R (R Z4849 u12 12) u76 76),Z7627⟩,⟨(R u121 Z1277 121),(R u116 Z2645 116),Z5841,(R u121 Z1277 121)⟩,⟨(R u100 Z1845 100),(R u121 Z3058 121),Z6418,(R u100 Z1845 100)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u100 Z1866 100),Z3353,(R Z6558 u28 28)⟩,⟨(R Z436 u75 75),(R u57 (R u45 Z2089 45) 57),Z3738,Z7158⟩,⟨(R u20 Z924 20),(R (R Z2450 u109 109) u127 127),(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127),(R u20 Z924 20)⟩,⟨(R (R Z1574 u29 29) u32 32),(R u126 (R u86 Z2818 86) 126),Z6002,(R (R Z1574 u29 29) u32 32)⟩⟩,⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),Z1951,Z3413,Z6690⟩,⟨(R u78 Z683 78),Z2185,Z3806,Z7431⟩,⟨(R u93 (R u86 Z1054 86) 93),(R Z2504 u128 128),Z5712,(R u93 (R u86 Z1054 86) 93)⟩,⟨(R u65 Z1692 65),(R u116 Z2910 116),Z6158,(R u65 Z1692 65)⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1990 7),Z3547,(R Z6832 u88 88)⟩,⟨(R u7 Z723 7),(R Z2241 u75 75),Z3866,(R Z7584 u88 88)⟩,⟨(R u71 Z1169 71),(R u116 Z2602 116),(R (R Z5782 u63 63) u127 127),(R u71 Z1169 71)⟩,⟨(R u100 Z1754 100),(R (R u121 Z2964 121) u125 125),(R Z6362 u28 28),(R u100 Z1754 100)⟩⟩,⟨⟨(R u7 Z344 7),Z2030,Z3649,Z6893⟩,⟨(R u65 Z840 65),(R Z2291 u76 76),(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127),(R Z7720 u88 88)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z2665,(R (R Z5851 u63 63) u127 127),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u100 Z1849 100),(R (R (R Z3092 u52 52) u58 58) u64 64),Z6434,(R u100 Z1849 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u116 (R u100 Z1854 100) 116),(R u116 Z3117 116),(R Z6498 u88 88)⟩,⟨(R u71 Z367 71),(R u100 Z2061 100),Z3690,Z6898⟩,⟨(R u65 Z851 65),(R u126 Z2388 126),(R (R Z4865 u12 12) u76 76),Z7808⟩,⟨Z1369,(R u116 (R u100 Z2706 100) 116),Z5954,Z1369⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1920 u69 69) u117 117),Z3375,Z6586⟩,⟨(R (R Z490 u76 76) u90 90),(R u121 Z2123 121),Z3762,(R (R Z7216 u75 75) u88 88)⟩,⟨(R (R Z966 u67 67) u84 84),Z2459,(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127),(R (R Z966 u67 67) u84 84)⟩,⟨(R u93 Z1590 93),(R Z2850 u63 63),Z6026,(R u93 Z1590 93)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1959,Z3430,(R Z6750 u75 75)⟩,⟨(R (R u78 Z702 78) u94 94),Z2194,Z3827,Z7497⟩,⟨(R (R (R u86 Z1128 86) u88 88) u94 94),(R u57 (R u53 Z2518 53) 57),Z5736,(R (R (R u86 Z1128 86) u88 88) u94 94)⟩,⟨Z1712,(R u57 Z2945 57),(R Z6202 u75 75),Z1712⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u7 Z1997 7),Z3606,Z6878⟩,⟨(R u71 Z745 71),Z2254,(R (R Z4803 u12 12) u76 76),(R Z7592 u28 28)⟩,⟨(R u20 Z1189 20),Z2632,(R (R Z5801 u63 63) u127 127),(R u20 Z1189 20)⟩,⟨(R (R Z1787 u3 3) u36 36),(R u57 Z3021 57),Z6382,(R (R Z1787 u3 3) u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u116 (R u100 Z1858 100) 116),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z6514 u88 88)⟩,⟨(R u1 Z389 1),Z2070,Z3708,Z6968⟩,⟨Z859,(R u126 (R u78 Z2394 78) 126),(R (R Z4870 u12 12) u76 76),Z7822⟩,⟨(R u96 Z1427 96),(R (R (R u53 Z2740 53) u54 54) u61 61),Z5974,(R u96 Z1427 96)⟩⟩,⟨⟨(R u65 Z64 65),Z1924,Z3382,Z6618⟩,⟨(R (R Z518 u3 3) u12 12),Z2140,Z3780,(R Z7262 u75 75)⟩,⟨(R u20 Z971 20),(R (R Z2475 u46 46) u64 64),Z5491,(R u20 Z971 20)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128),(R Z2876 u127 127),Z6074,(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128)⟩⟩,⟨⟨(R u86 (R u78 Z293 78) 86),Z1975,Z3471,Z6799⟩,⟨(R u7 Z710 7),Z2207,Z3833,(R Z7513 u88 88)⟩,⟨(R u7 Z1137 7),(R u121 Z2547 121),Z5755,(R u7 Z1137 7)⟩,⟨(R Z1736 u36 36),(R u121 Z2949 121),(R Z6222 u75 75),(R Z1736 u36 36)⟩⟩,⟨⟨(R u7 Z337 7),(R u71 Z2013 71),Z3633,Z6886⟩,⟨(R (R (R Z779 u12 12) u14 14) u32 32),(R u100 Z2270 100),(R (R Z4808 u12 12) u76 76),Z7609⟩,⟨(R u57 (R u26 Z1244 26) 57),(R u116 Z2640 116),Z5814,(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z1791 u3 3),(R u57 Z3034 57),(R Z6406 u88 88),(R Z1791 u3 3)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u100 Z1862 100),Z3335,(R Z6538 u28 28)⟩,⟨(R u65 Z421 65),Z2080,Z3729,Z7027⟩,⟨(R u86 Z897 86),(R Z2426 u63 63),(R (R Z4884 u12 12) u76 76),Z7843⟩,⟨(R u93 Z1487 93),(R u126 (R u86 Z2813 86) 126),(R Z5990 u28 28),(R u93 Z1487 93)⟩⟩,⟨⟨(R u65 Z70 65),Z1937,Z3388,Z6642⟩,⟨(R u93 (R u78 Z631 78) 93),(R (R Z2159 u46 46) u58 58),Z3789,Z7367⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z2489,(R (R Z5507 u63 63) u127 127),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u1 Z1666 1),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6126 u88 88),(R u1 Z1666 1)⟩⟩,⟨⟨(R u7 Z315 7),(R u7 Z1984 7),Z3515,Z6814⟩,⟨(R u7 Z719 7),Z2236,Z3859,(R Z7568 u28 28)⟩,⟨(R u7 Z1146 7),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5773 u63 63) u127 127),(R u7 Z1146 7)⟩,⟨(R u100 Z1751 100),(R u121 Z2957 121),Z6318,(R u100 Z1751 100)⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z2021 71),Z3644,(R Z6890 u88 88)⟩,⟨(R u96 (R u78 Z800 78) 96),(R u100 Z2279 100),(R (R Z4853 u12 12) u76 76),Z7679⟩,⟨(R u121 (R u93 Z1279 93) 121),(R u116 Z2646 116),(R (R Z5842 u63 63) u127 127),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u100 Z1846 100),(R u121 Z3059 121),Z6422,(R u100 Z1846 100)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1871,Z3355,(R Z6566 u28 28)⟩,⟨Z440,(R u57 (R u45 Z2095 45) 57),Z3754,(R Z7179 u75 75)⟩,⟨(R u20 Z926 20),(R (R Z2451 u109 109) u127 127),(R (R Z4891 u12 12) u76 76),(R u20 Z926 20)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z2825,Z6006,(R u96 (R u93 Z1580 93) 96)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z1952,Z3415,Z6698⟩,⟨(R u78 Z689 78),Z2187,Z3818,Z7475⟩,⟨(R u86 Z1108 86),(R Z2506 u128 128),Z5715,(R u86 Z1108 86)⟩,⟨(R u65 Z1694 65),(R (R Z2928 u88 88) u128 128),(R Z6178 u75 75),(R u65 Z1694 65)⟩⟩,⟨⟨(R u71 Z322 71),(R u7 Z1992 7),Z3550,(R Z6835 u88 88)⟩,⟨(R u7 Z725 7),Z2242,Z3868,(R Z7588 u28 28)⟩,⟨(R u71 Z1171 71),Z2611,Z5786,(R u71 Z1171 71)⟩,⟨Z1755,(R u126 (R u121 Z2992 121) 126),Z6366,Z1755⟩⟩,⟨⟨(R u71 Z361 71),Z2044,Z3651,Z6894⟩,⟨(R u65 Z843 65),(R u45 Z2310 45),(R (R Z4859 u12 12) u76 76),(R Z7724 u88 88)⟩,⟨Z1341,(R u116 (R u100 Z2695 100) 116),(R (R Z5852 u63 63) u127 127),Z1341⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6438,(R u116 (R u100 Z1850 100) 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13626 ok13626)
