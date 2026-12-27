import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s19389 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035933474525855808) (lf 155653) (lf 155653)) (node (lf 1071961176731369638) (lf 1130522266879852612) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 190221619118106) (lf 126455917625355)) (node (node (lf 253969) (lf 15301853274) (lf 253969) (lf 253969)) (node (lf 12685058221) (lf 6125012663782550487052) (lf 12685058221) (lf 12685058221)) (lf 15906676909) (lf 126452293746699)) (node (node (lf 1269787) (lf 1130507969470382092) (lf 1269787) (lf 1269787)) (node (lf 98530627489893313900199942) (lf 101165405372442) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 210015244632126) (lf 116561655791688)) (node (node (lf 12148056197) (lf 1130496975964553252) (lf 12148056197) (lf 12148056197)) (node (lf 114912724082829) (lf 882809987549134910) (lf 114912724082829) (lf 114912724082829)) (lf 3277119) (lf 8486367065097252634678))) (node (node (node (lf 106663500726404) (lf 125357748207688) (lf 106663500726404) (lf 106663500726404)) (node (lf 12282405043) (lf 138002668781648) (lf 12282405043) (lf 12282405043)) (lf 105785658223678075989245982) (lf 7114014731)) (node (node (lf 10134659219) (lf 16644866154) (lf 10134659219) (lf 10134659219)) (node (lf 175926223028256) (lf 765688908775505932) (lf 175926223028256) (lf 175926223028256)) (lf 1974385) (lf 136353670201372)) (node (node (lf 1279039888305635340) (lf 1130507970007253012) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 57729796874311) (lf 101165808025632) (lf 57729796874311) (lf 57729796874311)) (lf 3482023) (lf 131955623886960)) (node (node (lf 11208532105) (lf 137999850127398) (lf 11208532105) (lf 11208532105)) (node (lf 6375989319) (lf 936856480941473860) (lf 6375989319) (lf 6375989319)) (lf 3178833) (lf 136351656689718))) (node (node (node (lf 11074183301) (lf 125359359688800) (lf 11074183301) (lf 11074183301)) (node (lf 105015642841239) (lf 693629116385280008) (lf 105015642841239) (lf 105015642841239)) (lf 15369789603) (lf 1008918473160097803)) (node (node (lf 14295408773) (lf 16845668388) (lf 14295408773) (lf 14295408773)) (node (lf 14161584323) (lf 7305631310497920057364) (lf 14161584323) (lf 14161584323)) (lf 2056439) (lf 918828887084318764)) (node (node (lf 2080595991) (lf 1130522263792844822) (lf 2080595991) (lf 2080595991)) (node (lf 119310502125765) (lf 7674701312056231444522) (lf 119310502125765) (lf 119310502125765)) (lf 3277079) (lf 1035951071677956192)) (node (node (lf 58827831861283) (lf 138001058758704) (lf 58827831861283) (lf 58827831861283)) (lf 131955422757064) (lf 3244399) (lf 15302557754))) (node (node (node (lf 352267) (lf 16643735638) (lf 352267) (lf 352267)) (node (lf 12953526453) (lf 882780300735184904) (lf 12953526453) (lf 12953526453)) (lf 1108016365720846534) (lf 126450683035659)) (node (node (lf 14563942551) (lf 1130500272620437512) (lf 14563942551) (lf 14563942551)) (node (lf 125908377215173) (lf 7969849206241004863510) (lf 125908377215173) (lf 125908377215173)) (lf 1153058410315055288) (lf 1035922479409578028)) (node (node (lf 1335331) (lf 137999044821018) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 108863999950918) (lf 58829979607107) (lf 58829979607107)) (lf 3244331) (lf 918834384642457654)) (node (node (lf 6936768500368374268044) (lf 138003206307928) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1777753) (lf 3539327) (lf 1080990361923141690)))) (node (node (node (node (lf 286731) (lf 105561572851776) (lf 286731) (lf 286731)) (node (lf 62125695672337) (lf 1130514570432561222) (lf 62125695672337) (lf 62125695672337)) (lf 15101304989) (lf 12080627723)) (node (node (lf 2214731789) (lf 131948912394330) (lf 2214731789) (lf 2214731789)) (node (lf 1564735) (lf 7305604284502109274124) (lf 1564735) (lf 1564735)) (lf 62129856929895) (lf 8486276978811053899804)) (node (node (lf 85232590831888008332066826) (lf 1130517865075179532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 127007083520195) (lf 7674728324857902694426) (lf 127007083520195) (lf 127007083520195)) (lf 17249018049) (lf 109963243241544)) (node (node (lf 8412526040113556504708) (lf 1130514568150859812) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886822541) (lf 891817186803892286) (lf 130305886822541) (lf 130305886822541)) (lf 3547567) (lf 918834387998048310))) (node (node (node (lf 2483101701) (lf 1035937873914544200) (lf 2483101701) (lf 2483101701)) (node (lf 819754100241744018) (lf 15972810846) (lf 819754100241744018) (lf 819754100241744018)) (lf 123709890961617) (lf 116561117970443)) (node (node (lf 14161207443) (lf 136354877751398) (lf 14161207443) (lf 14161207443)) (node (lf 7121298999747529801888) (lf 909828289194442764) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 62129454063665) (lf 136354743943196)) (node (node (lf 86322065875085) (lf 1130534358286712852) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259986953) (lf 855785095410728998) (lf 57729259986953) (lf 57729259986953)) (lf 3293449) (lf 123157382692950)) (node (node (lf 12416589989) (lf 138001058709546) (lf 12416589989) (lf 12416589989)) (node (lf 53331750395977) (lf 7969930297422576746566) (lf 53331750395977) (lf 53331750395977)) (lf 3490139) (lf 105559156588602))) (node (node (node (lf 188423) (lf 16644866260) (lf 188423) (lf 188423)) (node (lf 9076626847213796245654) (lf 936849886690279432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 129757741859012) (lf 112158642372619)) (node (node (lf 117110136348821) (lf 16845881406) (lf 117110136348821) (lf 117110136348821)) (node (lf 15235342531) (lf 855785094202769428) (lf 15235342531) (lf 15235342531)) (lf 2056419) (lf 94566456180780)) (node (node (lf 6375596055) (lf 1130491477735243802) (lf 6375596055) (lf 6375596055)) (node (lf 114912455598217) (lf 882809992917844030) (lf 114912455598217) (lf 114912455598217)) (lf 3391773) (lf 123157382938720)) (node (node (lf 10994736881380117200906) (lf 1130514568956166192) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 14295916691) (lf 3482023) (lf 6040502330))) (node (node (node (lf 80999653353768227677749252) (lf 136354475016278) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1581241) (lf 7674755336560062316552) (lf 1581241) (lf 1581241)) (lf 1108016365720617126) (lf 8456454155)) (node (node (lf 14563942549) (lf 1130517864806744072) (lf 14563942549) (lf 14563942549)) (node (lf 117111747289221) (lf 972859989864153110) (lf 117111747289221) (lf 117111747289221)) (lf 2056429) (lf 94566456573996)) (node (node (lf 11208532131) (lf 1130494776672829472) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 111063023206474) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3178801) (lf 1008906378532044854)) (node (node (lf 8707709974640019669132) (lf 1130512370872401982) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 136903762026697) (lf 98967589584907) (lf 131949851967546)))) (node (node (node (node (lf 548899) (lf 136353670561864) (lf 548899) (lf 548899)) (node (lf 1369155863667154960) (lf 1130534361642156102) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 53332690034775) (lf 100064014286859)) (node (node (lf 5435957257) (lf 136354744500320) (lf 5435957257) (lf 5435957257)) (node (lf 69823216705591) (lf 8781343810401557757964) (lf 69823216705591) (lf 69823216705591)) (lf 69826438324327) (lf 918820090991296540)) (node (node (lf 1278107) (lf 1130534357749841932) (lf 1278107) (lf 1278107)) (node (lf 15436677319) (lf 1071941381092261914) (lf 15436677319) (lf 15436677319)) (lf 1157561459784024256) (lf 1080976072835465292)) (node (node (lf 1324114369164140550) (lf 1130500274633703462) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 8707854109071898083468) (lf 8781623061066245931070) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3293511) (lf 100064014549046))) (node (node (node (lf 2483200005) (lf 125358554316876) (lf 2483200005) (lf 2483200005)) (node (lf 846777897163571348) (lf 5460866824533992112136) (lf 846777897163571348) (lf 846777897163571348)) (lf 141302345375905) (lf 1035933474257109003)) (node (node (lf 12147925139) (lf 136354877915238) (lf 12147925139) (lf 12147925139)) (node (lf 9445602264933327044768) (lf 1071957875780075532) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 141303419363537) (lf 136349911695388)) (node (node (lf 8117414157133615939732) (lf 1130494776001740822) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57730333745221) (lf 8781505954281794551846) (lf 57730333745221) (lf 57730333745221)) (lf 3162383) (lf 16644472918)) (node (node (lf 828759099600830600) (lf 1130512369530224682) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 101553310987325458780586000) (lf 108858631241798) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3408225) (lf 105560230330426))) (node (node (node (lf 1188959098322862084) (lf 131955623329898) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416639157) (lf 7305766411889671651336) (lf 12416639157) (lf 12416639157)) (lf 129757741613220) (lf 16644734987)) (node (node (lf 10256777031044682629126) (lf 1130480481410842632) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1613893) (lf 828750302432985110) (lf 1613893) (lf 1613893)) (lf 1859763) (lf 125358554054700)) (node (node (lf 53330676293661) (lf 1130496975293464602) (lf 53330676293661) (lf 53330676293661)) (node (lf 972888033719779464) (lf 972881985465417790) (lf 972888033719779464) (lf 972888033719779464)) (lf 3244321) (lf 1080990366486626406)) (node (node (lf 26941055131661) (lf 138000521297968) (lf 26941055131661) (lf 26941055131661)) (lf 990910679573217428) (lf 3187075) (lf 7114276922))) (node (node (node (lf 112711552966797) (lf 16643866710) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638576050203) (lf 936823496263729160) (lf 34638576050203) (lf 34638576050203)) (lf 199018987479114) (lf 123153758814219)) (node (node (lf 14563942537) (lf 84671790792716) (lf 14563942537) (lf 14563942537)) (node (lf 7822338331541218279556) (lf 7969714100451206758426) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2105565) (lf 12080463930)) (node (node (lf 11476983971) (lf 1130507970812559392) (lf 11476983971) (lf 11476983971)) (node (lf 13691871426) (lf 1071971072872398928) (lf 13691871426) (lf 13691871426)) (lf 3424567) (lf 136351656132662)) (node (node (lf 1564849) (lf 1130517868430622782) (lf 1564849) (lf 1564849)) (lf 15101272265) (lf 109963242962955) (lf 116561118478400)))) (node (node (node (node (lf 1597573) (lf 109959619199048) (lf 1597573) (lf 1597573)) (node (lf 1974449) (lf 1130534361910591562) (lf 1974449) (lf 1974449)) (lf 69825364451415) (lf 5771837451)) (node (node (lf 1204243) (lf 1080987064327864416) (lf 1204243) (lf 1204243)) (node (lf 12886466742) (lf 828755799320117260) (lf 12886466742) (lf 12886466742)) (lf 13503584177088541573198) (lf 900805693153017884)) (node (node (lf 18143888236565) (lf 1130494775867523092) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933166964805) (lf 909828290536620064) (lf 48933166964805) (lf 48933166964805)) (lf 3252619) (lf 123159530864736)) (node (node (lf 1892519) (lf 1130511269750145062) (lf 1892519) (lf 1892519)) (node (lf 7449747535) (lf 891820485338775620) (lf 7449747535) (lf 7449747535)) (lf 3375437) (lf 8855473083357955145782))) (node (node (node (lf 13221568645) (lf 1117015866581188684) (lf 13221568645) (lf 13221568645)) (node (lf 1499191) (lf 5903624711100845686792) (lf 1499191) (lf 1499191)) (lf 1153045214430625952) (lf 105561572507659)) (node (node (lf 117110136283283) (lf 136355549003888) (lf 117110136283283) (lf 117110136283283)) (node (lf 5033730115) (lf 828747003763834900) (lf 5033730115) (lf 5033730115)) (lf 1085498367919390896) (lf 136351522848812)) (node (node (lf 2214846491) (lf 1130507970141470742) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852041) (lf 1071947978162028582) (lf 48933703852041) (lf 48933703852041)) (lf 3293455) (lf 131953475846234)) (node (node (lf 101166882275464) (lf 138000118562858) (lf 101166882275464) (lf 101166882275464)) (node (lf 132506252353741) (lf 972891875701358672) (lf 132506252353741) (lf 132506252353741)) (lf 3391851) (lf 109959619084346))) (node (node (node (lf 1122437) (lf 131955623444592) (lf 1122437) (lf 1122437)) (node (lf 1515703) (lf 7453367386077380771848) (lf 1515703) (lf 1515703)) (lf 57731273252903) (lf 7114244107)) (node (node (lf 10134659209) (lf 1130491476527284232) (lf 10134659209) (lf 10134659209)) (node (lf 125907840311491) (lf 101165136855062) (lf 125907840311491) (lf 125907840311491)) (lf 16712130743) (lf 94566456442924)) (node (node (lf 15100813469) (lf 1130511268944838682) (lf 15100813469) (lf 15100813469)) (node (lf 50033081294923) (lf 936856486981271620) (lf 50033081294923) (lf 50033081294923)) (lf 3260711) (lf 12080627818)) (node (node (lf 97318390292645) (lf 138001998348358) (lf 97318390292645) (lf 97318390292645)) (lf 52232775721031) (lf 3408255) (lf 15301689402))) (node (node (node (lf 112161730035853) (lf 1035951066443415642) (lf 112161730035853) (lf 112161730035853)) (node (lf 172627285327898) (lf 7305577262904345001996) (lf 172627285327898) (lf 172627285327898)) (lf 16175177957) (lf 15301853195)) (node (node (lf 972878685320429716) (lf 1130494775330652172) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1630279) (lf 747682206847385626) (lf 1630279) (lf 1630279)) (lf 1810621) (lf 1008911881727639616)) (node (node (lf 15369281699) (lf 137999447474208) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921869) (lf 130854232637534) (lf 44535388921869) (lf 44535388921869)) (lf 3506491) (lf 864791189785149494)) (node (node (lf 1958059) (lf 130854635290686) (lf 1958059) (lf 1958059)) (lf 52232909840411) (lf 12080332811) (lf 105561572720704))))) (node (node (node (node (node (lf 286725) (lf 8855473088855513284672) (lf 286725) (lf 286725)) (node (lf 1450033) (lf 138001863393348) (lf 1450033) (lf 1450033)) (lf 1558297154224209946) (lf 12080463883)) (node (node (lf 647185) (lf 126450951569498) (lf 647185) (lf 647185)) (node (lf 12685058205) (lf 6272586616372495335436) (lf 12685058205) (lf 12685058205)) (lf 15906480301) (lf 131948912394247)) (node (node (lf 50031738724379) (lf 1130512367516958732) (lf 50031738724379) (lf 50031738724379)) (node (lf 98531217785703672605851654) (lf 7305766421785276301338) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 210015244501054) (lf 1008916279774150728)) (node (node (lf 15369412773) (lf 1130500274499485732) (lf 15369412773) (lf 15369412773)) (node (lf 112713566560397) (lf 7674737351848366751806) (lf 112713566560397) (lf 112713566560397)) (lf 3375425) (lf 864791191127326774))) (node (node (node (lf 1089541) (lf 136354744303688) (lf 1089541) (lf 1089541)) (node (lf 12148170915) (lf 1130534362313244752) (lf 12148170915) (lf 12148170915)) (lf 53332690018385) (lf 131948912001035)) (node (node (lf 10403094675) (lf 136355549839472) (lf 10403094675) (lf 10403094675)) (node (lf 175926222913568) (lf 8781415867995595816972) (lf 175926222913568) (lf 175926222913568)) (lf 62129856913489) (lf 1035913683048022044)) (node (node (lf 1279038238836817932) (lf 1130514567077117972) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120453641) (lf 1071957877122252832) (lf 44535120453641) (lf 44535120453641)) (lf 3178761) (lf 16644735156)) (node (node (lf 12416589991) (lf 137999850209318) (lf 12416589991) (lf 12416589991)) (node (lf 7449731143) (lf 936856481612562500) (lf 7449731143) (lf 7449731143)) (lf 3359067) (lf 918839882200645690))) (node (node (node (lf 13221666949) (lf 136354475966560) (lf 13221666949) (lf 13221666949)) (node (lf 7010591510958326464662) (lf 855785093397463048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15504007363) (lf 1035940071326973963)) (node (node (lf 14295670933) (lf 16845684774) (lf 14295670933) (lf 14295670933)) (node (lf 15235326147) (lf 7969714097152671875092) (lf 15235326147) (lf 15235326147)) (lf 2023651) (lf 94564040261676)) (node (node (lf 4228112411) (lf 137998776385558) (lf 4228112411) (lf 4228112411)) (node (lf 119311039013063) (lf 891813893100847152) (lf 119311039013063) (lf 119311039013063)) (lf 3293463) (lf 123157382774880)) (node (node (lf 10994520700901422022666) (lf 1130507971886301232) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 131956429430988) (lf 3285391) (lf 14227947578))) (node (node (node (lf 614411) (lf 125359358738518) (lf 614411) (lf 614411)) (node (lf 1515701) (lf 7674737322161552801800) (lf 1515701) (lf 1515701)) (lf 1108016365720846502) (lf 7114276871)) (node (node (lf 12416376969) (lf 138001058430984) (lf 12416376969) (lf 12416376969)) (node (lf 117111478853765) (lf 855766398881218582) (lf 117111478853765) (lf 117111478853765)) (lf 136905708208312) (lf 8855473077860397006892)) (node (node (lf 2617548835) (lf 137999044902938) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 108864000032838) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3309867) (lf 116560446832694)) (node (node (lf 8707709976289488486564) (lf 16845832286) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 53332287348809) (lf 98966515712011) (lf 126452293746746)))) (node (node (node (node (lf 548875) (lf 1080969472141819968) (lf 548875) (lf 548875)) (node (lf 62126769446929) (lf 1130517868967493702) (lf 62126769446929) (lf 62126769446929)) (lf 14832804045) (lf 100059450884107)) (node (node (lf 3288473613) (lf 8456585306) (lf 3288473613) (lf 3288473613)) (node (lf 35738356244535) (lf 7674539165976971395084) (lf 35738356244535) (lf 35738356244535)) (lf 69826572574827) (lf 1116987276057215004)) (node (node (lf 85232590957989897477251082) (lf 9396011020) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13423403202) (lf 882790196339834906) (lf 13423403202) (lf 13423403202)) (lf 17248952545) (lf 1080973873812209736)) (node (node (lf 1368103) (lf 137999715909668) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132676) (lf 8781541996272953114686) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3162439) (lf 116560447389750))) (node (node (node (lf 4630585349) (lf 1080973869248757832) (lf 4630585349) (lf 4630585349)) (node (lf 99517816152213) (lf 138004682096734) (lf 99517816152213) (lf 99517816152213)) (lf 123709890896033) (lf 105558888153099)) (node (node (lf 12013756563) (lf 126452293779558) (lf 12013756563) (lf 12013756563)) (node (lf 9445602264933595545776) (lf 936849886958714892) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1657386792662138960) (lf 1035913683316555804)) (node (node (lf 103914386186381) (lf 1130488178931875862) (lf 103914386186381) (lf 103914386186381)) (node (lf 48933703852101) (lf 1071957877524906022) (lf 48933703852101) (lf 48933703852101)) (lf 3178765) (lf 126455917625430)) (node (node (lf 11879620745) (lf 104465013653546) (lf 11879620745) (lf 11879620745)) (node (lf 62127843418185) (lf 936857581124190278) (lf 62127843418185) (lf 62127843418185)) (lf 3539291) (lf 1008911876090232890))) (node (node (node (lf 319495) (lf 126458065141862) (lf 319495) (lf 319495)) (node (lf 9076653869361651826838) (lf 101164197412872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 129757741858980) (lf 14227816459)) (node (node (lf 117110136283269) (lf 16845979722) (lf 117110136283269) (lf 117110136283269)) (node (lf 14161633475) (lf 891813891221798932) (lf 14161633475) (lf 14161633475)) (lf 2056403) (lf 864785693569187884)) (node (node (lf 6375858207) (lf 1130493676758532122) (lf 6375858207) (lf 6375858207)) (node (lf 119311039013001) (lf 891817192172601406) (lf 119311039013001) (lf 119311039013001)) (lf 3490077) (lf 15302295658)) (node (node (lf 11544125602) (lf 1130517867491098672) (lf 11544125602) (lf 11544125602)) (lf 119311307530437) (lf 3539313) (lf 8456421434))) (node (node (node (lf 81000833945388945089052676) (lf 123153758814294) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16711688377) (lf 909801898499457032) (lf 16711688377) (lf 16711688377)) (lf 9076870067985174806694) (lf 1035951066443415563)) (node (node (lf 14563844233) (lf 137997836861448) (lf 14563844233) (lf 14563844233)) (node (lf 125907840311429) (lf 8781623039076013375510) (lf 125907840311429) (lf 125907840311429)) (lf 2056413) (lf 1008906384169500726)) (node (node (lf 11476967587) (lf 1130496975696117792) (lf 11476967587) (lf 11476967587)) (node (lf 13691871426) (lf 972891881070067792) (lf 13691871426) (lf 13691871426)) (lf 3211569) (lf 125356539854902)) (node (node (lf 8707709976289488437388) (lf 111063425695806) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14564368585) (lf 94561892663303) (lf 16644030522)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109957203279944) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450157) (lf 1130517869235929162) (lf 1450157) (lf 1450157)) (lf 69825498701915) (lf 105557411708939)) (node (node (lf 3288604689) (lf 125359358984288) (lf 3288604689) (lf 3288604689)) (node (lf 69823216705567) (lf 828750301761896460) (lf 69823216705567) (lf 69823216705567)) (lf 69826438324303) (lf 85767947239452)) (node (node (lf 10470252690) (lf 1130485979774369812) (lf 10470252690) (lf 10470252690)) (node (lf 15436669122) (lf 828755800662294560) (lf 15436669122) (lf 15436669122)) (lf 3187075) (lf 136353133527116)) (node (node (lf 10847144912192639614982) (lf 12349390886) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436465227) (lf 1071961172301643838) (lf 5436465227) (lf 5436465227)) (lf 3342663) (lf 100064014581814))) (node (node (node (lf 9463472261) (lf 136353670594636) (lf 9463472261) (lf 9463472261)) (node (lf 828761849185206420) (lf 5682227753418909384712) (lf 828761849185206420) (lf 828761849185206420)) (lf 1153045214430691536) (lf 105560230330375)) (node (node (lf 14295408787) (lf 136355548889194) (lf 14295408787) (lf 14295408787)) (node (lf 9445602263833815416992) (lf 7453340366678639755276) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 141303419363505) (lf 85770363551772)) (node (node (lf 8117414157133615939724) (lf 1130496975025029142) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48933166948361) (lf 7969885243834116915238) (lf 48933166948361) (lf 48933166948361)) (lf 3211535) (lf 123157382692954)) (node (node (lf 101166882275492) (lf 1130514568553513002) (lf 101166882275492) (lf 101166882275492)) (node (lf 101553901283135817486237712) (lf 1071965570348073030) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3490145) (lf 136352327270458))) (node (node (node (lf 9740205138888510980100) (lf 16644735082) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416639157) (lf 7674701293364533772296) (lf 12416639157) (lf 12416639157)) (lf 1892455) (lf 14228111371)) (node (node (lf 84023517546408279781031942) (lf 1130484879457419272) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 117111478853827) (lf 7305658333195195957270) (lf 117111478853827) (lf 117111478853827)) (lf 1728691) (lf 136353670332460)) (node (node (lf 10625612834976808796176) (lf 1130500273828397082) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 972891882211819656) (lf 104465953439806) (lf 972891882211819656) (lf 972891882211819656)) (lf 3162407) (lf 136354878357606)) (node (node (lf 24741897609229) (lf 1130534360165761072) (lf 24741897609229) (lf 24741897609229)) (lf 972894631594852500) (lf 3219847) (lf 131948912263226))) (node (node (node (lf 94568470126724) (lf 131949851967574) (lf 94568470126724) (lf 94568470126724)) (node (lf 172627486793770) (lf 972852293282758664) (lf 172627486793770) (lf 172627486793770)) (lf 1630363545428901930) (lf 126459138850827)) (node (node (lf 14564139169) (lf 1130488178260787212) (lf 14564139169) (lf 14564139169)) (node (lf 8412634141899923931268) (lf 6494001596149522546714) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2105533) (lf 16644472890)) (node (node (lf 15235113123) (lf 1130512368859136032) (lf 15235113123) (lf 15235113123)) (node (lf 1663170) (lf 118759604600920) (lf 1663170) (lf 1663170)) (lf 3359035) (lf 100064014319670)) (node (node (lf 1958065) (lf 12751454270) (lf 1958065) (lf 1958065)) (lf 16711950553) (lf 112162266251275) (lf 105561572687936)))) (node (node (node (node (lf 1335443) (lf 1008916274136957000) (lf 1335443) (lf 1335443)) (node (lf 12953460909) (lf 1130522267685158992) (lf 12953460909) (lf 12953460909)) (lf 69825364451407) (lf 6040272907)) (node (node (lf 1543675923) (lf 136354475262048) (lf 1543675923) (lf 1543675923)) (node (lf 1581121) (lf 7010528436916257636364) (lf 1581121) (lf 1581121)) (lf 13503584177088541540430) (lf 900805695837372444)) (node (node (lf 18143888236557) (lf 1130496974890811412) (lf 18143888236557) (lf 18143888236557)) (node (lf 57729259987013) (lf 936849888300892192) (lf 57729259987013) (lf 57729259987013)) (lf 3293443) (lf 15302557876)) (node (node (lf 15503646887) (lf 1130512369261789222) (lf 15503646887) (lf 15503646887)) (node (lf 5302214727) (lf 7674755369545411149892) (lf 5302214727) (lf 5302214727)) (lf 3457357) (lf 1035927978309894198))) (node (node (node (lf 10000375941) (lf 136354744336460) (lf 10000375941) (lf 10000375941)) (node (lf 34638307581975) (lf 5903651732698609958920) (lf 34638307581975) (lf 34638307581975)) (lf 1153045214162190496) (lf 1035937872303685643)) (node (node (lf 12147990677) (lf 16845438984) (lf 12147990677) (lf 12147990677)) (node (lf 5033746499) (lf 7305604288900155785236) (lf 5033746499) (lf 5033746499)) (lf 9445818464107209818288) (lf 819749697295401004)) (node (node (lf 2214846487) (lf 1130511268676403222) (lf 2214846487) (lf 2214846487)) (node (lf 57729796874249) (lf 909828291207708714) (lf 57729796874249) (lf 57729796874249)) (lf 3326223) (lf 16644472922)) (node (node (lf 101166882259080) (lf 138000118644778) (lf 101166882259080) (lf 101166882259080)) (node (lf 132506252353737) (lf 114356189380688) (lf 132506252353737) (lf 132506252353737)) (lf 3457387) (lf 112156226453562))) (node (node (node (lf 1646729) (lf 15301558358) (lf 1646729) (lf 1646729)) (node (lf 16711622839) (lf 7674728314962298044424) (lf 16711622839) (lf 16711622839)) (lf 61029808136231) (lf 131948912230411)) (node (node (lf 14563860629) (lf 1130493675550572552) (lf 14563860629) (lf 14563860629)) (node (lf 125908377182403) (lf 101165136936982) (lf 125908377182403) (lf 125908377182403)) (lf 16577781943) (lf 8486511174787770613804)) (node (node (lf 123708011454621) (lf 1130512368456482842) (lf 123708011454621) (lf 123708011454621)) (node (lf 58829979623499) (lf 107764488405060) (lf 58829979623499) (lf 58829979623499)) (lf 3309863) (lf 136355549446256)) (node (node (lf 95119232770189) (lf 138002266783818) (lf 95119232770189) (lf 95119232770189)) (lf 52232775720983) (lf 3441023) (lf 16644866106))) (node (node (node (lf 918828892453707908) (lf 123152416637018) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953559221) (lf 7969660049559096819724) (lf 12953559221) (lf 12953559221)) (lf 16175177933) (lf 126450951569419)) (node (node (lf 972878684649324680) (lf 1130496974353940492) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 47834058006599) (lf 891813891624452122) (lf 47834058006599) (lf 47834058006599)) (lf 1153058959399813308) (lf 105565196730432)) (node (node (lf 125905692565667) (lf 137999447556128) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495239061920104460) (lf 130854232637544) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3522875) (lf 864791190053584950)) (node (node (lf 1564839) (lf 1130534361105285182) (lf 1564839) (lf 1564839)) (lf 190221820584010) (lf 123157382692871) (lf 1008911878103760960))))) (node (node (node (node (node (lf 548869) (lf 1035933475868033088) (lf 548869) (lf 548869)) (node (lf 35737416605713) (lf 138001863475268) (lf 35737416605713) (lf 35737416605713)) (lf 15101305045) (lf 131953475846155)) (node (node (lf 9961593097067841011718) (lf 1080990361923141722) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 12684992669) (lf 828747003226963980) (lf 12684992669) (lf 12684992669)) (lf 1080994217999302828) (lf 8456585227)) (node (node (lf 50031738740763) (lf 111060070252556) (lf 50031738740763) (lf 50031738740763)) (node (lf 98531217821735768226848774) (lf 7453340374375221149722) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 17249018097) (lf 125357748813896)) (node (node (lf 15369281669) (lf 138001058660388) (lf 15369281669) (lf 15369281669)) (node (lf 130305886871693) (lf 7969885257028256448574) (lf 130305886871693) (lf 130305886871693)) (lf 3440961) (lf 1116998272918487094))) (node (node (node (lf 872488965) (lf 1035937872572366920) (lf 872488965) (lf 872488965)) (node (lf 12148170899) (lf 1130534362850115672) (lf 12148170899) (lf 12148170899)) (lf 53332689952801) (lf 8456192011)) (node (node (lf 10403111059) (lf 16644866174) (lf 10403111059) (lf 10403111059)) (node (lf 106115691389089) (lf 828759097855049740) (lf 106115691389089) (lf 106115691389089)) (lf 62129856913457) (lf 85769021243420)) (node (node (lf 88521223397525) (lf 1130517865612050452) (lf 88521223397525) (lf 88521223397525)) (node (lf 57730333745223) (lf 936849888569327652) (lf 57730333745223) (lf 57730333745223)) (lf 3227913) (lf 14228553854)) (node (node (lf 11879637129) (lf 1130534359494672422) (lf 11879637129) (lf 11879637129)) (node (lf 7449862223) (lf 972885278631592004) (lf 7449862223) (lf 7449862223)) (lf 3391835) (lf 116561117970490))) (node (node (node (lf 13221798021) (lf 15302557802) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651925158) (lf 882806691161735176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15504007331) (lf 112157300195339)) (node (node (lf 99516339626117) (lf 16845717546) (lf 99516339626117) (lf 99516339626117)) (node (lf 13624729795) (lf 828755799856988180) (lf 13624729795) (lf 13624729795)) (lf 2023635) (lf 1035922479140782124)) (node (node (lf 6375596059) (lf 137998776467478) (lf 6375596059) (lf 6375596059)) (node (lf 114912455614601) (lf 909828291610361904) (lf 114912455614601) (lf 114912455614601)) (lf 3195163) (lf 1080987067951743072)) (node (node (lf 10994736873683535806474) (lf 1130511270421233712) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 131956429430984) (lf 3309935) (lf 16644735034))) (node (node (node (lf 1155085) (lf 1035951066443415638) (lf 1155085) (lf 1155085)) (node (lf 16711622837) (lf 7969885227341442498568) (lf 16711622837) (lf 16711622837)) (lf 1071983720075411622) (lf 7114276875)) (node (node (lf 14563860617) (lf 1130507969201946632) (lf 14563860617) (lf 14563860617)) (node (lf 125907571875973) (lf 891795196571336726) (lf 125907571875973) (lf 125907571875973)) (lf 140754200232120) (lf 1117019162968637484)) (node (node (lf 2885984291) (lf 1130534358689366042) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 1071965575314260038) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3457325) (lf 100061329965110)) (node (node (lf 8707655931444491223180) (lf 15973417070) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 136904298930389) (lf 1035913683047514123) (lf 131948912394298)))) (node (node (node (node (lf 286739) (lf 136352327778368) (lf 286739) (lf 286739)) (node (lf 1369129474381414416) (lf 138001997611078) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 14832803997) (lf 864791188308672523)) (node (node (lf 2214731785) (lf 131949851967578) (lf 2214731785) (lf 2214731785)) (node (lf 69823350956091) (lf 7969687071156861091852) (lf 69823350956091) (lf 69823350956091)) (lf 69826572574823) (lf 98966516351004)) (node (node (lf 85232590957989897410068490) (lf 137998105296908) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 126457260597442) (lf 891797394923503642) (lf 126457260597442) (lf 126457260597442)) (lf 17248952513) (lf 136352865091656)) (node (node (lf 1324087979878400006) (lf 1130534359360454692) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 8707854109071898132620) (lf 936853183077679166) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3227975) (lf 1008906378532274230))) (node (node (node (lf 1409392645) (lf 109959619362888) (lf 1409392645) (lf 1409392645)) (node (lf 103915996881045) (lf 15972810856) (lf 103915996881045) (lf 103915996881045)) (lf 141302345441489) (lf 105559156588555)) (node (node (lf 7748434236364146507923) (lf 1117024664419172454) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9445602264933595545760) (lf 101164465766412) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1657386792661942320) (lf 8855473069064303984668)) (node (node (lf 121506572230797) (lf 1130491477466808342) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729796874309) (lf 7305766428382346068006) (lf 57729796874309) (lf 57729796874309)) (lf 3195149) (lf 12080463958)) (node (node (lf 12416491657) (lf 1130507971483648042) (lf 12416491657) (lf 12416491657)) (node (lf 62128917192781) (lf 972886378143219782) (lf 62128917192781) (lf 62128917192781)) (lf 3277151) (lf 125357210992698))) (node (node (node (lf 581639) (lf 1080990368634110054) (lf 581639) (lf 581639)) (node (lf 9076653868811560468630) (lf 1071957875511640072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 125909249589412) (lf 126458065109003)) (node (node (lf 7822230220957683957892) (lf 2056286) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15235375299) (lf 909828289731313684) (lf 15235375299) (lf 15235375299)) (lf 2056371) (lf 918828888023990316)) (node (node (lf 1318945) (lf 1130494776270176282) (lf 1318945) (lf 1318945)) (node (lf 972891882211819716) (lf 909831590682116158) (lf 972891882211819716) (lf 972891882211819716)) (lf 3522845) (lf 16644866228)) (node (node (lf 1417261) (lf 1130522265537675312) (lf 1417261) (lf 1417261)) (lf 119311307415701) (lf 3252619) (lf 123151745499194))) (node (node (node (lf 81000834017446539126980612) (lf 15301853270) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16711688377) (lf 7969930263337716285448) (lf 16711688377) (lf 16711688377)) (lf 62129454243913) (lf 123152416636939)) (node (node (lf 14564139157) (lf 1130534357481406472) (lf 14564139157) (lf 14564139157)) (node (lf 125908377182341) (lf 828750302701420570) (lf 125908377182341) (lf 125908377182341)) (lf 2056381) (lf 100067638591542)) (node (node (lf 12013838499) (lf 1130500274231050272) (lf 12013838499) (lf 12013838499)) (node (lf 13691871426) (lf 114361558089808) (lf 13691871426) (lf 13691871426)) (lf 3309873) (lf 1035927976698921014)) (node (node (lf 1450155) (lf 1130514569895690302) (lf 1450155) (lf 1450155)) (lf 16711885013) (lf 94566456066059) (lf 8265060184905422045248)))) (node (node (node (node (lf 1204357) (lf 1008916274136924232) (lf 1204357) (lf 1204357)) (node (lf 16174686381) (lf 138002266046538) (lf 16174686381) (lf 16174686381)) (lf 69825498701911) (lf 112155286781963)) (node (node (lf 5436088337) (lf 8855473106447699329120) (lf 5436088337) (lf 5436088337)) (node (lf 11732417495893935570974) (lf 7305631306099873546252) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 69826438291535) (lf 136349911302172)) (node (node (lf 1269906) (lf 1130488178797658132) (lf 1269906) (lf 1269906)) (node (lf 1646665) (lf 7305703374689027883040) (lf 1646665) (lf 1646665)) (lf 3195139) (lf 14228553814)) (node (node (lf 12282290339) (lf 138001058676774) (lf 12282290339) (lf 12282290339)) (node (lf 5436465223) (lf 7674737355146901635140) (lf 5436465223) (lf 5436465223)) (lf 3195211) (lf 1008906380545622070))) (node (node (node (lf 10000343173) (lf 136353132757068) (lf 10000343173) (lf 10000343173)) (node (lf 846776247694688404) (lf 5903588682303826657288) (lf 846776247694688404) (lf 846776247694688404)) (lf 1013430876934635680) (lf 105560230330379)) (node (node (lf 99516339626131) (lf 131949851967594) (lf 99516339626131) (lf 99516339626131)) (node (lf 1597507) (lf 7674701295563557027852) (lf 1597507) (lf 1597507)) (lf 1153054011731837136) (lf 1080949680932519964)) (node (node (lf 8117414155484147122316) (lf 1130500273559961622) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259970569) (lf 891803991993270310) (lf 57729259970569) (lf 57729259970569)) (lf 3244303) (lf 15302295642)) (node (node (lf 96768164659336) (lf 1130517867088445482) (lf 96768164659336) (lf 96768164659336)) (node (lf 101553901350691461298454544) (lf 936859780147445834) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3514795) (lf 105561572507706))) (node (node (node (lf 9740205138888510980100) (lf 14228111466) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 136901614297269) (lf 8781505937789120135176) (lf 136901614297269) (lf 136901614297269)) (lf 61029942616135) (lf 123151745466379)) (node (node (lf 12282159251) (lf 1130485978969063432) (lf 12282159251) (lf 12282159251)) (node (lf 125907571876035) (lf 891813891356016662) (lf 125907571876035) (lf 125907571876035)) (lf 1126035161941164210) (lf 94566456410156)) (node (node (lf 10625756967207516225552) (lf 138001058578458) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 972891882211803272) (lf 104465953521726) (lf 972891882211803272) (lf 972891882211803272)) (lf 3211559) (lf 131953475846250)) (node (node (lf 26941055082509) (lf 12752191550) (lf 26941055082509) (lf 26941055082509)) (lf 990909030104334484) (lf 3416479) (lf 8456454202))) (node (node (node (lf 112160656171140) (lf 16644030550) (lf 112160656171140) (lf 112160656171140)) (node (lf 172627486793754) (lf 74773770780680) (lf 172627486793754) (lf 172627486793754)) (lf 199018785882154) (lf 15301689355)) (node (node (lf 828750302433935496) (lf 1130491476795719692) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 8412670170696942895236) (lf 7010510430214329516058) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1941725) (lf 116561118920768)) (node (node (lf 8338730055520019054755) (lf 1130514567882424352) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 118759604682840) (lf 1679437) (lf 1679437)) (lf 3391803) (lf 7527136373262611120182)) (node (node (lf 1400999) (lf 138001460740158) (lf 1400999) (lf 1400999)) (lf 16711885001) (lf 14228553739) (lf 1008911876090445888)))) (node (node (node (node (lf 1597587) (lf 109959619231816) (lf 1597587) (lf 1597587)) (node (lf 16174686381) (lf 13959413840) (lf 16174686381) (lf 16174686381)) (lf 69825364451359) (lf 126450682773515)) (node (node (lf 1812111379) (lf 126459138883686) (lf 1812111379) (lf 1812111379)) (node (lf 35738356162593) (lf 7305676342096147333132) (lf 35738356162593) (lf 35738356162593)) (lf 13503584176538450182222) (lf 1117004868243521564)) (node (node (lf 15944730714125) (lf 1130500273425743892) (lf 15944730714125) (lf 15944730714125)) (node (lf 40136939708425) (lf 972878685319921696) (lf 40136939708425) (lf 40136939708425)) (lf 3318163) (lf 126458065748070)) (node (node (lf 11879637157) (lf 1130514568285077542) (lf 11879637157) (lf 11879637157)) (node (lf 6375989323) (lf 909834883848290372) (lf 6375989323) (lf 6375989323)) (lf 3490125) (lf 100064014712886))) (node (node (node (lf 11074117765) (lf 16644735062) (lf 11074117765) (lf 11074117765)) (node (lf 170428463505446) (lf 7231817306008113594376) (lf 170428463505446) (lf 170428463505446)) (lf 15504023779) (lf 112155958018059)) (node (node (lf 14295474325) (lf 16845471756) (lf 14295474325) (lf 14295474325)) (node (lf 13356277955) (lf 7969687075554907602964) (lf 13356277955) (lf 13356277955)) (lf 1153054011731607728) (lf 819749698637578284)) (node (node (lf 4228128799) (lf 1130512368188047382) (lf 4228128799) (lf 4228128799)) (node (lf 57730333745161) (lf 936849888971980842) (lf 57730333745161) (lf 57730333745161)) (lf 3162391) (lf 12080627802)) (node (node (lf 1400875) (lf 130853293113386) (lf 1400875) (lf 1400875)) (node (lf 1080987069898653896) (lf 130849266532446) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 3506539) (lf 112157300195386))) (node (node (node (lf 106507) (lf 126450683035734) (lf 106507) (lf 106507)) (node (lf 16711622839) (lf 7969876220142187741192) (lf 16711622839) (lf 16711622839)) (lf 127008828350631) (lf 8456421387)) (node (node (lf 10805764233) (lf 1130494775062216712) (lf 10805764233) (lf 10805764233)) (node (lf 117111747322053) (lf 1071957876451164182) (lf 117111747322053) (lf 117111747322053)) (lf 140754200477912) (lf 125355869159468)) (node (node (lf 15101075617) (lf 1130514567479771162) (lf 15101075617) (lf 15101075617)) (node (lf 58829174300739) (lf 936857586492899398) (lf 58829174300739) (lf 58829174300739)) (lf 3162411) (lf 16644472958)) (node (node (lf 130303739125901) (lf 138002669437008) (lf 130303739125901) (lf 130303739125901)) (lf 48934106488855) (lf 3473791) (lf 15301853242))) (node (node (node (lf 139275) (lf 136354475016282) (lf 139275) (lf 139275)) (node (lf 12953559213) (lf 6272568601973985820684) (lf 12953559213) (lf 12953559213)) (lf 16175177901) (lf 1080990361923141643)) (node (node (lf 972878685320429704) (lf 1130500272888872972) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 56630687899719) (lf 909828290133966874) (lf 56630687899719) (lf 56630687899719)) (lf 69826438225983) (lf 136352328220736)) (node (node (lf 12148121765) (lf 1130534359092019232) (lf 12148121765) (lf 12148121765)) (node (lf 1495237412451287052) (lf 7305793463174249873470) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3211583) (lf 8265006136212335362102)) (node (node (lf 1958055) (lf 1130512371275055172) (lf 1958055) (lf 1958055)) (lf 190221820583962) (lf 123157382692875) (lf 136354744238144))))) (node (node (node (node (node (lf 286727) (lf 1080969471202246720) (lf 286727) (lf 286727)) (node (lf 62126769446957) (lf 1130534361507938372) (lf 62126769446957) (lf 62126769446957)) (lf 15101305037) (lf 16644472843)) (node (node (lf 1140957193) (lf 126452293746778) (lf 1140957193) (lf 1140957193)) (node (lf 864795044384964764) (lf 7010456379322219577356) (lf 864795044384964764) (lf 864795044384964764)) (lf 1957999) (lf 131949851967499)) (node (node (lf 85231410240267290920763402) (lf 1130514566540247052) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98531217821735768159698950) (lf 8781505947684724785178) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 17249018081) (lf 1035937877538422856)) (node (node (lf 125905692565637) (lf 1130507971080994852) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724033677) (lf 891817186132803646) (lf 114912724033677) (lf 114912724033677)) (lf 3522881) (lf 918834385582129206))) (node (node (node (lf 1409359877) (lf 8855473093253559795784) (lf 1409359877) (lf 1409359877)) (node (lf 12282388627) (lf 16845176926) (lf 12282388627) (lf 12282388627)) (lf 1585320401457315920) (lf 918839882200645643)) (node (node (lf 12013723795) (lf 1080990361923174502) (lf 12013723795) (lf 12013723795)) (node (lf 106115288670369) (lf 891813890684928012) (lf 106115288670369) (lf 106115288670369)) (lf 62129856716849) (lf 136349911564316)) (node (node (lf 88521223397517) (lf 137998642167828) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933166964745) (lf 7674701308757696561188) (lf 48933166964745) (lf 48933166964745)) (lf 3260681) (lf 12080332886)) (node (node (lf 12416508041) (lf 1130500274902138922) (lf 12416508041) (lf 12416508041)) (node (lf 1712209) (lf 107759119614020) (lf 1712209) (lf 1712209)) (lf 3473755) (lf 105558888153146))) (node (node (node (lf 73735) (lf 131956697890928) (lf 73735) (lf 73735)) (node (lf 9076653869361651925142) (lf 891813890416492552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 125909316706469) (lf 1080976068271767563)) (node (node (lf 117108525670533) (lf 16845766704) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161600707) (lf 828759098391920660) (lf 14161600707) (lf 14161600707)) (lf 2023603) (lf 94565114003500)) (node (node (lf 4228112407) (lf 1130534358420930582) (lf 4228112407) (lf 4228112407)) (node (lf 119311039013061) (lf 936849889374634032) (lf 119311039013061) (lf 119311039013061)) (lf 3375389) (lf 136354475704416)) (node (node (lf 10994736881380184383498) (lf 1130512369932877872) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 14295916739) (lf 3457393) (lf 14228111418))) (node (node (node (lf 42334217805837) (lf 1080987063388209238) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622837) (lf 891787499989942280) (lf 16711622837) (lf 16711622837)) (lf 1108012517094375590) (lf 131948912263179)) (node (node (lf 10805747849) (lf 1130514566271811592) (lf 10805747849) (lf 10805747849)) (node (lf 125908377247941) (lf 8781541974282720559126) (lf 125908377247941) (lf 125908377247941)) (lf 2105595) (lf 1035922480751755308)) (node (node (lf 2886000675) (lf 1130493677161185312) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 936859785516154954) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3506477) (lf 100061598400566)) (node (node (lf 8707709976289488486540) (lf 1130511271360757822) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 15101272277) (lf 85770362912779) (lf 8456585274)))) (node (node (node (node (lf 548883) (lf 125358554284104) (lf 548883) (lf 548883)) (node (lf 1369155862660481040) (lf 138001997692998) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 14832738461) (lf 1035927976698888203)) (node (node (lf 3288473609) (lf 16644030554) (lf 3288473609) (lf 3288473609)) (node (lf 69823350956087) (lf 693631314737446924) (lf 69823350956087) (lf 69823350956087)) (lf 69826572574799) (lf 136351522717724)) (node (node (lf 10470252690) (lf 137998105378828) (lf 10470252690) (lf 10470252690)) (node (lf 126457260597442) (lf 936833391868379162) (lf 126457260597442) (lf 126457260597442)) (lf 17248821441) (lf 1008918478797406284)) (node (node (lf 1324114368157466630) (lf 1130496976098770982) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8707854107422429315212) (lf 972881979425620030) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3260743) (lf 136351656362038))) (node (node (node (lf 2483134469) (lf 1080973870188331080) (lf 2483134469) (lf 2483134469)) (node (lf 846777897163571364) (lf 138004682096744) (lf 846777897163571364) (lf 846777897163571364)) (lf 123709622460577) (lf 1008911876090232843)) (node (node (lf 1220629) (lf 1080990362862747750) (lf 1220629) (lf 1220629)) (node (lf 9445602264933595480224) (lf 101164465848332) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 132507192107185) (lf 1035913684658733084)) (node (node (lf 88521223348365) (lf 1130493676490096662) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535120437257) (lf 855775195645329446) (lf 44535120437257) (lf 44535120437257)) (lf 3293453) (lf 131953475846230)) (node (node (lf 12416589961) (lf 1130511270018580522) (lf 12416589961) (lf 12416589961)) (node (lf 62128917192777) (lf 8781623065464292442182) (lf 62128917192777) (lf 62128917192777)) (lf 3318163) (lf 1035933474257109050))) (node (node (node (lf 1122313) (lf 126458065305702) (lf 1122313) (lf 1122313)) (node (lf 106115288719541) (lf 7231979435594699227144) (lf 106115288719541) (lf 106115288719541)) (lf 1062975421309026468) (lf 131955623329803)) (node (node (lf 10256632915856606773254) (lf 16846274670) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8338874188302428700867) (lf 936849887495585812) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1859795) (lf 918828890439909420)) (node (node (lf 53328528793629) (lf 93468823470106) (lf 53328528793629) (lf 53328528793629)) (node (lf 936859236700815496) (lf 936853188446388286) (lf 936859236700815496) (lf 936859236700815496)) (lf 3178785) (lf 126455917658214)) (node (node (lf 26941055131685) (lf 138000521216048) (lf 26941055131685) (lf 26941055131685)) (lf 990910679573217476) (lf 3449251) (lf 126450683035706))) (node (node (node (lf 81000834017453136398098442) (lf 126452293746774) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 2039993) (lf 936823495592640520) (lf 2039993) (lf 2039993)) (lf 61030076604459) (lf 1080987063388209163)) (node (node (lf 12416458889) (lf 1130485979237498892) (lf 12416458889) (lf 12416458889)) (node (lf 8412670172896167502018) (lf 7305631313796454940698) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2105581) (lf 123157382692922)) (node (node (lf 15235063971) (lf 138001058627616) (lf 15235063971) (lf 15235063971)) (node (lf 1671371) (lf 114361558171728) (lf 1671371) (lf 1671371)) (lf 3359031) (lf 100062672142390)) (node (node (lf 1450151) (lf 114361960628286) (lf 1450151) (lf 1450151)) (lf 136904298930377) (lf 105565196386315) (lf 918839885556187200)))) (node (node (node (node (lf 1335429) (lf 1080973869248593992) (lf 1335429) (lf 1335429)) (node (lf 1581233) (lf 138002266128458) (lf 1581233) (lf 1581233)) (lf 69825498701855) (lf 14227554315)) (node (node (lf 5436219409) (lf 1035951068054077536) (lf 5436219409) (lf 5436219409)) (node (lf 11732696719620923932702) (lf 7969714092754625363980) (lf 11732696719620923932702) (lf 11732696719620923932702)) (lf 13503521126143666995278) (lf 864776896402423836)) (node (node (lf 1286173) (lf 1130491477332590612) (lf 1286173) (lf 1286173)) (node (lf 44535120453701) (lf 891813892027105312) (lf 44535120453701) (lf 44535120453701)) (lf 3219847) (lf 14228553818)) (node (node (lf 1499303) (lf 1130507971215212582) (lf 1499303) (lf 1499303)) (node (lf 6376005711) (lf 7969885260326791331908) (lf 6376005711) (lf 6376005711)) (lf 3293515) (lf 125356540411958))) (node (node (node (lf 11074084997) (lf 112158642487372) (lf 11074084997) (lf 11074084997)) (node (lf 846777897163456660) (lf 5682263782215928414216) (lf 846777897163456660) (lf 846777897163456660)) (lf 1153045214430691488) (lf 1080969471201902603)) (node (node (lf 117108525670547) (lf 16644030570) (lf 117108525670547) (lf 117108525670547)) (node (lf 4765294659) (lf 972854491634925580) (lf 4765294659) (lf 4765294659)) (lf 1153054011731837104) (lf 1008905284121002028)) (node (node (lf 8117414157133615890572) (lf 138001058545686) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57730333810761) (lf 91266445197350) (lf 57730333810761) (lf 57730333810761)) (lf 3260687) (lf 126455917625434)) (node (node (lf 101166211170440) (lf 1130522265135022122) (lf 101166211170440) (lf 101166211170440)) (node (lf 132505178579145) (lf 972888576495386698) (lf 132505178579145) (lf 132505178579145)) (lf 3359083) (lf 1008916274136809530))) (node (node (node (lf 1188989885118226438) (lf 136355549708400) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12953526455) (lf 7305793433487435923464) (lf 12953526455) (lf 12953526455)) (lf 61029942616103) (lf 126450683002891)) (node (node (lf 12215050386) (lf 1130488177992351752) (lf 12215050386) (lf 12215050386)) (node (lf 117111747289283) (lf 936849887629803542) (lf 117111747289283) (lf 117111747289283)) (lf 16712130791) (lf 1035922479141044268)) (node (node (lf 12953329821) (lf 1130507970409906202) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 891820490707484740) (lf 1663051) (lf 1663051)) (lf 3227943) (lf 16644472938)) (node (node (lf 1351106279510458380) (lf 138001461477438) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 990910679573102740) (lf 3383707) (lf 123153758814266))) (node (node (node (lf 112161729912964) (lf 125359358738522) (lf 112161729912964) (lf 112161729912964)) (node (lf 1414164371814563866) (lf 828743704692031500) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1630363545428901930) (lf 131956697071627)) (node (node (lf 972865490509791368) (lf 1130493675819008012) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 8412670172896167501956) (lf 7674593216869081333786) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1941693) (lf 105565196566592)) (node (node (lf 12148056227) (lf 1130517866417356832) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921925) (lf 12348883038) (lf 44535388921925) (lf 44535388921925)) (lf 3473723) (lf 954868686333149238)) (node (node (lf 1564843) (lf 138001460822078) (lf 1564843) (lf 1564843)) (lf 1117015867454554312) (lf 12080300043) (lf 105560230543424)))) (node (node (node (node (lf 1597603) (lf 1008916276150272072) (lf 1597603) (lf 1597603)) (node (lf 16174817457) (lf 138002668699728) (lf 16174817457) (lf 16174817457)) (lf 105785658228184424664121374) (lf 7114014727)) (node (node (lf 1812127763) (lf 136354878750822) (lf 1812127763) (lf 1812127763)) (node (lf 175926223028272) (lf 7453250294686092181516) (lf 175926223028272) (lf 175926223028272)) (lf 16108085478) (lf 1080980469271363612)) (node (node (lf 18143888187405) (lf 138001058529300) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933703852103) (lf 101165807943712) (lf 48933703852103) (lf 48933703852103)) (lf 3350935) (lf 14228553834)) (node (node (lf 12416508069) (lf 1130517866820010022) (lf 12416508069) (lf 12416508069)) (node (lf 7449731147) (lf 7969930296323065118788) (lf 7449731147) (lf 7449731147)) (lf 3539277) (lf 1080963974583681078))) (node (node (node (lf 13221601413) (lf 16644735066) (lf 13221601413) (lf 13221601413)) (node (lf 105015777091735) (lf 7674539163777948139528) (lf 105015777091735) (lf 105015777091735)) (lf 15369789635) (lf 112156226453515)) (node (node (lf 12147925125) (lf 16845586458) (lf 12147925125) (lf 12147925125)) (node (lf 13624713411) (lf 828750302298767380) (lf 13624713411) (lf 13624713411)) (lf 1153054011597390000) (lf 864785690750566444)) (node (node (lf 6375612447) (lf 1130514567211335702) (lf 6375612447) (lf 6375612447)) (node (lf 114912455614661) (lf 101166479032362) (lf 114912455614661) (lf 114912455614661)) (lf 3227927) (lf 125359359426656)) (node (node (lf 58827831877675) (lf 1130534359763107882) (lf 58827831877675) (lf 58827831877675)) (lf 123159329734856) (lf 3539307) (lf 112158642372666))) (node (node (node (lf 221195) (lf 7114276950) (lf 221195) (lf 221195)) (node (lf 12953526453) (lf 882780300064096264) (lf 12953526453) (lf 12953526453)) (lf 135805189808295) (lf 123151745499147)) (node (node (lf 12416458903) (lf 1130496974085505032) (lf 12416458903) (lf 12416458903)) (node (lf 125907840344261) (lf 7305766419586253045782) (lf 125907840344261) (lf 125907840344261)) (lf 140754200477880) (lf 136354744074284)) (node (node (lf 123158188531868) (lf 1130517866014703642) (lf 123158188531868) (lf 123158188531868)) (node (lf 58829979639883) (lf 972886383511928902) (lf 58829979639883) (lf 58829979639883)) (lf 3195179) (lf 864791188308705334)) (node (node (lf 97318390243469) (lf 14497022040) (lf 97318390243469) (lf 97318390243469)) (lf 52232641372183) (lf 3506559) (lf 126450951569466))) (node (node (node (lf 139271) (lf 16644866138) (lf 139271) (lf 139271)) (node (lf 12953559197) (lf 828744804203675660) (lf 12953559197) (lf 12953559197)) (lf 15906676941) (lf 136354877718539)) (node (node (lf 972878685320413320) (lf 138001058463756) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 56630687883331) (lf 101165405290522) (lf 56630687883331) (lf 56630687883331)) (lf 210015244632158) (lf 918844287226576968)) (node (node (lf 15369347237) (lf 1130494776941264932) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082885) (lf 7674728344649111994430) (lf 114912724082885) (lf 114912724082885)) (lf 3244351) (lf 1026926280371077174)) (node (node (lf 1958079) (lf 1130517868833275972) (lf 1958079) (lf 1958079)) (lf 1558297154224209946) (lf 15302295563) (lf 125357211500608))))))
set_option maxRecDepth 524288 in
private def p19389 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7ec26084c908d63024467807d09d2139c4a8858b186212dc3564c65806601ca62dc48b0d5d30f63f1848b0fbd1ab644287e102061ab22c5c4ed09d6037428fc0d9026101fe0fd8081119e01f418a8c3d03ee01fc47d898f1362022c1d182b700b6237a15bc025188a01540c785230022144c2c5830280ff302461e8c2703ee30fc18a81fb0982132423588cf00fa0adc03f805b0a3e0dbc1db8c5b03a21b8e37086e709161b8a62dc08111f2240c46880830746311203fc08f011601fc46842b7856e025c0458908987b0c540fd84c1099211ac604807d119e016c0fb8c3f1436316c61e82b698b7304c28fc5930a3e023c46b88e717aa11bc4414593873e0e8c504451f8102147c4cd895b1412020c23785570fbe220c29dc519020a305228fc51f0106156c622851d11ce164462d451f929a267423782bb0fbe220c18181050b26021428f853a988b154c2ad85130a3a148c2c889d0943707ec0fb8081098213242358c09119e01f44c789b111be0e8c0478a1b182626cc15d83030b161644289851d0a46156c02a8003031d31062ab81451877146460ac5350109286e27484e7097630f461f8951136226d446f83a3094e22143f081051403021429885350a261464291858d13a3310402a49738b9a16322b6c1f713510ade03080810982132423584e909ce12ec15b80830aa6155c28985190ad214d41cc84a71416257c50f83a3028a02121ccc8a70fc206fc10742b780c2267c4a689a10732129c0a288a70fc202140df85390ada083a040c04b009a266a03fc09300fe25e411f89e280ff024c03f8081010625a411f89948107059c0c74081812e024c041807f0ab614742c8808112e608fc4ec4081862a0c0c18282b707b202041a4834b140102064bb80f1143501f60fd88cf1322305461d807d010207dc4d38c4513a2272c04a80dd12d9316e15d830293a300cc0b38c0912a6316c2aa851713a2273a62dc04b18cd3116470808d12da08fc0dc49d198ca157c2ca8c13139211bc1fc81c506ce0734251c37500ed020661d8081182a07ec4c8804b126a07dc4d3816709462384046896d1856316c4a9818d013e31142ac44a383f6233c60a81f7138200cc4c889a702ce319402584ed09d2139c26484c1035a12dc23189d10896078c22b8077031e155c28c85c118d2272c25186e3092e31ae0df87e098d30e044e4889d88de227262ec4ed09ce1334260824905660a6261dcc1503f626444678c6903ee269c62e8c3b18d531760b3804b18ce30244a98c650096155c28c853518ba0212634c06118d131ae632804b010a14d428c855703ee269c0b38c6698d307dc4d34c5b8472316c14c4c3b98d630ec62fcc2b12d930564678c6503f6264402588fd03ee01744d38c1518d2317a635c1390276254c604893498d3059c02585350a32155c633c18f18c3115c4e84c15982a0a6447e808912da316e15289c0982b07ec467899103ee269c0b3804b047206342ab85190a6a23f402e8c65099a130462d8085011225b46308c1498cb0e7c1d18c6393922f944e34c6191fa01744e783a5010a021c06e88e098bf021462dcc5b1812254c62ec145139d316e49a8149139d288625384a51441316603081d10116001a62bcbe5141931564ad8be512b9314e0288001019d3146034820d0a5a313e2e9856a988f311c042480b8b9a14fa401c80b100e12444014c4d89d2139c25b4c4b8a7e31262e68534988f14dc622c16f019d15b628e856c9887310c4b081491255310e0a08145128531060028302800f08346038569000e01240268513126624f42ae8be5038a11bc49f4c3f80be01844a84c3d812e023c4744c3b92a6050449a4c3992a20504499412f9872261201dc12f007530e60e789a8986f16541b24c3580a230ce0428c039806148a618c4a513750bce19f82f2985f012c0428c070a6a0a6c28c82990aae08e40c64c2d98160a6c11c82989857049c0884c2980a2009c4944c2789da13a40fb81e6984b17442c54c23872a01340a280850a6214d428985190b4216341d88411060130862e98532983f054c0428c030a9d3076289852300a1306e0c68c198a82170c2ac453d819e014429e85d10a45305e1ba8362982b09641244c1387020dba608c54302ce0634607c51d0ab516e62ec85d50b7130362ad80850a3a14e211fc23f054a0a62605c167031930260528114980f0834602c0850ad2300e2e8853098030afc224403b807601ca5ffc3a1073a2ff65088be51431171e12d84de8a4314842e34bfb83062f8a5fcc4c90982118a5fbc2dd15cf102c1e74ae595ce2b4c22b8ae497eb08841184bf38a0a137a5f8c50509b9160e12e84e28adf160c2eb856e97df099c1184bed874e12d22d1c5a30bae151a2bcc5a90b6a15e25f5c5d70b452fa622484f5079d2f9e00a801d05e10dae162836a97cb0b141b94be384be09ec1174bdf97be29b41908a6497c3141c2724bdf97b629c41928a6297bb083c2a985d10ad12f6e19b831f14cd05be2e1854082db05b40b784d497b314242724bd789ae138a218c431085613ea5eac8e707f223aa5e9c18308a12f3615f8bcc97a30cfc5e7c2bd06190d161a2830c979b0dfc1b54bcb868a0c2a5e4c40f09f52f1e1ad8400978b13145e1c50704ba0fcc2704bc1878e0f240104273851609ca5dfc41107f520e61d583af1071) (ReplayFast.packedGroup 6 0x18c03e81fb10be04ec0a0889d03a221ec15284e909ce132426084b708c622ac10388a708ae243c615896291572004401848d101122760b3804b038a15742af85130a2e15a42aa8c2d04191076134841c90f713a427384c9098212dc23186db12f5217e02580850a6214d428985190ad2155c0418c0b04720a6414d825f042212343ac47f78dca1b14331804b119e0e7c031807d03ee1fdc42f896b0276021429a85190aae21ec46f81ad1376260422b8163031d21ee025813b010a14d428c85570a62144c2918051000626ec22b818e90bf1b14152841c8fef07dc049808f12d603bc46f46e58cc6233c03f807d03f61b94373c1f712651b9623786e08dc7313c10746e189d2139c26484c1096e118c4a286db894a115c45346c580fe24dc362814913c51b160fd807f18ba07dc26084cd04920a6414d8663119e0e7c031807d135211bc62c88ff1856255404f89e307f21b1404788e301e227841ed885e8d8b059c0258c2f010a07340e78533130a145c01e854500e6045c08446ad839e23da355c02700a11a260a489a08cc707ec461441d84b20a6203fc1f700fd04e64ce845b141101fe03f81fb02721074331899c8d073014107466383f6233c5f2899b0a7711544d144a3812e022c24ec99f182623e220ec8cf00fe04e422b841d17ca285a20ec8cf08b6115c50742b7929a257422d8be512b504e6604807f03f6233c09c894d08ae258a09cc8cd00fe233c09c846f09d2139c1fc888b091a12dc4444139981230fc03f88cf00fa07ec4c789510096116c4d88be5056e26cc4dc839f028a0fe404285310a6614d428985170a3215a42a285950aae04e420e818d04720a6414d8211091f1234244888a883b073422d89b117ca26cc1cf800d0022058c08483631302045c03388fb029f00f4039413980960e7c04285330a2e165429885130ad230bc107801109120da203fcc09119e01f40fd807f17ca04e40fb898f137225444d983a500c60adc02589b9028a053c0428c070a6a0a6c28c82990aae08e40c842b78126023c4b580dd11bd053e4dc83f9028a018c0258c09039a053c042808f0116237c47d858b18c9053e0e68063009614cc29a85170a3215142ca8557031e0034008810906c6045c1ba806700f223ea09cc07f1812233c03e81fb0272053c2378417129a0adc4d0441780c2012c0b38083038a15542e9855e856f233c0fd807d00fe04e40a7846f099213041fc823f88c6220a0a7c06117ca30244ae899d142a05140b383a5185e024c047897501ba239a09cc06117ca30240e681cf03a204e425384a5040e08240a7895d133a28540a2804b01060e9460641c19892155a0a7c39f08de070411f804b029e198a11fc39f08de070403082b7047e14642ab808313450e660ad82b2847f14d42e08085093a051420b813f083a252c43d89490fee00f40ad807283830184486898b1342287c01e804b00ee020c1ba83870aaa280c28b82b9186d04e66048139073e11bc24b85c10a32155c0e089a10096020a0e0c4e909ce12dc34188890106053e1fc894c827307440e781cd00c22f94483899d131228540258083007a0e942aa85570a2e14642a285350b82125c0df8be5181225740398117142a0e940a28085020e024c04e89750076248a03fcc09119e01f40fd84e909ce1324260846b00fe04e40a78081096e0702040c1cf039a018404084a7094a30f410481bf1156220c11f848f18260e64042810512c50e6603080810a6614d428b85190b2a155c041899b133a25fc15d8365007a128a11fc0610102267c505895f01060e8c29d8556838331ac453414f827201fc03081fb01021304264846b1812233c03e84e909ce053c4a681670106154c2aa85130a2e15a42af81c508de257460984bb12be025c2538398829f13b4274807f037a053c0f1817f027207ec26084c908d6233c03e84e7038212ec44e823f14421a22351c48b110d1a26356807106dd08fe0308a130b26267404b84a702ce30bc44281050fc1070627684e900fe06f40a781e302fe04e40fd8081098213242358c09119e01f46098c4d113a08fc356858b038108fe2528a16838326744738083011e2f720a7c13900fe01840fd84c1099211ac604807d119e13a427386d70d8a1b8437386e3038211bc24984bb182626744ae8105020630bc344808f0b162f5209cc07f00c207ec04084c1099211ac60488cf00fa13b427584e909ce309c11f81330d5604e40e8808b0dae1b1437086e30d12070425d81030d4625344a486db029e30ba09cc06111f223cc47a8083012604e460646a38dae1b1437086e30d1211bc1dc810306de257211fc07d119e1a8c11f86ab874a0e8c50646a3811e022c06e88d0847f309c03f81fb09821324235807d047e020460484e709820adc0e880e109c21b9215bc06111f223cc4868c41010501fe0fd8081098213242358c09119e01f461881f7131e26c446f83a3011e01fc47d8025056e0c8c193831d136a26dc4d78bcd1366038447d8951187e13b4275813312d6046c63686ab06b61a8a636c139023631a6042806b143714c42e8852a80ff01fc61881f711be26c450d8323063a26d44d7838718cf00fc03b407f986207dc46f89b100fe302427684eb09d2309c0f1817f143600f41918327063a26d44db89af070e0bdc03a83cd077e10bc0984c3183ee)) (q (ReplayFast.packedGroup 6 0x5944cb8987033e275a292cc0909da139c29286bb099a13043674525899a130436785248ad71a244ab86cb0daa149614d85250ad61f9a36ac4e709da06a434489570d961aee2cb86ba8d971a2426684c1032e0a9a35dc5250f610a9e12c82448353005c3448213054e255c0d484cd0992130427486e9051a0a4436586bb04ae09140ce844b0db90a9e0d484cd0982302415381a3049a2324292821b0dd20a4435d45258a4a0a2c14888088a4b1e741468782854f30240d484cd0982091c153821b0dd2149435d42a7899a130412381a9054e1e0c40485258522275a153c4cd0982091c0d489d7051a0a2c3ce41a984261b1a00bc689054e005c26484e90a4a06a44aa456b851e1dba292c7e7099a13046048525048e1dbc10b86e10f61149626484e9035306a422587d8854f005c3f386890ad61b9429289c3054e1ec4147876f04a21bc2153c1cd02e2269c604893513861b9427684e704ae0abc3b782a70476067c4c845258dca149413487b08a4b1b9460487e7099a1304292828f0ede1b3e0cb824c8a4b08140e681710c42187c4d686d5039e265c4c38167035a072447285610d9e173429280508dcb30243f384ed099a130427382ab048e1ec43b786e1851e275a2b5c95512a6005c34489570fce15ac4a581cf12a207e44b284fd12c115ae00b868912a607340cf81ad11ae023c15c894d12ae254c310861f0fce25441008167039215842af85cd0ba6155c2b58c0b01060a3c22986db8422128424f40178d12005a36cc4150a05005e00b88c88dab067c0d18987039e270a15cc16b0395005e27684e705121b5400b82910516202415c895103da165e13482aa85730a243fb41718396006c08a40178daa0a2427684cd0982139c15c828d02e2005c60482470f06085c1554017839a005a15cc6d50512073436c8c09002f254400b829382c2072a0b8c85f0dc1005e0e684e709d225440e58017003e05ac0b881ed03f20dcc4a5894d12a625944ae81d500960634031839f11e6156c03b85af06ea14e42cb8365057225641c3895f0976025c2538085052622d236ac1cd0dca2004403828d0db6255436a819f0352235c4a6896312a6011c0478c0b03a2156c2a988f30b5e174401e85290ad20844254895f00ee0e1c4ac887b866a00ac02a46db8db6255242fc25704a21bea403c79d04b22552400c6e505220a2c404826912a91b9614486e505220a2c3fb8808854f06f41538c2b041223f40e989828fef13b427382690fed1b966048289099a130436c828d0dca20040cf824d0dc1200660484ed099a130427382470f061fde15686e782ae0442372cc0909da133426086db048e08bc37646db899a1b6c1288be30f051b6e36d86e184d21e0a36dc2570df51b6626684c10f3a091c12d88b68dab06bc0d68953039e252a367c025004e240449086ad814604a4089468983fe198e0f880068b830a4413a457392a211bc4ae456d97aa235a28ec6e90db21b5436783df06b62822101c2030a3307fc003451387420e7403f420984121ab447d44a393662f944d844978096302c0c8845b136110762e68556854b023c04588d0841307540e889808283173429240d380961aaa03fc99d17ca266a03ec049010a312c069400783f6233c03e807f041210744ce893109462f94024899b074607dc4c78061000e0a6411c8373003a04544a68141013e021429a85190a7e034c040c3df1341001e20e81fb04122674467807d00fe125c0fb898f00c22f944cd83a30982132423584a31262020427484e705360a944b4813b000e12dc4d181bf094a11543f0449797ca266c1d189310092128c26684c104920a6414d81f70d12263c62c806111f202146098531133e144c25385690421107603f88cf00fa07ec26684c1009610741248c5d053207dc24b8be506e6007415a82bf022a15b449e893b12660e8c22d80830ab614742c88303063a0c6446a80f1128115b661f8be50536012c4d489d912aa059c1d1845b0282063c62c855711fe1464609853513ba145e04b8084892f107410489da8417175c2b9408180fe233c03e81fb01021b84498408183f601f410484c1119e132424b8be508d6020427484e7096e198a040c1fb09821324467807d0412020414c823900fe082c024849717ca11ac03081671816155428b855f038a13a427384b711561b6c1038a0f08b6229a24bc4e909ce1324260899d096e118c36d8a1684171b9c3728049053208e446784c909822f9423581f706e6263c4d8801d0746116c08a88010cf6064461c85570a3214d42e080850416125a040c081083a15b2372c1f71365020610486e513b607ec03f86e50536233c03e8373003a04544ca84c109922f9423581bd09d2139c04084bb074e304c62187f70d8a28341d28c588fef06f41d18c5911fd02063fb893d08b6229c20b808103a223ba3fbc1bd13b225541d1845b028231644538417010223fa372c061041201fc03e81fb119e13a427384c909820a9425b84630cc61b8436d887b0276285c049885f17ca0e8c50746c597ca0dbc48183811415198e4ce89a317ca12944cd8455114d082603e81fb119e198c36287f708de1b940498209054a21ea104c6e50cc61fdc0b388cf08de012c031807d09d2139c14c82391816155428b855f038a081410484b7100d1b9646787f708de1b943628663073e) (ReplayFast.packedGroup 6 0x14c42e885a10a562f9427384e91422274c24e83a7076212ec3f484a9145d127661c841b83a2309c357428980de23dc0828289093a023c0438091134607c420d449d820a23dc037828906e60afc15a879d028a017c02380850a6a17342c68663020a233c0238c2d132e1fdc4f3428986e60afc15a84c117ca132423581bd0f3a051402f8047051209c4100857f010a021c04886c5187213f43f1845b093915fe26084c908d615fc27e87e30fce122410c87e88aff14d42e6858d09821324235879d008e26945088a070afe0c7420c83008763011c19183b08aff1f8c2b5c459145d0ec620c841306020ec415a837506e101be037856b03ea07ec4d6456b820a01bc46788f70f3a051402f856b03ee07b41b98c2d132e270c15f845b011e315c4f3456b8b4a23dc1b7837306ea0ad415f8c230afd01be47b81050f3a051402f804706e60afc03781f503de16944d789a700560c74047856a80df23dc1b9801f118a07b40e5806f0d6b023c048841b93fe304c4e5406f839a041426088f717ca13242358373057e0dbc3ce814500be011c04285310ba2148c35984fd0836304c03787e70fc612243f483b90fae10443e5406f80be011c04285310ba214ac1b78375020601bc45e441b89d6139c2748391097601c420d81030fce1f8c24487e88d67011c5088bdd140d1abe012806c88371ad435984890d5d041608288cc876f011c1918302820b017c0a281f303fa07fc0828c2d1386265c2b089f6820b1ee41d381f903fa07cc1fc8145020a017c4658be506de304c1bf8373056a15fc4ff841b07720edc3db899913fa0cd4507499986520c74502441b808e127c22989991336106c4e34999808e0e8461d899893ff023c04388fc9333011c2c6855706060c7404189988aff0fe40a2805f008e30dc25189af010e00941d08c688ac3023c1d084591435106e0b3849f08a6063c45a8557083617343f485610afe070c10382968f7307f40f983f9028a017c02387b911962f941b7837306ea0ad415f8c4908a6127c2508c591396282c4ff808f0742300a634c31d0ad531660a2805f008e02441cb8c23010a27f4298832f0ba216841d94c49828a017c62489cb141627fc04783a118af0c745004c49828a017c0238091072e308c4bd899a8f7307e41fc8c488f6f1ee420987b68d7f074435f4c538002014a624cc490945313e2508210820b041462781ff13e9313e13881f913710416629810503fe30b2082cc5307f2040c082805f008e0e8462b83a703fe268c62789ec98af0fe462984eb09d2315c1b7837306ea0ad415f839100ca07fc61189a298af07fc4f64c5384e2314c0fc85a498ab114c45a4c5384e20fe4081810500be011c1d08c49074e07e44d98c37189f0dbc043802506ea31a2626c1f9136931261fc84eb09d231241b7837306ea0ad415f839100ca308c0fc8c369847017c0488323184531260fc89b2988728ac1ef8946988324346098a1e987324446098a22934727d44f8890107f2268a61bc9b911f626d41fc8c13136527ee4a389fb013e09c40864c33800a014a404c4fd101130c64a183f9127d30be51583f917f930b64f489f517ca0fe44f645a589460fe44dc4421987e10843ea810d013e1692210c6e504e224cc4dc84fd07be1082613c37506dd30861ba83b0983b011c0684573802e15cc4b24c0d88de0da2602c1f51189300e04285310ba2148c0238bdc97ff25645eec02b063a014a5eac271001e004408683610391286e1948a01808e2802509cbe51429164e2c98a11073628624f0c1cf1359276629880849347304c4f646bf853a09c435f4981987e25444bdc167116925161ce83a118a9250613887cc92770e741d089ed17ca27a249ccc57142924662318310921f116c04147f788b61fda481c4fd04e21f5447bc3f91195230e23787d0916b30340c747938f2622ae145828f0fa91dee3bd87f905221ea2453c4190f4d00a60238028852b09c414a40579866015a44ec2bd061500a6014805083b326fc0ec898c90bf13ac273806100ba018c4b588fb1366128c60983df087226d421286548f33011c3cc480988de2852403c025004e23e4356891890030a7410847f7863a0c0a3ecc425076914f602385290b5e156c0c6800d000614f2294c0470a52150c629479d874a2ffa0e0c1c103211e4e3c9828d0ecd1e6660e85308f070e7404246f1938608ec49a46e98026021461085148ac714e40e185af0ac51b96372896483b305ac0ec46e584e226fa371c1ed131d1b8650d8084896b07cc25a41d983b2072a36ec799052222ba36ac41107f91b3e146829e8d7713b427481e983d607b40f445758baa15d20efc1df029d146e2d7851a8b4b250c27e89468ad7021460180528abb00540198137022514962ec84178baa16920d4c957181224e200bc01703521a242b58c090a4a24e42ae8971027601244e184ed09d60454088801d014604dc36789c3135a0184049837313da1aec0fe8997082e059c22981c5093e157c25086e28d77270c4d6806101261aec4fd46cf981224e409d8093009205c403881f906de27ec4f680630d770e7c34184a513ed15762928c09127201244e18115022230ac00e80a3022e2404490805d011600b4034852d0a56174c2e885330aba1aec0fc837313f627b41cf80850d9705244fa46bb920201744d681c502ce))) (q (q (ReplayFast.packedGroup 6 0x13f4446441f89921304508846b0dad07261d380e109ce13a403f84bb00ae01bc4e189c713a62f944e489cf09fa1b140a1805f008e021429c85af0b8a14dc2e185ad0a66174c2ca85310ba2148c03784fd083e126c1d783ad03911b164458489111901fe0ff81fd028a015c1d386c500de017c023807f13d2265c5f281f913da26b404281670a660d942e9849f0a8a16542508683039a07440e78901130e00f403b807306ea045c1b381bf021501fe1d380e109ce13a425f805f008e015c04285330ba616542a285310ba2148c037849f0dc609c4331810d0fa6003c00683ab06ca0d8c03f46e3874e1b140fc86b5067626ea362c0e100be139c27489c3028607e40fe89a71322059c1b284bf093d015e1d380e100de132426084e709d20be436284bb00ae07ec467846b0dae14ec4c8845b0d471a8c44146d7894e14ea362c1ff00af0514191805f008e015a35ac05f008e021429a85cd0aae14cc2e985450a6217442b4852300de263c4d685a100aa114c0008003093e04340c684a105160842357c9ed08de2222331c06f00be011c35745a5939e0f7c49a453b911a22242488884891f270c21189d281c307bc070442384e213f43ea43b5941a26e45158be504e2230c50a428980de017c51589b9051228541cac2bb18190dde3ea87cd082a1f221a1c3df01a105160a1814513e90c161ca83b481c307c407041c183820212070c0e11191076646789970992130417c845b08d6220c3e78887091607b444289ad042a06fc36b40e180de03840f9879d14560e8c1cf8a130cc5038603781f3060a03840f9806f06ee0be45f281d9068609c43e888090fa90d0e1b481f30992130427e81ed136a0d0c18a8918868701bc26084e7103a0d0c26e888e83b3050c02f8047010a14cc2e985950abe151403781d917fa09c40b38bd506c6042c0e1837500ce045c0e6807912210dde03784c9098211ac33188cf08b61f3c443827109fa0da217fc4fd0a76221a0e4c1c906c50386037805f008e0bfc1da80e113ea265c4f4814517ca27b40f988cf010a14c429985d10ba6148c2ca848f056a00440e4831506ed0ed61cb83931271038617f806f03e6198c07083059342269427e87d504e21b8a070cbe500be050c02380850a66174c2ca806f060a0ce435a83b504e21f54211814300be01bc29985d30a8a16944fd80e114490ed629b85c30b5a14cc2e98595028601bc02f83b503b11ad618a805f0286011c15a801106ef315418643058a66174c2a285310ba2148c0a1806f00be011c182837704e21abe629810c8847303421043778a6e170c2d685330ba616540a1806f00be07641b484fd083e207421181ed094626dc1b1834106ee26ba331ca0d142213f43ea827103da26c22d0c047010a14c42e8852300aa000c45a448f981a1602210c4fd14290ed61b484fd083e0ea41b181ed09450da60f689b8860b14c42e8852303910bfe037805f008e132426082f9072a0c8c0f9846b05fe27d44cb88cf028a116c0428887110614c429a848b0ba217342d0858d076a105418242ff83e60c8c1ca806f00be040402384cd0982050c04285330a6a14dc2e985cd0b8615142c685ad060a0da417f8373003a07b421080d7076f037c12242ff8a6a17342c685330ba6165426082f9099211ac1ca806f00be0bfc1db848f0272116c60686e2891f14d42e6858d072a01bc26082f9099211ac17f83b7076715ac4d242ff85760bfc50a8a1909fa221a1b4c395064607cc29a85cd0b1a14cc2e985950a6217442d0852300de16941b4836f06e60dd415a83b3091e0eda1b4c323072a0be4037805f03920edc09c845b06d226844b484890fb116961d384e709d610e40378a2b12fa07642128940860b0be41808305056a0aec1b98139143116060f689ac8a7b011c29e457f810a312c068453d98660c02254cc3d0fc112760f689b4893307b44df41c78a8a157c2ca81c686cb011c62a41c9808e30ca0e3c2710286017c5ea846f06ca07240e38375001a05940e68107022e019c45e88c1007a01ea1d8c13912f5076629885d10a4600a40ec4297847614f2144c29700be050c1388288852f021c0488c40851328ac1448be5141a0e8c02380850a6217442958297139e28041d88a1f1826106c48643b189ce13a41d384a709761fa424887e4852f2f941448a2b141a0e8c02380850a62174429185350b9a16340f78a2b141a0e8c02389a108b62742144cbe5141a0c741918a03179a287a082c9a1145613242608a0d08d6116c3ef406f919a041447b806f05120a5c1d88087012207ec4d143b180de041447b8289052e233c3ce814500be011c04285310a6a14e42e885cd0b5e14ac2d0858d0b8a12a40fd89c3185a0ec420d89a287630ec4253849d093112a60f78288893b011c19184a909121272254c323008e12a224ec3b5076610441ba8301056a0dc214bc14500be09c40f786b506e60afc15a81ef037a2f943ce804709da13a4042849d0a6214d429b853909fa17442e685c30b5e16842c685810b8a15fc14b85a51826079c36486af0936198c10389c68d5f13a43f384e7091212dc3f44663808e126c1818207063a27122d2c4e709d212ec4e58a210fd115fe3f38be50f3a011c27384e9074e12ec3f48489094e271c19184a9876e0c1415a841118420dc224ec79d008e021429a85cd0b1a) (ReplayFast.packedGroup 6 0x5c266859306d2302412681ed042201841ca846f0272285449f84fd042d0e5608a80991812001400389471886269411d807d047f0234043823e86d307b41b3c0050ae5085e1ef886e8423130426482f908d626e410b8210862b011c4a3828913490c160a38947127e0a8e2378932851308ec067423f92fa30ac4884217937e116c4c74211937e263c49984fd04761e6a100c005117d038622c896280df00140468087012225dc4848c2b12bd015e6128522800f051c0a5894318122582002c0050a3207c4002c005011e01bc00380e100ae123c4e7405783de03840378005011e021c048800700ae132426082011202233c60989ed08de222c10c8889091a08fa100c0e1037a01bc003820105f20a24002806f01c209c40468091011e086410b87d30f5212b42e585890b0e0a8a100c06f01c209c400387d50fa21324260846b0f9e12444d2856b142103860378005011e001c07089c313a6269c4e781f509fa26441008c61110d0806002808f01c2001c4d381f517f103862c081ef000e126403784c909820da427e888b04320c1202bc9cb13e2288c24e8423143d001e0f98005011e01bc4e184ed09ce08440f98005011e07f4046896d099a13041db400581c2001400381ff000b0014037805704021e7418a82710fa21f542498a2a86c70a743d44315800a08043ce89f4840307f40028201127627d2100c06f01c213b427382010423165c0e24201899a130415341c983a21b0a0e2c7930ef5015e00280570f3a233c1d1839f1271042614e877a80af00140fc805709460e744dc4057874226e2002c0e1000a001c0ff8005839201bc02f8047028a00140fa80850a66174c2a2855f0b2a08041088057062a233c4f48be513da11bc6068367001e00441ba8109038a045c0e681d100f2240218ac14500be09c4086810b001a027408b81c3039a07440e783150513108c1da40578422080402b814500be011c0e480850a66174c2ca85310ba214ac037828913e2233c1ca89ed1826106c4804289842208040a2805f008e072400281f5010a14cc2e985950abe15140378271021a042c006809d022e070c0e681d1039e0c542118288862b24a4488898d008201ca108cc05000908060fe8004829f011c02840058422015c0a2805f008e053c04285310ba2148c00289f113d22fe43314005829e038403784e709d200144d2836313410016108814500be011c0a780850a6217442b481c901c201bc27384e90402125c2298005062a222c24484b711190c56248848d083e1f42002c1c900be011c04285310ba2148c5fe8a11000a015418a83108403053c0708200892f021429885d10ad2070445a823902c21e4c0e581cd041908460a2805f008e053c04285350b9a155c29985d30abe151429885d10a46072417c8211092e09c44cb890f119d125e26084c908d601bc02f87d10faa043408587cf001a027408b8491038624a435981cd03a2010c0398910842313040a784c905f211ac0a281c900de017c0238211132e26b4467845b110622d4443816109160bfe0e581cd0d050846037814f0982132417c846b0422269417f89a0842301bc0a784c109920be4235814500be011c04285350b9a155c29885d10ad2072424b849b09421a0c10881cd0f26072c11c81610319126e26084c905f211ac037849b00be07245158561145d125e17c89bf092e116c3e78291110d126e22d86a31109053e0a2805f008e16b424d80850a62174429185c5029e27a44cb816706ca198e5e889e710f627da0a7c05f008e021429985d30abe15140e4806f04e21f54086810b001a045c0e181cd03a2073c0a78047010a14d42e685570a6217442b48c0b06ca0a3c36d45c580ae051402f80470936021429a85cd0aae14c42e88569039201bc4cf89f102ce302c1b28239093e1e4c627449b893607e44d6449b893605142d681c900de017c02384cd0982021429885d10ad207e4251898f0d6a0c542e284a1042220043c9896b076f0edc12645c580be011c04285330ba61654037849f06ca0f040088c168b5b16b40e4806f00be011c04285330ba615142af85c5132e09c4086810b001a045c0e181cd03a2073c0a7c8f9029e25fa2e2c5350b9a155c29885d10ad2011c60580830472114c22c849f094208443c989f68b5b07240fc89ad02861ad419489ba8937015c626436389fa12dc44584c909820c1644684890527118c44341c981c2231a02bc30500ad01fe138823b0ecd015e070807f000e0e9c07084e709d201fc25d805700de072414981f50cc60d8c24d83b486c701fc14981f500be011c0378057074e038427384e9097607243318143010a14cc2e985950abe151429885d10a4604042d64293828a01fc0e483a701c2139c27484bb00ae01bc02f804706c6233c4cb8663094e1b5c2298683116a0734149436380fe017c02380850a6217442b481c9074e038427384e9097601bc1b184a7111a1f4c20fc28d04210d8e03f805f008e021429885d10a4601bc02b83a701c2139c27484bb0392107c5fe89a5000a015418a832f113a281a002c05f008e021429985d30b2a15140378023000a0004001802506c604242e2891106ea045c0e6807a8cc7233c4f489ad094e2f9435745c580be011c04285350b9a155c0378c07115606322d6cbfd137e1b945ea86630fa60eac1b1449b894e)) (q (ReplayFast.packedGroup 6 0x26e44da8379053a10943f6403d8286017c00188dd11d2237c470804b012e0e4c1388167010a14cc2e985450abe070c0e681d1039e234446d803d010200ec4698073013a045c083408184e20202043c1ed11bd020e4868979143e046c1bc86908103139c2758439000615b447588e911b210943e6406f8ede1d9c1ad8760805307b4014406d8dc201b2014c029028a001c4ab4029800600a40f98573118a015426684c1049a09c4037899d127e286411d84210ee501be13884cd0982093403780810fa20804237823b13490206037807f87f230c411d89a080df09c43b3876f07f211bc515405591ca06bc4eb402b899a1304126800311ba2354472856d00fd00a601581f30ae6015406e802b03e615cc03782f900aa02044f68971185a233c237858b00521a9408d890081030be42b98c3f0102020c4818938810709c41cf846f0c3e1f441fc81c712f2174c2998085011200a4486408184e20be44be8c2f0b1600a4349811b122101be03789ed13d207641fc89f480df1304264846b04e201bc4ce8a091432116c10c84a880df09c4037846f0fce13f4082406f898213242358a1114560fe4138842307661f3a02ac00311ca239c476827108de15b43e84051800622ea015c00311be06bc4d440298b16084c6324023838600340b3810d133a00161fc89a080071a24002800312ae045400e8303000a000c00b8023132e07d44d6846f03fa233a011c005000606a4365806f000600144ab8115014624841da80d30a4617442988063008e02141ce89f4800701bc0028003004607d40fe800717ca001411f8029004e00140238953125630fc4b2808f0746021429a85cd0b1a0dcc15a82bf12b20c7418083df12c100a600280471812254c61f8965011e0e8c04285310ba2148c1b982bf17fd008e002800700de000c5f28357000a008c631895b1336023c6048296804701bc0018023004f045400e83728047008c1ab8005008e25944a9894d056e0e8c0478373057e256418e85a1188a00240c7402397ca001402381f906e6007415f811512b2254c4ad894d12a200ac18e808f00aa148c2e8855301c2020a001c005002e064c00181f506ce30241828193000607d41b38115014601bc1da80470046248c4d9802700c21e64042879d1429008e0c9800303ea0d9c08a80a300de0ed40238063004601440424023800a005c0fa80470a621744291802308de1aac48d40238a62174429180471851000e002800700de064c0408023076a302420f819300de02040118c09099a13041268029000601461cf88ce800705c4031811501320ed46048047010a14c429a85d10b9a148c29f8315010e000c40380508007018c02380850a6a17342ab85310ba215a429581cd000a005c1078c0709121e4c45a819106b6000c0b1823b00da24bc0ed88ee810f011c49a8289132100a608a80991812021c10a4023800a25941b3895312ba256c4a68063073e001c0478005002e011c04285310a6a17442e685230aae008c495823b03820634244816105fd008e047800500460284069891480470014023802900a2252c011802b02d6008415e89588103064c0378005002e02040fa836718120ed41828367022a026460482f90b26001400b80470272018c04285350b9a14fc100821708de310c0684217808e0d0c4dc42018546251a09cc047136624fc50a806107be15fa040c005000e064c037820118120ed408a809905f2164c0238139010a14d42e6853f0102064c0378201181204e408a8099099a130412683b505f2164c10b836502e207341b4413989820be4264846b00c6286449f8a1502720f7c32b436985f21304264846b008e0e54603868308b630f414581c086cb272437889350b4a018c03e4217840230241da82f90b26011c1b48211042e01841d8420185f2164c002896512ba2534003845b00c600144a9808f1436258a0c9c1fd076e01bc10083b503f2011c0c9898f100e268403085131869064e0378193040230241da811503f2007424782970626106c0b38061008e114c1b28083073a156c4a185af047614a214bc2971279123e14b8932832707f40c98c09076e01bc1da81f906d2107e4ce841b852e24fa1dbc005000d0ed6046808f18be27fa1b4c2bb0736018c08a80991812011c04285310a6614d42e885d30b9a148c28a853f0aae0da41da80819262020406843b5822a028c04c8c09008e059c0098027122608ec6054369822a028c48d80d3131d064e002895d03fa01bc0028953000a2534031800712c215844b1406f800a005c0f9806f12ae233c08a801d032611bc181c37313d9064e2c0806f83de0014037819317ca08fe1b9895b003a04520c9c06f03e613342608369181209340c94215808e251c4df89a5028e08ec6088314832707b408a80991812001400b8047000e085c04384a31272267449f816709fa08ec3b980cf037e150435e85c3042a15643cf84890325021e08a80991812001400b804700c60e7c237898f126608ec06785410b8614dc042808d010e25ac61588fa842f001400381150132302402389bf14560c54030879d0a82170c29b823f010901be26081f309920be42358005008e001c10b835706e6007415a82bf022a25644b28961056e0c741d184fd06061a042c685cd0a6a0214043806f182623ca10bc4c103e6132417c846b000a) (q (ReplayFast.packedGroup 6 0x44409281171856302400188e111aa0a9446888d30092051c016808100d214b42e98533010a0e744754081800607340e8817111bd01fe0fa863303fa080202ac06301a602144e5809312ed00a604d80ce8047000c01181a3034a238a011c0051812000c26684c1049a00a402a811503da007408881251856040400b8c0909d6132426084e9099601fc04181ab0d76112c37381f308c6021c078834507a2020404e838f0046286449f8907131228540e984fd0a39027600e801506920bd2043c4eb09d20e34043407f835e01fa032c065126d020e00188e280ff000c47388df08de07cc4764029800601540f6802880df01bc0e24029800a302426684c1049a00a40d781f300fe1324260802908c606bc4ed8c090076040400b8201028e01944ca8115003a02641a280cf1822020201ac0350105021e01189da810713b4275855c810308444d84023838a08041ad80230476263c23789a480ff13b427382ad000a302426684c1049a276c0e28c090076040400b84eb09d2018c1af835b135224dc0a3806500460e3435689951816156c2d785390a860214067809b122e0254492406f86b624dc011806584762652011c0230ee900ee024804b126100a608080170006239c0f988ed08de021a002c003000a00a446b81a712a900a6002800300ca00140fa84ed09d200a4037803b034e06840f189db04e227044f183f90d86073c4c2403b80de09c4014800503ea000c03f803b033e238a01dc00311c213b427488db03c600ea03fc0030ad901be602800480cb23940d389d6805307bc002c029000a000c46b80ef12a900a6014800512ae25344a9894901262574031813d009625844a280850a6217442b48801094201944b284a512c50196025849f03f2114c4c0403d82c6025c1c9804b013a22d429884530ba2127c2b484a103f227841074005800a2322011c06f051a1e22002c0050052008c50c8a1509fa28644e4899d0992130427384e90101008e0328023000a00a4041803d00fe268426484c109ce13a425b8463144e129422b880309520a34457407f8992130427384e900fd020e00188ed020a28aa032c0050052132426084e709d201944ce89c91432285427e8081896e118c50b84a508ae22ba032c4e7005213b41558023000a132426084e900ca02044d0807f896e118c03f408180ca00f426484c109ce13a412b84b708c601fc51384a508ae1b74254407f87f213f429d888b0912221a032c00301de23b201ec9d3139e0fe427e89d3132213242608c61052500ee0e786c28047139c2768029055e0014011899d139225d4025829d012628544ba8a190286017c3ce84fd010a1fe43da8531020617442a78152804700a401d84e709da00a41578005007a139c27682af004500f600188ed11b215b4475829d09fa1fe2011c023119900ee27384ed055e000c08488e08057012c0c74023899a1304083400583f200a400280230006239c07789da804726cc13889c909da139c1578975053a1ea43da88a714290016014803d000a019404180e10056027c04182710286017c27684e907f2268402580230ba614cc2aa857d0076021403f820513c60204605407f82860a5406e807e807713ac265835f06b21ef41c380e707aa1f0a011c05f0a8a157c01d8022805700a4001802b0ada037c06840e184e200a40a1805f09da13a40f380e301c2074404586c30bd61b1c1fc835f134202140b3856281c7000c2b681c911a1020e00188e1020a273a032c0030216237a002c02909da139c1578065131e26444b4827100090196032803c81030a3c36481ad03c5019602584e709da00a4157814300be0204041806504e2042407183f912f20a7404987b106be021429985d30a8a157c01181cf131606b44f140e389ce13b415784cd0982038a084c4cd0982273c083c3f901c7034407181c480cb019427384ed055e0e9c26684c1134e25ac61b810901a2038e071824c810713b427584e903ce04cc0418271020e04341fc89790d7e2432086c7a90d860a740e888f4820f25b447e89cf02360fe43494083934e23ec4b589b902360a741fc86968103000c46f88e111b215b41388362807b00a401e80810106263c13881071341020e040898f04e200a44c884ed09ce0abc4b48005853a00143d44081805200f40418080813b0e4c28b40838096050c041810b04e2059c0838a1f07260272083c4eb09ce0fe4078843306ed027602f89cf012e021429985d30a8a157c0e1803b839a319401d8117124e0274083410b937204161fc809f81de0342041c4ed09d613a40f3838d010609c4070809f1396287c0e883f90d85038627684e903ce23f448683f90d8608240d680d189da133426084e7048a0aac0e2409f86f21b043dd81d107f2273a041c4ed09d2079c26684c1134e23ec4dc89b507f20de436687bb106e082414881ad048a1e1a040c029007a13b427382af0102012c0a1805f010609c40b380e10a66174c2a2855f0386073463280d1022e042c083809f1861038606989cb12ee287c049878281a70e4c0428097012a25b2068c4ed09d6147c632408389ce13ac21c89a712d626e44da829d07f210943fa408189ce13b401482af09d613a41c6813309da13a40f384eb09ce10e4040827101060fe434987bb0f9a1ea4361806702a223d2040c4e709d610e44d388fb12d6) (ReplayFast.packedGroup 6 0x135c17b431582fa08da183c50907da1382182c3f303890c0e1d584aa8603135c26f42ff85761ba217cc26905ef142426f42ef82ba0aca168c15d05590ade23c84fa856b2afc55c811b14ed0ac602885768553019c54542a3823a2a5a0a5c14b1829033e05f8236808f011c06742938a4a0ff2055c0ab0229029605280d6841f088414182308403169c028848b08e1071e1f98be080db01b42ef41c584d62f620e1c267035302ec118412382fa08ba087c0c304c208c2057c0a3021d01be10081a90b7a16fc037805f00ba07142f28123015e0194107866b038e070c326420f80be01a4340806303c219820e2c673052619ac204867f0a0e0804330868100be018c26e86570982136420c860f0806169c2d5805100fe083c0e284fa85271934031805f0d0219840f085a7007a0804206829303850a561e78209899e11220e1c1c300c601741eb82d105ba0df432142018cfe0fb432641c38c7619fc10485070cd6141433e83af0d02070c3308657082e104c1f1820084130824057868100be018c02e82a90cd60a54326840d0bca19840f085ab00de048a14ac29505450aa633f84dd038e0a5415442a385460aa626283cf0c990a8e26e867e852b0a54151864c854b141427d42a385ce19ca14bc479097d0a56168805d00c6190c104864d06fa167c03780af00be017409185e505270324300428985de006417b4277807e0e0c12bc2bf05e1082631d82090c990936268844e84131a0402f806300ba1984104840b080a190c33583a903c2169c01e837a84131984340806300ba0f5c1e881c30cae01a420b84190bbe16c41268503041219ac2138bb7156e0ea41c186428413131433f850709c219fc3408bc504da0824307424d8d02131433f83e30cd6141c5e284e10c1e09b4318824b851e140a121c419080508fe1468276841f1a04031806108f2083c33e42358a1a087c25b4205840a083210bc50b09f50856110823284230b9c227420f8cf60836245847284130a3c318420580761662100c5b1084d07961708be883c3104c1ff41c380be018c0e141db8a1a087c15941d9888210fc01041d7819208d20e2c27f038a18c4145861c83ab02f41e841cf840e075a0e4c05f00c610020e3c4050c99071602f806104ee18720e1c4010cc1070601e85a6835f018c02e81a28353018c03084750cf5069e12f823683470eb41bd402b80be01740a881208013012c2c88973181e3054004802a83270af41a0830a80af00fc03a404780ae011a0c8c0a5021d063e241838e831b0fc40b8c43b09e210d20b6c0ab021d05ae5ec8be102bd058626a816d004210fc0c4414784b2035a04cc147047602620a9c40d09f5053e16482c709a90516141822e8287041417841418986137a09cc221045d028605080d682670114178412f820a0bd2092c2bd05e1045e15e831282230eec25f410d83ca13dc0f0410b8282053a084c2bd05e9041e04082a0820b0b0c16084d481c71414272408b80da109a017c08b005e075407140ef8486131c12540e380ba3142070c04b1169037e02581c0805304ec01440d382763072029c33917b5011e023805281a3012c0c640cf809a0c0204fc04d060d0276025819081330124067406b80ba01aa043c5cf0ae102162ea8548810717444ec40818b12161a03fc5890af501be2c4854c80db16d42d940698b6a16a2032c5b50b3901562da854a80a317242dd403d8b92166a01dc5d70b6d00d626b8bf080470b1418540038006238200bc5c90ac9001e15884f30551001601e89db000a00f44eb4005806a001408881251856018c08084cd0982302401e8247002e139c01184ed055602040e2835f06b6001c0fa89370092051c01d81a10412261448f88ff0062022c036403b804600f44e04007800a040426684c1181200f4123801709ce008c27682ab038a0d7c01a8081022a0264615806300760194078800709c224dc06785410b8614dc0428051011623fa028c9cf139a0f6c3c74035807a275c0028023007a020c0318101099a13046048247002e139c27682ab038a0d7c01a81f5034201444e0896f028e0124049829d025e301a028c063181224b449a8087053a01fa01ac005099a1304604803d048e139c01184ed0556020c04e8c090202005c0378065007607141af803509da13ac26684c909d2044408a801b0132028c09b823100e206242248387126e051c0678c4b00a900f601180051812000c01e88e713da272449f81a7035a01244ce89890476058c0c6855b0b5e14bc0288c2b0222241c08b805d01160754017806880a30014011803d0006239c0d3899d035a26240b189ed181224fc024823b031a154c2e88569099a130412689c90202005c27684e7055e25d4049829d0ebe08340df81cd02e226ca01ec051034e06b40778c0900760144080809d0352265c4b889c313ee261c09d8093022a058c0318101002e007404c80a3124200c401e88b5031e0d74009403d80c6114c22b8459119e27a41a2803d13e1027627384ed055e302426684c1049a018c0808017038a0d7c1b08c090076021c08a8099014602744b48967122e08ec0b18031031a004e009851b0ab5027608a80a30222045c0a38c0900760274049829d183d027601d8991123a260c3788163183600a2043cc09125a24d4497813d01260a7460381cd039e05c4499408180c6))))) (q (q (q (ReplayFast.packedGroup 6 0xa140bf821d0a3a112c264821703f2164a0adc0f1026d041e228844b087e0bc2079c0f30a161c8c20684a481e7086423c851f01e613cc2c840f388f21c8c20682190b22139c1578bc101e6114422483d509a2130c05b816081e71c8c15782db0b1e08643918479081a056c0e582af00ee0f2c1e68137029a03cc299859d090e1bf4379875d051a041a2cec59d0eb90abe23c82ed0ab1056e13f850d046a16bc0ad81ff055d16c60f8800481db03b407581b88b5f14342c845a38b4620322d6c36f000912960ac851284070d6c25240038406000a2d4c4f3026d140623c844a820f041c28045a7808a11222bfc8610afe21c22cec73b0e8e16743ab45a58a72218420a887c8b471fac14587a08b230efc25f45878b0e16422d0c249015213522cfc3210676291a2cec4130411166e22584d1045d02d605a80208b2f088c11280208b2b2dc42128b228b270efc1b945918f660a443c2458f881a2f0401080b707a1085e2048216826b045409a458d817608da2c5c28d051e1d922c4c7a505221dda2c3c28f051a1dc22c1c0870bb503ce20680f307a1063e207818e893b0a3424e45818e220ea4385457f86b620d227fc25f03b500d61f980348527106414984fe86cb0d945e34445888611122bec2d707a915ee0bb8181004115ce12a8572853f0a3c245829e8ac710641498502897312e42b188988a93103c15243d7881a0f5c2a480bc8ae70324118457184ca138a28ac26f09c502f605e8514854b11ec152456d86ca11c22b5c14f06250db62d885d906d911360c1844c86db10541b64565898e137a2b1c489112d158623c83b68abf11e4228455d84d203fa2adc077026915660c284508aaf210c41e83e3102115561d683af0dfd154e0cc84668a870d6c2a1455189de112a2a7c35b06b10f5e20683d68a9b067c26f454b84de2f5a297c35b0a5d152626283cb09b91516185846685bf11fc16f4543883208041fd43d787da0f5a2a0c3f517ad14fe21e844c8a6f0b9c23f85368a7b11fc22443d7817a0f5a29dc3ed0389145e20985168a73106420988688a6f1104224400b817a002a29ac33706620c945ca451f888205e422544a58922129428f453388f20b32297c51f0b7214ba016c04b00590db627f836d084d14c602282f48a5f124427f452d8832218a291c41110d9118620385228777131c2688460831b0eec0c6452b87ea0712294c41509fd12d625a84be853f0a7c21d452789b60922292c50506ed10e61dc84388a470ee4219437789b2171a165c2cb06ed147e24884708a3b087428d436d890e2fb2166c2cd06d906d602d81b4820f041c2f0451b82fe078a28cc4d90b05145e20a885a8a2b0fb41e8451387ce10da276c3ed079d0b361668c0088e707b423942df85be0d72275c2df093513a624684fe8997132c42844cd80b60d42265c48d109512f62458491104d12e62458491112912b6245849110990ff624584910ea1014e1fe80528547106443240fd854603f2255c489109d11de248847689530a343ed4421884220aa252c051094717742804187830e113a24ec48d0a01126e0bf845088e707e425b40a3814603321bcc2b108ed024604883788297012c0a54423874e11ca1f8c32907e1100e21184028223142c0884307812620020d4c283035109b61368306821f09ec08741c38506070a014c04900510fbe02f806312ba2f944ad806112a207d44a681f912ca132426083ee86bf02ec1af41dd870a0774235c07700320db21f7c45b08d601ba1d5c0630cb22efc332437b84de1392032c49d00c6017403285f1093618141d5837b0b3200ec03084750c0501962ff849b0c0a13d4277806300ba11fc30185f3094616f403281af06f617f41d3843307de181a251c49b0c0a018c030820d0c1112762f9847f0bfd126e23c85fe893309bc26f42f989ae0be224bc4d108cd0a8e05080fe80d701ac1518af0892710141e8448f88da227a239c323021511be2108829091220b2210c48d091620921fec3fd17bd014e1fe8a7100a629ca1fec42107f911a60b180d0888b1114010442d8a0a099e13384de882f102c1ea4089885210b427d406b823e0464546402d805a017409d806b01121b82104cb7916d211bc59f410b882e0cbc19a8baa813f042c2a8406b823e0224035401188160b9c005c20907a9002622c80930012027c005801101c10fc619083f0882f105c5ca446588f20d72079c0f3026d10ee1478500886b0c941988a568807100c5cb833d1731100e199840288470c74194832717491086193832906462ee220fca670632298220dca6514ba0c6c539441786762e62201c33517590ff61fe833906762eb21fecba9067a2eaa1f8c31b14b50ede21e844a876b11a4261846487670ecc577811d15290ece08f811915110ec61d88a391462046c51b43b1876228d408e8a3a8763047c08c8a32873f11e42244395872a2cdc59a845516710e561ca8bb108ae2eca1cac45908b62ef2045c08b0bbd0a7e14f8081810217821c9c28317910936126822e86fb10f423343798a4e163c191853c86ef0b3426a4373897213bc25e43698152035a1b3c2cd06d90d9602885a68243168c090436386260d421b0c3e917ed0d7e129820e86b308041ac435d887a11221acc41307f50d5e142848300e2079a172c2d505ca00821a2c28f05410d0e01f807a8683) (ReplayFast.packedGroup 6 0x35c07d4399974e2e741fc8b0a816b031405a42d184c209ec28782d084ff143c13f83988553134c24941eb97262cc422c8b8a83ab0f7457141a7850a01c424181ea826f032414185bb09a608c2089c3df15d5043e1ee8ae08207043c0d382250af61454134831503aa0fb40d38181021e134c28e813700f6089441d86df0d52019c354811310fe040c478418f884629c40c78baa84db08a45c941d58186069c08784d307a601141e8840b04c2075411282170a2a131c136827b0c1e15f401082db077e098418a8343044a044c448883b10461aa443f86df0752040c1544515821e131c13680c3034e060c3ed442388461454533413784f6030c1308bf5081a156c0ab8137014a17522bec57d0b260b4c2c7460f8446043a008c47f00210a5617083e909ba13bc278829483cb130c26283e903c900065bb8b6307422d8c5908b6f15b60004525460385ea0bc4300c47f076d092e18d824a8bff2e945d68317177117ce04b8095162917c658f8aad02362bfa028c48b00a1175e030805d00c62a7a1eec3dd07be0f6c5c243dd970e0f745c741e783ea079a25dc50509750c561408314848b07d40fb82448a5b14b444945798826104440c42298bae08a21e4c06100ba2a720ebc4d3078e0f242bd81d68adf0f641ed8ade8937131c268846286cb040c1b2410d89e613dc08642a18ade0a82086c21d096e0a1427984f702fe043424d42978af20782086c29700ae04322efc01d003203322e4cbe70b9117460bf855e8b9f173c2e845b5814e035a2d0c2910db103062d2888e816702cc06080208a2b0c8428a457d87d617c2275c48309d51476205857c830f098c0c3449780ba16d2233c4c10992127c2338be503fe0012240c2270b4111f626b8462883b120428e40999026207420a881a801b202c20e800d01311186285846087af05ac07e42f3857a0bca040c7570e5a02043ac85050eaa13bc2ef8743082a1d2c1eb835d092e1c241d7871f05ce0ef450e43d78eb2177c3a184150eaa1d3c24f848d1451020638f872d07ae1a3404083ed09b9054e23e8152810317cc37d85df0e8613643ac86ed082a02022f9c7570a761c7a1aac4d7076e067c1be411786aa045c1a9408182a202022f8c0c105c60f4a2f5c50709bd0da61b480a107a1153626b843d076e15342a245e589ae13722efc7570bb70fcc1378be0887307f40dc44078a16101c21c451b890209f410d851a8baf175c45684911165175e245848d115108a645888b9091222da086c1f90219053e114814e8ae70a0c2b9436586b60d92238c19d096d0d961b284708bab00cc07a456f8ade08f2259c28d0db112be25984af09f504be021812e85ff018c17f45d384c6101406183d10adb134c1e383c90ad9095612a8bf48b53162c3bc45598b4a226a247c823091e228a27ac01f0395106e13180d2882f106c28f81d905ca1562174c2e9082d069e13d81a684a7088412980bf04650106020803701f511ae140817d02710ffe42e841510f108061ad820107fd075e14181d688bf024c341407389e213bc039838e813b13442618244805f047c0174013813608ec0094029847600a460c809c88bb13c42d44381870211aa127c27b049d0006046800087070e0c633413d88ba117c26a40d189ea12fa041c13d0105003600680d0856b11f410e81e2813f027c15a44a989521ff21a2c3450fc60a2c3cd45d18f2e1ffc14587dc8b9f173c3bf82910f59173e147828d0ed5168e1a2828f051a1db22c3c5870b4517363be82910f55172e207838a8b93010c06645c7851a0a3c3b445c58f161f1c14587f08b871f2c3c8828b0fe516de282837a8adb15ec119451586460c5c530424b865a2ea20a3c21f037503fe07f814701ed01ae03585b68103020412543fb86b615b41fd449789ae0fd428a43b389e6137a085c32902150bfe1cd82fe823b0ecc08e42ed898e125a114c01f003a08a20c3c17d01a505ee24082ed030d0126220817b0091078e140817d03c5015e1c380568abb055c2ae4153850a054a2dcc17f0902112a03bc40b05ce0f3a017c29d005d00ce0198076890f010c1e741198902121a04fc5b9013e04622ddc40d07a904e612881388b73047c08c44a3969611645944345900a1ebc148878080a3128c0288470810302041a2411d823a29e22dbca7b157a046c561411d9582046c55d411995260464542409f823a2bb2012c025013d0cfe19f889c8b6b018402f8a82820b007c00e8229020916ce16283128b5f030c11b459d89de0d720a0c2650306154411784f709e605042254551898e13442a884de8587098c16145938b2e008405882308b1f2f0406183eb07a50b0e23c81830a3e2f4c22582330586010c0588020841f03241074573844215ca2c6c18b036509ae135853383ea06ca127c24f17e913fe22d845716c511a65f084e504b314141e2421184b203ba0eac40d03a9063e18e8ba280030f7c0004163851608f2009c163002611a20b7c071031d034e141858c817b09ec27f4091881a02f2024c47f0421011e26c8bc2801f0124623400181220c8c0b780d3001e000402344a58b2e070a243c17f076d048e14081228837112428f82e48797010c17842af81ae0894118421787ce124a005c47900160a0c0c182630b3503ce201841a801703cc20784790e460b9c005416181aa0922079c47901e6)) (q (ReplayFast.packedGroup 6 0x14091822b095e056c21c4123826e2122069c07b0836034c091805b05a1048e1de81d70245034e03d841b01a605ae1f5884881a70004288807b01a6061c20d81a905320ab4002816b0456121427d415b8066056a0b5c49f026e05aa168c3c306a50ab603d81a9098e0ab45f98367093e131c2a942ad80f6106c05a82bf055a048c26683be855b01ec05a82bf026e0fdc130c05b03e610e2125c3c3069d05ae1de82ad02d508de11b85c282470d340918822846f16a4148858b0f4d05b642c84ab10a9051e0b682608247051c29a812317460c7c5cc41478bfe092c5cf8321172d048e1958319175501ee03d812309a216e403d8123098e051c271823700f509b61fa8570846f0c540be824c83a7123c13640c187ee155c0608b8e828f01ec0be85af109101ee03d81d3038e051c16841d380020a640e982ed0282124c117c2290b0e127c4fc41d380f6074c000829905da09f40a08183046e08bc26384d10b0e0c9c24f822913f10c9e29f83cb057a154a176c07b038e0b4603d884903a70f9c0e942a78b8a1624146828f0ec5074e06182a68303173c057407b85a201ec0a080010b9e0bb414c82f703a5033e0c080ce85db0b4403d81410002173c14c82ed05ef0ae4057c9ab015e211217ac44317ca154a177c05b07ea0f5a063c5cf108e031c4f742ed846e09360758223837607bc0db41d3845e131c27140bf8002173a03dc2d1055e0b4416c822f09a20b44176822f044608dc05f82d100020a642c3884910ae072c408807b049a164a03dc3bd00f620e45938ab51682074c36942ed8a02212216cc27d10910b460008299018608c426984c705a20b5e2c380c113e50b461f683d109e213820a3c183028d0ab60d082ec85570c5c5c042a986420c6c5bf42a7855208c214dc27b16a50006000827d020614ac424427f8d4220fc3e28365106509ee1a385170a2905b60b68887082221ba130c16d112d03062d285590182097e208887482d70a240b5411d87620c9c08e424f87f229aa0c7c1ff096d03a60c780e9067a0cc419b8a5a81e703cc201843505a1087e127821f063a0cbc5c1424f96fe293c1918b7c831f03a40c78333065629c20c7ca6106722e8a0abc01d05e900060c782a704be063c000815704fe06ac069415780020a6c05d825f000209ec1278231044a055c06b80f8831f00041308509031d098613080010536143c0c7429b82060fda05cc0c90171075e11581d70511098600080bb0ab903a60748261065a0cbc539426194da0cd45dc422b881a103c144418f82ae02ec0c7421f94a20c5c5294001820600020edcbc115cd0236046834482d7042c411414788f2166a074cba5173e0cec52e40bd80860bd2000c00104f6098405e81db04c2143413d81ab05de0aac0ff821e817b0984000814700020a6c130822b17f602f4074816b10910a6e130850d04f608c4263842d031e05741fb829a831f098413d818f0559076e11b80e703b50a6e5fa829a855f060c42442a784c209ec5ec82f701d6131c5f740018002214c000814110890a6e15780fa849b11fc16c824c80030a6c000424189b60a9a04cc401013215e440f418f8462090407a408d88de0232085c10b031d0b46201841e833f067c2a242b3879a02e616b80b883bf0b9c1de41bf87be2d920aac4d1059d02be3e081bf0da1023625e882e80030004168827b04c207c41774025837e1b4a000c00104c20fdc2ab89de800309845ec82610682127c012849f0002098434f83c5011a2de45b883af0d32105434d408d8912316a000c2f9093e0004012c4b90a12098413d82f7098e2f8c11880e901d6036c1598b23149a2b740ef808d02762ac4012815480030f1c24f850904c209ec057831105ee131c5f1823101d203ac06d82b3078a077c00085f10a4611bc2ca43c78a12098413d83c7098e2f8c11880e901d6036c15980af078a077c18880010be2148c4178415102d0f1e284826109bd0eb608d8afa86e72d94595845916f50d16210882c84cf135c13342eb844a088c22782d905d6008205cc0b90461031e41883ad108102de06380b703b10bfe23c8bd2858f0c3c16383ce8173134c05c426984a209a2081c27b02050ba621f8482848309042da404b878e1472009c04b00250b8e02682fe8107024c041410384be0fc408141a78426069a169c4d30a3a02e611180b905d2165a13ec18304fa098c119822f01620dca13ec4d104460894172844c846b09f410d82348547168c1a2416d87fe104c15140af82da02bc11841d78192075a0a2c0c9050604dc11882e305a6165a062c7ef05161efa05ac0c5030205dc05a40c58506051411b80c50b2d02d614180b50b2e08c2296c2b502fa08740fa826303650b0e0c1850109a20b0a20dc18308350fc60c185ae8217042c1f88a57065a298a291c59f14920ca45ae45158a462202249c1830c011076086841c890f07cc0dc448385b214f2211c43d06fa0af42a2441785c2016c1f58363087e0f1c5f4437389ee105a0bcc18502f2008202bc05706e501e61888079154d0d1e296887681970f441a383d48173032c05c4227890e0f4205cc0b900410586113816084d306540bb81b684a70604129423584d20bba10fc21f046a0dcc23d83be8803026420984191029075e0eb83d085df143c17743dd87ce174a090c1210801040e061810287a7) (ReplayFast.packedGroup 6 0x540ab40c7874a0e8c5b0401b803600540c4404385c2010c22440c3899e05ec5e040b38a6e0ba4059801080db1054213806d09d1030626c84df09de0d741db84e7087a066c1be8481057a05e205fc2cb06e102ee011889d071d02de1f68bd6816b0fb428c40b18336149a04bc3fd0101023e04b808f149102be5c4845b165d027620c83fa81230b9c0ed400d8476003203dc26f017d01ce0f28294802700c4009404b891a0c0a021c4cf016e16ea010c83300ce1b4a001c4790221000600082630122088426d819b0482094c0b0844503fe118a000c00304ca050400080910ae61494012849f02da09ec5bc4001800609940a08001012211ac11084d90042030c129826d01620ddc27184e701d604bc13480728043000c04884d904ca0ecc5fa400380422124161800280430f74048800100060944025400380f60abc03d8849012201ec0218229093e11ac11082510042072c0014021832a110404e8175036207dc010407b8186010e0488251042a060c424809104a208540c18229093e000402182dd019101ce05a80728087102c05d40018002098c1af807a804b13642f5402181b203ba001c02513790006131807b00021364136826300f6000426c84e3008605dc131807b0002149406080cf008e0ef4058825302820a2411084d9048a127c07580db0492091c0ce80030ad6008408582cb01320824410404384c601ec00080c70271000606782af000202bc13e826300f604e427b80cf0182034c02182fe81a7033c114827f10a5033e06180c184c601ec5fa84f306ee098c03d821503060004057c0c1015d03262478a2c818f13cc1bb40c189522292021c043020d012e061821517ea13cc025820f08f600042bd80d502be03d40d081ab031e03ba04ec1ed03e202740ba40bd8246171c2e640af914220ec44f88a5040621fa048c26300f7024402d807b0306088a03dc07b09f2024402d80bd05060bbc4244091815e0b0c04881c7018d024604880af000201ec14c8281018205045f984c70b9e032417b8232819301ec06080af01c608b412640c18122000414c80c0818f024442440bf87da038a048c0c300f613e4000856d07ba0f441f68090815f01ec14184f9015e016c05e82ef05b102f606183eb06d203ea05ac2cb004102be05780b500f613cc1f984e4816b02d40008299045d02d605780b5017a060c42483dd015d02f605780b500f613dc1db8849015e030c11984d3042d02ee2b683d4817302e4148828f0f4502e63b0828d0ee902be00080af0306173c14c829a815f01ec27b80b9015e08cc26882eb00f602bc11980b905a602ec24f84c700020a6427985cf09be074a05dc4f309ee099c1db8848815f000414c80af0186127c05d81410aae0fdc1148587172102ee03d80c300020a042e780bb017a13d40c340bb817201ec140828309f213dc05d8c65078a0e4205dc001015e030c2e78299078a02fc40740af800201ec279826701860a642ab83f709ee0edc05740b980f613cc05c80bb017205041de80010532030c06340bf8622087a05dc565046502e6000809185320b5a03dc07b0352024403d8409044a02ec0ac8115026102d62838266815f173c5a8409180f602d404880af02fa087429982b4815f024405c80af05aa0bfa057c07b00020a6405c801f039602fc0a280ae817f01ec05c8001028a0a9a05cc0910a5a000403d809102d6002c41180cf0b0e0a6405f82bd0582034c424822b01920f44159815b01722e4c5c5832914a902fe09b82ff02d6212205cc8a5113e1244450409180020a6403d809102aa13d417480bf0172060205fc09100f6055417484f500020a6409b80af01220ba405f402590a600943e24187853202ba0b6c16d095a132a0aac17d034d034e1dd81a88123024416482bd089a01ec09b8001003e02fc0c38299039602ba048c09100f605540e180d30122055403d83f50387007400f82e5028a212209ac45708aa2cb2048c07b083601ec0008299026a00140aa82c104560a240648315090a13ec048851082ab04d403d81a909a6055209ac2bf026a016c12541358386050403d82bf026e00041de81348387075c03d40d381a6138a09ac2990b9e203c09a82a916fa0cb45c1413597120aac5c640cf80020a6403d80cf026a00140e1840f016a0af409b81e308f60e4c258838a83c7000415e8299093e0c241e285cb09de099c060c5870181070e03d80b500f6033c15e81fd026e070c0f180e317e6131c11880eb090d078e16482bd089a21220e1c1fd00f6070c24f81f904ce2f5c0f981b909de078c05d803301e211720e1c07b019e0af409b80010532127c2c38309018104d616280b4819f000414c807b019e103c0e18005026a11ec15283930962172c05c80b505d2212209ac07b026a127c26b849f016a110c2a9413580020a640e1800500f6033c2078511072609841c481a90176089409a426180f606a426984d1059e02d20e1c0cf00f6070c130854909822fca130c07b016a075e15f8137083621220e1c07b016a007424f81fd0386075c26b82f483af000428884670725070e2078385017604d20b5cbf301a7131c0e140cf81a60504156807b019e06a426984c709a202441368289059e1292091c7d70ff60a2c3ca40d380f6106c069826103ae048a069c00100f60ab4069841b053205ac0c380bb0836))) (q (q (ReplayFast.packedGroup 6 0x1c400286250c160a3c4f540058076009c0388299000a017c031805d00c202ac2f68611051609d45828ab30aee04ac0968017039e1a1c28282b70cf102ae01380710532018c14689ea80e3017c30986390c5e18342e0807f0bc216843154027804e02ac0fc803b015607d402f805d0572072c0b9847d00de16cc06080710186038422d8381150101c60e5817303ee017c02e8a91160e02fc0ee838300e2113c20a867881c307dc0f681f500be0174061845b15022bdc5798af503ba129c27e84bb0d0d030e0e5817303ee017c02e8a89160607741c184fd089e19e2060cb1115f2116c58640bf80be018c030862f0ce202243368379047d02ae02f8061129d00ee03180ab00ba00ec48240ab8076030c055805d00c207fc54d812f00c2017424b8c0914fa2a841b583c907be01c2055c03b092e017403088fb018207c414c80ab06ae136405f40c180ba00ec0308aa31542030454d40c383f207dc013803b00be01745478a91150e030627e80710ce2104433440718c5619741468618807701c401d83ef0a0a054c329807100760fbc2828153028a192c314805f00c607842d5807f00c208fc30b407180e2030433880e90c91030606180710182197c07684190ca9030603180c10c7e0d6432240c381e619ba01ec0010bdd00ee02f806300c2030c282803b0c5e19b4337867101120834158823e807701c4070803b0c6e188c038805f00c200f43438649035e16641058278807b017c030823f0aee01fc01e85e1096603d40d7865a81eb01c431e40f380be018c03086370d0e188c3338297047d03b602f86410cda19bc33882010cbd03a602f806300ba1a1c334865d0346070436a40c180c601740d180c10b322fac1d5403b80be018c02e806103461664105803b0c4218d411f86848077018c02e81a30b3200ec030847481c3017c03180610c4e191c3248645041a16fc03f823f0c29030e096828501c2030c27d40e180c601741f780e1004e241a070c3ef00e230ac07081f70b5903861f78c0900c224cc42f89b881a3034432880d10206181a068c001038a0fb42fa40c380020192060c06300ba018410281a2817b000430340a38056178a04fcb4316960a7458b405380a62f3c074408b80021caa043c0010eb50206000804880eb0ebc1f1807480f30f8c1d7806c8097141c03c404588f2141402584650a9a0b6c022405788f205fc2e8841d021a08740f481f900ad01ae000870480931d1c040873f0092086c28d817f04d5012e26b850509be01ac2b040498e7e01243a0811901010126024804b0e8e114c04085250e8a1cfc23687490e06025c275808a80971d2402486f90112012c3a386eb087617642ba8273037a0204137873f083a05fc3a2822308da016c381404b81121be43758749051e012404085fb0bfa123424a845701f60a3c0e681630542021c09f858508be1b3a024c747028a027c3a2874901021cfc039870301461774290804b0e1e102c02482e7018613b2051c09f0e8a1d2437c849d0111027e03d814481031cfc3a3809f01021bac04ec25b018102063a48081013a1d143a3809f05f2044414f86f8813f1d1c1378741013a1d140408489093e279204ec14500f61d1a021c4790086002a045c7490e1e0204394809d0e65022600086ee80f3142405e40758916022a035c2e901e9000e001803387ce0fcc06d401580021c32001c03302aa142c00c80d1086e00542028003024a01ac2af83cb01fd01ae0c28032806f169c225403388f200cc22481250a16034421b840502aa0bc415e840900ea000c00085b70b9203dc0c8870d0d1e047403540338a16034421b8125080a11e40aa81070006130c21f843d088e137418680f31021000e0aa812501a211e428580030896157c26484d1098600e40a18021880a144a001c12501a2142c0d581a1035a05fc0e38033000613e421b80ed07ce039428580d108f211cc092836f02aa264c00585d7006e00845898a99023e2b12010c16700422a945498aad155229fc049813f073a15fc1ef80e108a601e201bc6b10d4e1a74345835b15522cec0e88b44800711e428581ab02fe11cc0928033035a071c25b836f01a2000c044803701f2064404f81910d621a9c34e81ff06b62bf459d8b4d04e21a5201bc155006e142c0d58001035a071c0688089086e1014001817f024a00cc0d085df0b92028c232830d02361a3c4c9810b08b201e41d68b1682172c040858b208113142c23c81ab097e06b40d0812501a210a4072808918ba048a0aac0d10319049620380d181a2142c23c842f0969034623c80d108c20b340aa84790a1610c409281ff0b6212da0aac15902ba00040868286824b11e428583b90856048a041c0630736020a00fc01f00320622022c4d706ba0edc26f8355008a04920a2c0010e3105060fe84708273264c27f8372826f128c5aa4083860e020c2b440038006002a098c0010e3504be0f981f906ad01de02480c307ce01da028c35b00a1048e2d684fa823700043a9410f96f206fc56e40cf819e043a068c2190a160344219408b882a022c294411580020202056c4cf09a202b2088c6f90e8a081c35b410b82362aba07dc23d0b06140a07ac43d09ae067a077c3d907be2ba205bc26f016d036e000872281b32ccc1ed8ad281ab0c3407940d380021d32002c2990009033e2b781d48193) (ReplayFast.packedGroup 6 0x1401f4059806201ac0728ad701d62b3c0788b1b005e0c442298029007f07c45a740318b1a00ba016c023005e062c01f8015800601ac0118b5d07da2dbc03f803108b201d407280eb01e20164555808b16b22b5c5678b1b04ae00541ba802c807f06cc0f983b4805f264c001803f005e135c0cd8b6f13ba000403c8b5900ea2d740a7830a80f3000c26b819b00d601641f689dd00020414301402f807e06945a3806b01e22c6c0728ad7027603ac567809b005d00c6001806b07da09dc0118b5900ea2d72017c00301262c940188b6f00d60fb40fa8311167a2d740b2807505c62d645b3827703f62aac0178b4e807f000c524806b07da2dbc00b807106222d6426b80350512042424c803f09de13c405d406b80062f5c03c8b6b179e2d640358b6e80f32dac5ae807916dd002e0058bcf058d01b6036852b000501b600182f9000607141f08001013a1c5438d871d000e1c84392806d01060122036c06f00d9020e182800280f7006c111407780f6020c03b809f14ad01ee0448a610146299a02fc07b010a017c0568071010e28fa056cb9b07f22c2202fc08300ee017a042c085010601dc52f408594de01c45d0407b80f60e6404280b6811302140448b98815701fc00b8a46813b14ec001401780fe005c5b140438006135c18084230b39005e0418b5c8017000c278837a8007002c000802701a6036c04e80ad0086034c00180ab0e261d7400b80b312160d0c23240ad813a1cc438980ad0eb902ce06980030156046c2978114815b1d6c2a18114813b036c05980d2808f097402383770a0a027452580ad16c60f1403f40ad86ee141412e8519008e0f145b7808503262d6a04ec37709e213bc12e80b5015a01fc05f8a471492008c03b8a45057a02745e740bf86ee13c4277825d016a01c40418b5916ba0af41878023013b02fc1c6803f013a042205fc133076e0a22056c04704b20dda03fc0ad00fe027c52440ad815a292a046cb49011a2d2a05bcb0f17760fe45da408794d20fe4537400b8002002a03dca75049e2902033c067016e01ea033c06701a60b9c17083c080cf019c04380bf077d021e17380d280f701ec04380bf85c2034a043c07b01a60b9c04383be80f701ec04383c5010e02ba05ec2e103bd02be02683c2810f021c17085db01a5021e2ed811b01a6000c0228086815b02245b740ab8a72097c44d401585f60052051c3170029027e190801481330c7c00a408d863a0052044c32300290216197801481070cec00a407f8652005203ec337002901e6192801480ef0cb400a407586360052038c335002901be1d7801480d70cc400a405185fa0052010c3a10041010e003804280171d34379875d004e002c3ad806b009208d43ae806f0e261bf41468051022901be03780770e4501be005875b0eba0124013806b822a1c8c2a78713009a005403a87308027004c037806b15c901be22a80ee8027004c57283db175d01ae06c83db08ae2eb2029c053002901961b1806480d30ea400a40678006034a032c0d50029018e11c80b90189018605681d880bf28f41fc8a5880af000437b404d809a0fa41b084c509c609bc026c0010e9a0b7c20b402b96c603bc5bb40278002009c02b854b0055009e39b80270e4e013400a802b0e6a001c39c80790bb6012202bc02b07da1c5a026c735005601cc38b404588da005201ec32b002b000401e8015016e1c0201ec03d00021c1a01ec03d08a6023424f801504de279201ec015000e01aa01dc03b009100860a483df0079004e1ec81128023033c045805f03d5001e10c8505000611e425f85250b6e015c1a580eb0b220044137849901e2039417480451796130c280839f031e05041bf8021000e027c0094021800e000c250804d132601840108099028e0bf411b813680432d4c58f8ad9004200a2030cac9158e2afc56680831595015e23c826f0a0a06e40a081ba8017107410e817f00ae07d40da800a80bf04d4057401380021bd2002c0050025003e002800e80bb00140a54055800a037a01ec00500f900ee2aa8580806b0c0427783b68057000439d402780021cf2010cb7708b22d8200bc7130d1e019c35c400581a200f400b8005000217a2002c02100ba01840008027000a073c2b3805500560122002c027000202f400280650092181405185050b6e02141f0860906da17da013c5db017900860028070802f005c32980bd0076005c3388507000a179c334805f00c60174090814d0041005e01d80270cbe0344317805f01120a3400b4027804e16fc03f80d100be018401a862d047e186a01ac0270b7a01a40e44027817a141c0318061004e02ac1068477006a01bc00185e507ca193a055c05f00c619941218658806b018c0308034804f02f40318061004e19d401ac20d08ee19dc01a806e804f16ac03f80d100be018405580270c6902ae031806108ee0464037403b800a01c4068805f00c6017401d86690c720544090403b8002017c031803b0056151c5f581e10bf101c600085e2807703442f74027847e1882002c0bd01a2176c00240178ac61952002c00504b6005c002802700be018c02e8aa915fa04ac09482550bdd005e002802700c6017403080170076096c5548b3b024e2c6414e81ed168900ee02f806304ba2bf200bc06300c2005c0fb825b1675005e031825d1699001601380630532)) (q (ReplayFast.packedGroup 5 0x1c000872f002e007400fc01b000e002c03783c50009007600d80070016219c3c6848d008a0a3c5aa81ff16f5006e00480150261005e027800880230234521400b8066002600d8017098a00fc278807500120014008800100161c541e7834901f9002e00580010e36006c00b84c5007e13c403a8009000a002c02680cb079e089c17980a100ce00aa00dc00900d60012004c3a70012015c00d8bcf003a01f404c8b62803b015c00d8bcf16be027c5ba401b874e004400d8b1d16e605c421280808037015c01e809906222d5a00cc04900de1d42008c05900ae020c00d801f001202bc03a808300ae0164008801b003e002400080290b660cfc03283c3003a00640b780cd07a500a602c808300ae006c00f80090786020c02b80590022006c00f800906a20e1c01f84ef09e607a4014819d03cd00a610981b8803f0f14029401b802e00fc26284f100160004014401380760012008c01300ea002c02b8001003607bc01b801106220c4c02d801f036d00de00080dd00f6035a00dc0750016000401b801b01ae0004005801f00ea015c020818902d206e402d830f002100de0008017098a00fc278800b037600a607383d10e35004e02b8083093d002e03a8029007e13bc00b84c3006e112428f805900ae020c03180730122002c05e80050026012c034804680c701d403c802913a9004e5a5809916a10046014801100fe02240098394808f018c04287888007011c001406380da018a003c007000500d601a80028097012c0014025804a000a047c301000502260368236810f2fcc001408580da02e2041c0e3000501ce039800280ff01b4151407980da0a9a03ac519000501c62a8800280d711a4001405997c2000a02bcbd70005013e1fa8002807f1394001403189b2000a017c4d7000500b60368056805301b414c402189be000a00bc4e3000500561f68002801f09bc00140098012000a002c003000a00261fa805b0a82045a002c0030012011c0078b5d000a2d1c01f8009047201ac07280eb15ae2b3c04d802116d9003e004823900d6008c5b38005168e00fc00a8a4901ca03ac0788ad7159e2c6c04d813b001e0e745b64015800600240278046801301b4018899300d600bc07280eb01e22b5c5678b1b0012114c0148299169d0026035802f01ca2b5c0788b1b02762dbc0028b470062264c00a831116ce2d741cd802d001100160018031000a01ac1f681ab14922dbc00b807116b22f3c15e80430a6100fe035808f012603c458d4031800a0684017ca4916de005c038889d16b100b61ef8b6c800b00bc0c581b7005a2d9c592802f00d603940758ad7159e00c402c8b5d0576) (q (ReplayFast.packedGroup 4 0x3c44c98311078a04e4002808b021e002c063809500aa04fc09d8ad8801b001c0048003809e000a000c0070012013c0068003000e00c40048015000203940d2824900e21c6a006c007032e06ca005cb17163e0f7c56840078012002c00a80070261002e0048033009e0f14004804f00160c4400980aa801700440048033002a013c009800b008600341e280d7000a032403b400d801600240528011009e010c019801500260f1400680d6802307ec00580d70016002400b802f0042139c00a804f0026029c054813d09aa10f406480790021005e0048033009e004c18883c50155004e00580e50011003601180c900be009a005c0170036007c00d8013003a001c0058009005206ac0d080f106220f14002802d132600ac1cb801900a204dc56a85f3001a017200cc00b0036001c0008018805b004c01481a10016006c003800103fe04e400c402b96ee027c5b04029862202ac00d800700160f12009c01b002e001c00583c50016002400a801b002e001c00080050026012403788588027002400d80350026088c075844b08a200e40038061020200740008027012e0a4a009c0170036002c003800108fe0ef4009401d805a005c00d801d003f023c277843d089200bc0cc8422803b022c00d80070016002400e886b10e6013c00f401d8036) (ReplayFast.packedGroup 1 0x3c0038025000e0024001800100120394003819b016208440ff849a800300040038031010e127a000c0070062021c004804f0472000400680e50342))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19389 : (runProg 6 (evenMask 217) (s19389,get4 s19389 0) p19389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h87 h93 h107 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u23 := (R u87 Z1129 87)
  have u111 := (R (R (R (R (R Z2453 u79 79) u103 103) u107 107) u109 109) u127 127)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s19389 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5643 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z1177 87),Z6616,(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R (R (R Z2320 u41 41) u46 46) u61 61),(R Z4295 u26 26)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5827 u50 50) u109 109) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u126 Z1544 126),Z6919,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u126 Z2816 126),(R Z4707 u127 127)⟩,⟨⟨Z599,Z6068,Z599,Z599⟩,⟨Z1787,(R (R Z7360 u28 28) u116 116),Z1787,Z1787⟩,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z5353 u26 26) u42 42)⟩,⟨⟨(R u84 Z904 84),Z6356,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1954,(R Z7774 u116 116),Z1954,Z1954⟩,Z3610,Z5438⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5694 u50 50) u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1265 121),(R Z6684 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2427,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5858 u50 50) u60 60) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6979 u111 111),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2878,(R (R Z5019 u42 42) u60 60)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6136,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1824,(R (R Z7451 u28 28) u116 116),Z1824,Z1824⟩,Z3335,(R (R Z5379 u26 26) u42 42)⟩,⟨⟨(R u84 Z999 84),(R Z6440 u111 111),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1995 7),(R Z7809 u111 111),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3689,(R (R Z5508 u60 60) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5768 u42 42) u50 50),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1379,(R Z6777 u116 116),Z1379,Z1379⟩,(R u121 Z2542 121),Z4527⟩,⟨⟨(R u76 Z481 76),(R u58 Z5898 58),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1694 65),Z7075,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2954 121),(R Z5224 u93 93)⟩,⟨⟨(R u7 Z716 7),Z6220,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1846,Z7655,Z1846,Z1846⟩,Z3427,(R Z5398 u26 26)⟩,⟨⟨Z1041,(R Z6496 u28 28),Z1041,Z1041⟩,(R (R Z2079 u72 72) u103 103),Z3821,(R (R (R Z5545 u42 42) u50 50) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5794 u60 60) u107 107) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u76 Z1432 76),(R Z6861 u116 116),(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R Z2660 u116 116),(R Z4631 u109 109)⟩,⟨⟨(R u76 Z579 76),Z5988,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1752,Z7261,Z1752,Z1752⟩,(R Z3120 u122 122),(R Z5303 u117 117)⟩,⟨⟨Z811,(R Z6284 u111 111),Z811,Z811⟩,⟨Z1888,(R (R Z7751 u28 28) u111 111),Z1888,Z1888⟩,Z3521,(R Z5420 u93 93)⟩,⟨⟨Z1123,(R Z6556 u28 28),Z1123,Z1123⟩,Z2242,Z3886,(R Z5578 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5649 u117 117) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1198,Z6632,Z1198,Z1198⟩,(R u126 Z2390 126),(R (R Z4311 u26 26) u127 127)⟩,⟨⟨(R u7 Z336 7),(R (R Z5832 u109 109) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1553,Z6925,Z1553,Z1553⟩,Z2826,Z4932⟩,⟨⟨Z621,Z6084,Z621,Z621⟩,⟨Z1794,Z7372,Z1794,Z1794⟩,(R u126 Z3303 126),(R (R Z5359 u26 26) u117 117)⟩,⟨⟨Z915,Z6380,Z915,Z915⟩,⟨Z1969,(R Z7780 u116 116),Z1969,Z1969⟩,Z3620,(R Z5463 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5701 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1282 u93 93),(R (R u58 Z6705 58) u111 111),(R Z1282 u93 93),(R Z1282 u93 93)⟩,Z2491,(R Z4431 u42 42)⟩,⟨⟨(R u65 Z428 65),(R (R Z5864 u60 60) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1653,(R Z6995 u28 28),Z1653,Z1653⟩,Z2897,(R (R Z5045 u50 50) u60 60)⟩,⟨⟨Z683,Z6168,Z683,Z683⟩,⟨Z1828,(R Z7588 u28 28),Z1828,Z1828⟩,Z3357,(R (R Z5383 u26 26) u107 107)⟩,⟨⟨(R u84 Z1007 84),(R Z6456 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2041,Z7823,Z2041,Z2041⟩,Z3739,(R (R Z5513 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5777 u42 42) u50 50) u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1391,(R Z6843 u28 28),Z1391,Z1391⟩,(R (R Z2607 u116 116) u122 122),(R Z4551 u127 127)⟩,⟨⟨Z485,(R u58 Z5918 58),Z485,Z485⟩,⟨(R u65 Z1701 65),(R Z7128 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2958 121),(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R u7 Z723 7),Z6236,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1857,(R Z7733 u28 28),Z1857,Z1857⟩,Z3452,(R (R Z5402 u26 26) u127 127)⟩,⟨⟨(R Z1049 u23 23),Z6512,(R Z1049 u23 23),(R Z1049 u23 23)⟩,(R u121 Z2119 121),Z3830,(R (R (R Z5551 u93 93) u107 107) u109 109)⟩⟩,⟨⟨⟨Z268,(R (R Z5800 u60 60) u107 107),Z268,Z268⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6869,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R Z2664 u116 116),(R (R Z4647 u109 109) u127 127)⟩,⟨⟨(R u76 Z585 76),Z6012,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1756,(R Z7288 u116 116),Z1756,Z1756⟩,(R u126 Z3197 126),(R (R Z5309 u117 117) u127 127)⟩,⟨⟨(R u65 Z840 65),Z6300,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,(R (R Z7756 u28 28) u111 111),Z1897,Z1897⟩,Z3545,(R Z5424 u93 93)⟩,⟨⟨Z1127,Z6576,Z1127,Z1127⟩,Z2282,(R Z4191 u26 26),(R (R Z5585 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5670 u42 42) u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1207 u20 20) u23 23),Z6652,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,Z2402,(R Z4367 u127 127)⟩,⟨⟨(R u7 Z341 7),(R (R Z5841 u50 50) u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1566,Z6931,Z1566,Z1566⟩,Z2836,(R Z4968 u93 93)⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),Z6100,(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z7396 u111 111),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,(R Z3315 u127 127),(R Z5370 u26 26)⟩,⟨⟨(R (R Z942 u20 20) u23 23),Z6408,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1976,Z7793,Z1976,Z1976⟩,Z3649,(R (R Z5480 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5711 u42 42) u50 50),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1337 u122 122),Z6713,(R Z1337 u122 122),(R Z1337 u122 122)⟩,Z2500,Z4451⟩,⟨⟨(R u76 Z469 76),(R (R Z5868 u60 60) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1657,(R Z7000 u28 28),Z1657,Z1657⟩,Z2912,(R (R Z5052 u60 60) u117 117)⟩,⟨⟨Z701,Z6184,Z701,Z701⟩,⟨Z1832,Z7604,Z1832,Z1832⟩,Z3382,(R (R (R Z5388 u26 26) u60 60) u107 107)⟩,⟨⟨(R u84 Z1017 84),Z6468,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2052,(R (R Z7830 u111 111) u116 116),Z2052,Z2052⟩,Z3759,(R (R Z5517 u93 93) u117 117)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5783 u42 42) u117 117),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1422 84),Z6849,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R Z2612 u116 116) u122 122),(R (R Z4583 u42 42) u60 60)⟩,⟨⟨(R Z515 u12 12),Z5956,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1712,(R Z7192 u28 28),Z1712,Z1712⟩,(R u121 Z2962 121),(R (R Z5271 u42 42) u50 50)⟩,⟨⟨Z774,Z6248,Z774,Z774⟩,⟨(R Z1868 u116 116),(R Z7737 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z3471,(R Z5409 u26 26)⟩,⟨⟨Z1079,(R Z6528 u116 116),Z1079,Z1079⟩,(R Z2185 u122 122),Z3866,(R (R (R Z5562 u93 93) u109 109) u117 117)⟩⟩,⟨⟨⟨Z293,(R (R (R Z5812 u60 60) u107 107) u117 117),Z293,Z293⟩,⟨Z1461,(R Z6876 u116 116),Z1461,Z1461⟩,(R (R (R Z2740 u49 49) u54 54) u61 61),(R Z4671 u127 127)⟩,⟨⟨(R u76 Z590 76),(R u58 Z6037 58),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1760,Z7303,Z1760,Z1760⟩,(R u126 Z3202 126),(R (R (R Z5336 u26 26) u93 93) u117 117)⟩,⟨⟨(R u65 Z849 65),Z6316,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z7762 u28 28),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,Z3575,(R (R Z5429 u60 60) u93 93)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z6584,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,(R u76 Z2286 76),(R Z4267 u26 26),(R (R Z5616 u42 42) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5679 u107 107) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 (R u84 Z1215 84) 87),Z6672,(R u87 (R u84 Z1215 84) 87),(R u87 (R u84 Z1215 84) 87)⟩,Z2413,(R (R Z4387 u93 93) u107 107)⟩,⟨⟨Z387,(R Z5851 u127 127),Z387,Z387⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z6972 u28 28),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,(R Z2849 u23 23),(R Z4993 u107 107)⟩,⟨⟨Z653,Z6120,Z653,Z653⟩,⟨Z1820,(R Z7447 u28 28),Z1820,Z1820⟩,Z3322,(R (R Z5375 u26 26) u42 42)⟩,⟨⟨(R u87 (R u84 Z950 84) 87),Z6420,(R u87 (R u84 Z950 84) 87),(R u87 (R u84 Z950 84) 87)⟩,⟨(R u7 Z1987 7),(R Z7801 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3671,Z5500⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5736 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1341,Z6733,Z1341,Z1341⟩,(R Z2504 u111 111),(R Z4467 u127 127)⟩,⟨⟨Z476,(R (R Z5872 u60 60) u127 127),Z476,Z476⟩,⟨(R u1 Z1666 1),(R Z7058 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2927 u116 116),(R (R Z5206 u26 26) u60 60)⟩,⟨⟨(R u7 Z707 7),Z6200,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1836,(R Z7631 u111 111),Z1836,Z1836⟩,Z3388,(R (R Z5394 u26 26) u109 109)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z6484 u111 111),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2070,(R Z7844 u116 116),Z2070,Z2070⟩,Z3803,(R (R Z5531 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z5787 u42 42) u127 127),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6857,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2623,(R (R Z4607 u107 107) u117 117)⟩,⟨⟨(R u76 Z574 76),Z5972,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1744,(R (R Z7254 u28 28) u111 111),Z1744,Z1744⟩,(R u121 Z3048 121),(R (R Z5291 u109 109) u127 127)⟩,⟨⟨(R u76 Z797 76),Z6264,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1873,(R Z7743 u28 28),Z1873,Z1873⟩,Z3503,(R (R (R Z5414 u26 26) u117 117) u127 127)⟩,⟨⟨Z1103,(R Z6544 u28 28),Z1103,Z1103⟩,Z2194,Z3882,(R (R (R Z5573 u50 50) u93 93) u117 117)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5818 u109 109),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z6894,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,(R u126 Z2809 126),(R (R Z4691 u50 50) u127 127)⟩,⟨⟨(R u76 Z595 76),Z6052,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1765,(R Z7329 u111 111),Z1765,Z1765⟩,(R u126 Z3209 126),(R Z5345 u26 26)⟩,⟨⟨(R u84 Z894 84),(R Z6340 u111 111),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1928,(R (R Z7767 u28 28) u111 111),Z1928,Z1928⟩,Z3595,(R Z5434 u107 107)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R u58 Z6597 58),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,Z2310,(R (R Z4283 u26 26) u109 109),(R (R Z5631 u109 109) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1182,(R Z6620 u111 111),Z1182,Z1182⟩,(R (R Z2321 u41 41) u61 61),(R (R Z4299 u26 26) u117 117)⟩,⟨⟨(R u7 Z306 7),(R (R Z5828 u109 109) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u126 Z1545 126),Z6920,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u126 Z2818 126),(R Z4709 u117 117)⟩,⟨⟨Z609,Z6076,Z609,Z609⟩,⟨Z1788,Z7363,Z1788,Z1788⟩,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z5356 u26 26)⟩,⟨⟨(R u84 Z905 84),Z6360,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1957,Z7777,Z1957,Z1957⟩,Z3614,(R Z5439 u117 117)⟩⟩,⟨⟨⟨Z35,(R (R Z5696 u50 50) u60 60),Z35,Z35⟩,⟨(R u121 Z1270 121),Z6688,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2459,(R Z4411 u93 93)⟩,⟨⟨(R u65 Z418 65),(R (R Z5860 u50 50) u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6981,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2884,(R Z5031 u109 109)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6148,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1825,(R Z7452 u28 28),Z1825,Z1825⟩,Z3351,(R (R (R Z5380 u26 26) u42 42) u60 60)⟩,⟨⟨(R u84 Z1001 84),(R Z6444 u116 116),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1996 7),(R Z7810 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3733,(R Z5510 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5772 u42 42) u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1388,(R Z6839 u28 28),Z1388,Z1388⟩,(R u121 Z2547 121),Z4535⟩,⟨⟨(R u76 Z482 76),(R u58 Z5902 58),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u65 Z1695 65),Z7078,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2955 121),(R (R Z5227 u93 93) u109 109)⟩,⟨⟨(R u7 Z719 7),(R Z6224 u111 111),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1849,(R Z7690 u28 28),Z1849,Z1849⟩,Z3428,(R (R Z5399 u26 26) u117 117)⟩,⟨⟨(R Z1044 u23 23),Z6500,(R Z1044 u23 23),(R Z1044 u23 23)⟩,(R (R Z2080 u72 72) u103 103),Z3823,(R (R (R Z5547 u42 42) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5796 u50 50) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6864,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R Z2661 u116 116),(R (R Z4633 u109 109) u117 117)⟩,⟨⟨(R u76 Z580 76),(R Z5992 u28 28),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1753,(R Z7262 u111 111),Z1753,Z1753⟩,(R (R Z3121 u116 116) u122 122),Z5304⟩,⟨⟨(R u1 Z814 1),(R Z6288 u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,(R (R Z7752 u28 28) u116 116),Z1893,Z1893⟩,Z3524,(R (R Z5421 u42 42) u93 93)⟩,⟨⟨Z1124,(R (R Z6560 u28 28) u111 111),Z1124,Z1124⟩,Z2247,(R Z4059 u26 26),(R (R Z5580 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5651 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1202,Z6636,Z1202,Z1202⟩,(R u126 Z2391 126),(R Z4315 u93 93)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1554,Z6927,Z1554,Z1554⟩,Z2827,(R Z4935 u60 60)⟩,⟨⟨Z623,(R (R u58 Z6089 58) u111 111),Z623,Z623⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R Z7375 u116 116),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,(R u126 Z3304 126),(R Z5360 u26 26)⟩,⟨⟨Z917,(R Z6392 u111 111),Z917,Z917⟩,⟨Z1971,Z7781,Z1971,Z1971⟩,Z3642,(R (R Z5472 u42 42) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5702 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1322,(R Z6708 u111 111),Z1322,Z1322⟩,Z2495,(R Z4435 u107 107)⟩,⟨⟨(R u65 Z430 65),(R (R Z5865 u117 117) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1654,(R Z6996 u28 28),Z1654,Z1654⟩,(R (R Z2899 u54 54) u64 64),(R Z5047 u117 117)⟩,⟨⟨Z686,Z6172,Z686,Z686⟩,⟨Z1829,(R Z7596 u28 28),Z1829,Z1829⟩,Z3372,(R (R Z5385 u26 26) u107 107)⟩,⟨⟨(R u84 Z1008 84),(R u58 Z6457 58),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2042,(R Z7825 u116 116),Z2042,Z2042⟩,Z3741,(R Z5514 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5779 u42 42) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1392,(R (R Z6846 u28 28) u116 116),Z1392,Z1392⟩,(R (R Z2608 u116 116) u122 122),(R (R Z4559 u42 42) u109 109)⟩,⟨⟨Z486,(R u58 Z5930 58),Z486,Z486⟩,⟨(R u65 Z1703 65),(R Z7130 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2959 121),(R Z5243 u117 117)⟩,⟨⟨(R u7 Z725 7),Z6240,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1862,(R Z7734 u28 28),Z1862,Z1862⟩,Z3456,(R (R (R Z5404 u26 26) u50 50) u117 117)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z6516,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,Z2164,Z3832,(R (R (R Z5558 u93 93) u107 107) u127 127)⟩⟩,⟨⟨⟨Z269,(R (R Z5801 u107 107) u127 127),Z269,Z269⟩,⟨(R u84 Z1438 84),(R Z6872 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2665,Z4655⟩,⟨⟨(R u76 Z587 76),(R Z6020 u111 111),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1757,Z7289,Z1757,Z1757⟩,(R u126 Z3198 126),(R Z5320 u26 26)⟩,⟨⟨(R u65 Z843 65),Z6304,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R Z7759 u28 28),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,Z3546,(R (R Z5425 u50 50) u93 93)⟩,⟨⟨Z1128,(R u58 Z6577 58),Z1128,Z1128⟩,(R u76 Z2283 76),(R Z4197 u93 93),(R (R (R Z5586 u60 60) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5672 u107 107) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 (R u84 Z1209 84) 87),Z6656,(R u87 (R u84 Z1209 84) 87),(R u87 (R u84 Z1209 84) 87)⟩,Z2404,(R Z4371 u93 93)⟩,⟨⟨(R u7 Z342 7),(R (R Z5842 u50 50) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1569,(R Z6936 u28 28),Z1569,Z1569⟩,Z2839,(R (R Z4971 u93 93) u109 109)⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),Z6104,(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z7424 u28 28),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,Z3318,(R (R Z5371 u26 26) u60 60)⟩,⟨⟨(R Z943 u23 23),(R u58 (R Z6409 u28 28) 58),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u7 Z1981 7),(R Z7796 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3651,(R (R Z5487 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5715 u42 42) u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1338 u122 122),Z6715,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R Z2501 u111 111),(R Z4453 u117 117)⟩,⟨⟨(R u76 Z470 76),(R (R Z5869 u60 60) u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1658,Z7003,Z1658,Z1658⟩,Z2913,(R (R Z5053 u117 117) u127 127)⟩,⟨⟨Z702,Z6188,Z702,Z702⟩,⟨Z1833,Z7614,Z1833,Z1833⟩,Z3384,(R (R Z5390 u26 26) u109 109)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z6472,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2053,(R Z7831 u111 111),Z2053,Z2053⟩,Z3762,(R (R Z5519 u60 60) u93 93)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5784 u42 42) u60 60) u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u76 Z1423 76),Z6851,(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2613,(R (R Z4587 u42 42) u127 127)⟩,⟨⟨Z519,Z5960,Z519,Z519⟩,⟨Z1740,Z7220,Z1740,Z1740⟩,(R u121 Z2963 121),(R (R Z5275 u42 42) u60 60)⟩,⟨⟨(R Z779 u12 12),Z6252,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1869 u116 116),(R (R Z7738 u28 28) u111 111),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z3498,(R (R Z5410 u26 26) u60 60)⟩,⟨⟨Z1082,Z6532,Z1082,Z1082⟩,(R Z2186 u122 122),Z3868,(R (R Z5563 u93 93) u109 109)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5815 u107 107) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z6879 u116 116),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,(R (R Z2743 u54 54) u61 61),(R Z4675 u50 50)⟩,⟨⟨(R u76 Z591 76),Z6040,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1761,Z7321,Z1761,Z1761⟩,(R u126 Z3203 126),(R (R (R Z5338 u26 26) u60 60) u93 93)⟩,⟨⟨(R u65 Z856 65),Z6324,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R Z7763 u28 28) u111 111),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,Z3589,(R (R Z5430 u93 93) u127 127)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R (R u58 Z6589 58) u111 111),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,(R u76 Z2287 76),(R Z4271 u26 26),(R (R Z5624 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5680 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1219 84),Z6676,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2415,(R (R Z4391 u93 93) u109 109)⟩,⟨⟨(R u1 Z389 1),(R (R Z5852 u60 60) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1606,Z6973,Z1606,Z1606⟩,(R Z2850 u23 23),(R Z5001 u127 127)⟩,⟨⟨Z654,Z6124,Z654,Z654⟩,⟨Z1821,(R Z7448 u28 28),Z1821,Z1821⟩,Z3325,(R (R (R Z5376 u26 26) u42 42) u50 50)⟩,⟨⟨(R u84 Z952 84),Z6424,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1990 7),Z7803,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3675,(R Z5502 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5741 u50 50) u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1358,Z6764,Z1358,Z1358⟩,(R Z2505 u111 111),Z4495⟩,⟨⟨(R u76 Z478 76),(R u58 Z5874 58),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u1 Z1672 1),Z7061,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2928,(R Z5218 u117 117)⟩,⟨⟨(R u7 Z710 7),Z6204,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1837,(R Z7646 u28 28),Z1837,Z1837⟩,Z3390,(R (R (R Z5395 u26 26) u60 60) u109 109)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z6488 u116 116),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2073,(R (R Z7846 u111 111) u116 116),Z2073,Z2073⟩,Z3806,(R (R Z5534 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R (R Z5790 u50 50) u107 107) u109 109),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z1429 84),Z6858,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2632,(R Z4611 u107 107)⟩,⟨⟨(R u76 Z576 76),Z5976,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1746,(R (R Z7255 u28 28) u116 116),Z1746,Z1746⟩,(R u121 Z3059 121),Z5293⟩,⟨⟨Z800,Z6268,Z800,Z800⟩,⟨Z1879,(R (R Z7746 u28 28) u116 116),Z1879,Z1879⟩,Z3505,(R (R Z5415 u26 26) u60 60)⟩,⟨⟨Z1108,(R Z6548 u28 28),Z1108,Z1108⟩,Z2196,Z3883,(R (R (R Z5575 u50 50) u60 60) u93 93)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5819 u109 109) u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u126 Z1539 126),Z6897,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u126 Z2812 126),(R Z4695 u117 117)⟩,⟨⟨(R u76 Z596 76),Z6056,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1770,(R Z7355 u28 28),Z1770,Z1770⟩,(R u126 (R Z3210 u122 122) 126),(R (R Z5348 u26 26) u117 117)⟩,⟨⟨Z897,(R Z6344 u116 116),Z897,Z897⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z7768 u28 28) u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3596,(R Z5435 u109 109)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z6600,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,(R (R (R Z2316 u41 41) u46 46) u61 61),(R Z4285 u26 26),(R Z5637 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5646 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1196,(R Z6624 u116 116),Z1196,Z1196⟩,(R u126 Z2386 126),(R Z4303 u26 26)⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5829 u109 109),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u126 Z1546 126),(R Z6922 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2821 u117 117),(R (R Z4719 u117 117) u127 127)⟩,⟨⟨Z615,(R u58 Z6077 58),Z615,Z615⟩,⟨Z1790,Z7364,Z1790,Z1790⟩,(R u126 Z3301 126),(R (R Z5357 u26 26) u50 50)⟩,⟨⟨(R u84 Z906 84),(R Z6364 u28 28),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1960,Z7778,Z1960,Z1960⟩,Z3616,(R Z5441 u60 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5698 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1271 121),Z6700,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2463,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5862 u50 50) u60 60) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1638,(R Z6982 u28 28),Z1638,Z1638⟩,Z2885,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨Z679,Z6152,Z679,Z679⟩,⟨Z1826,(R Z7526 u28 28),Z1826,Z1826⟩,Z3353,(R (R (R Z5381 u26 26) u42 42) u127 127)⟩,⟨⟨(R u84 Z1002 84),Z6448,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1997 7),(R Z7813 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3735,(R (R Z5511 u42 42) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5775 u42 42) u50 50) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1389,(R Z6840 u28 28),Z1389,Z1389⟩,(R u121 Z2548 121),(R Z4539 u117 117)⟩,⟨⟨Z483,(R u58 Z5906 58),Z483,Z483⟩,⟨(R u65 Z1698 65),(R Z7108 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2956 121),(R Z5230 u93 93)⟩,⟨⟨(R u7 Z720 7),(R Z6228 u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1851,(R Z7691 u28 28),Z1851,Z1851⟩,Z3443,(R Z5400 u26 26)⟩,⟨⟨(R Z1046 u23 23),Z6504,(R Z1046 u23 23),(R Z1046 u23 23)⟩,(R (R Z2081 u72 72) u103 103),Z3824,(R (R (R Z5549 u42 42) u60 60) u93 93)⟩⟩,⟨⟨⟨Z247,(R Z5797 u107 107),Z247,Z247⟩,⟨(R u84 Z1435 84),Z6865,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2662 u116 116),(R (R Z4635 u109 109) u117 117)⟩,⟨⟨(R u76 Z581 76),Z5996,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1754,(R Z7276 u116 116),Z1754,Z1754⟩,(R (R Z3123 u116 116) u122 122),(R Z5305 u60 60)⟩,⟨⟨(R u1 Z817 1),Z6292,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,(R Z7753 u28 28),Z1894,Z1894⟩,Z3531,(R (R Z5422 u93 93) u107 107)⟩,⟨⟨Z1125,(R u58 (R Z6565 u28 28) 58),Z1125,Z1125⟩,Z2280,Z4103,(R (R Z5581 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5652 u60 60) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z6644 u111 111),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,(R u126 Z2393 126),Z4319⟩,⟨⟨(R u7 Z339 7),(R (R Z5836 u109 109) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1557,Z6928,Z1557,Z1557⟩,Z2830,(R (R Z4948 u26 26) u117 117)⟩,⟨⟨Z625,(R Z6092 u111 111),Z625,Z625⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z7380 u111 111),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u126 Z3305 126),(R (R Z5361 u26 26) u60 60)⟩,⟨⟨(R (R Z938 u20 20) u23 23),Z6400,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1974,(R Z7789 u116 116),Z1974,Z1974⟩,Z3645,(R Z5474 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5704 u117 117) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1331,(R (R u58 Z6709 58) u116 116),Z1331,Z1331⟩,Z2497,(R Z4439 u109 109)⟩,⟨⟨Z436,(R Z5866 u60 60),Z436,Z436⟩,⟨Z1655,(R (R Z6998 u28 28) u111 111),Z1655,Z1655⟩,(R (R Z2902 u54 54) u64 64),Z5048⟩,⟨⟨Z687,Z6176,Z687,Z687⟩,⟨Z1830,Z7598,Z1830,Z1830⟩,Z3373,(R (R (R Z5386 u26 26) u107 107) u117 117)⟩,⟨⟨(R u84 Z1010 84),Z6460,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2044,(R Z7828 u116 116),Z2044,Z2044⟩,Z3754,(R (R Z5515 u50 50) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5780 u42 42),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1393,(R Z6847 u28 28),Z1393,Z1393⟩,(R (R Z2610 u116 116) u122 122),(R Z4571 u42 42)⟩,⟨⟨Z491,(R (R u58 Z5942 58) u111 111),Z491,Z491⟩,⟨(R u65 Z1704 65),(R Z7131 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2960 121),(R Z5260 u109 109)⟩,⟨⟨Z758,Z6244,Z758,Z758⟩,⟨(R Z1865 u116 116),(R Z7735 u28 28),(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z3458,(R (R (R Z5406 u26 26) u50 50) u60 60)⟩,⟨⟨Z1076,Z6520,Z1076,Z1076⟩,Z2177,Z3854,(R (R Z5559 u93 93) u109 109)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5806 u50 50) u107 107) u127 127),Z270,Z270⟩,⟨(R u76 Z1439 76),Z6874,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2672,(R Z4659 u117 117)⟩,⟨⟨(R u76 Z588 76),Z6028,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1758,(R Z7297 u28 28),Z1758,Z1758⟩,(R u126 Z3199 126),(R (R Z5323 u26 26) u117 117)⟩,⟨⟨(R u65 Z845 65),Z6308,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R Z7760 u28 28) u111 111),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,Z3550,(R Z5426 u93 93)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z6580,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,(R u76 Z2284 76),(R Z4251 u127 127),Z5601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5673 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1212 87),(R Z6664 u111 111),(R u87 Z1212 87),(R u87 Z1212 87)⟩,Z2407,(R Z4379 u93 93)⟩,⟨⟨(R u7 Z343 7),Z5844,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1574 u23 23),Z6939,(R Z1574 u23 23),(R Z1574 u23 23)⟩,Z2842,(R (R Z4977 u60 60) u93 93)⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),Z6108,(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1818,Z7437,Z1818,Z1818⟩,Z3319,(R (R (R Z5373 u26 26) u42 42) u107 107)⟩,⟨⟨(R u84 Z945 84),(R Z6412 u28 28),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1984 7),Z7798,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3663,(R Z5493 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5723 u60 60) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1339 u122 122),Z6716,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R Z2502 u111 111),(R Z4455 u117 117)⟩,⟨⟨Z472,(R (R Z5870 u117 117) u127 127),Z472,Z472⟩,⟨Z1659,Z7004,Z1659,Z1659⟩,(R Z2925 u116 116),(R Z5055 u127 127)⟩,⟨⟨Z703,Z6192,Z703,Z703⟩,⟨Z1834,(R Z7615 u111 111),Z1834,Z1834⟩,Z3385,(R (R (R Z5391 u26 26) u50 50) u109 109)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6476,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2055,(R Z7835 u116 116),Z2055,Z2055⟩,Z3763,(R (R Z5520 u93 93) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5785 u42 42) u117 117) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1424,Z6855,Z1424,Z1424⟩,Z2619,(R Z4595 u107 107)⟩,⟨⟨(R u76 Z522 76),Z5964,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1741,(R Z7250 u28 28),Z1741,Z1741⟩,(R (R u121 Z2964 121) u122 122),(R (R Z5284 u107 107) u127 127)⟩,⟨⟨(R Z783 u12 12),(R Z6256 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1870 u116 116),(R (R Z7739 u28 28) u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z3500,(R (R Z5412 u26 26) u117 117)⟩,⟨⟨Z1088,(R u58 (R Z6533 u28 28) 58),Z1088,Z1088⟩,(R Z2187 u122 122),Z3875,(R (R (R Z5565 u93 93) u109 109) u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R Z5816 u60 60) u107 107) u127 127),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R Z6881 u111 111) u116 116),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R Z4679 u50 50) u117 117)⟩,⟨⟨(R u76 Z593 76),Z6044,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1762,Z7323,Z1762,Z1762⟩,(R u126 Z3207 126),(R (R Z5342 u26 26) u42 42)⟩,⟨⟨Z859,Z6328,Z859,Z859⟩,⟨Z1924,(R (R Z7764 u28 28) u116 116),Z1924,Z1924⟩,Z3591,Z5432⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z6592 u111 111),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,(R u76 Z2288 76),(R (R Z4275 u26 26) u42 42),(R Z5625 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5686 u109 109) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1221 84),(R (R u58 Z6677 58) u111 111),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2417,(R Z4403 u93 93)⟩,⟨⟨(R u1 Z392 1),(R (R Z5853 u50 50) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1614,Z6975,Z1614,Z1614⟩,(R Z2851 u23 23),(R Z5010 u60 60)⟩,⟨⟨Z657,Z6128,Z657,Z657⟩,⟨Z1822,(R Z7449 u28 28),Z1822,Z1822⟩,Z3326,(R (R Z5377 u26 26) u42 42)⟩,⟨⟨(R u84 Z997 84),Z6428,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1992 7),(R Z7806 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3677,(R (R Z5505 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5759 u42 42) u60 60) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z6771,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,(R u121 Z2535 121),(R Z4519 u107 107)⟩,⟨⟨(R u76 Z479 76),(R u58 Z5878 58),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u65 Z1689 65),Z7064,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2929 u116 116),(R Z5221 u127 127)⟩,⟨⟨(R u7 Z713 7),Z6208,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1838,(R Z7647 u28 28),Z1838,Z1838⟩,Z3422,(R (R (R Z5396 u26 26) u109 109) u127 127)⟩,⟨⟨Z1023,(R u58 Z6489 58),Z1023,Z1023⟩,⟨(R Z2077 u103 103),(R (R Z7852 u111 111) u116 116),(R Z2077 u103 103),(R Z2077 u103 103)⟩,Z3808,(R (R Z5538 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5791 u107 107) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u76 Z1430 76),Z6859,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2655,(R (R Z4619 u107 107) u127 127)⟩,⟨⟨(R u76 Z577 76),Z5980,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1749,(R Z7256 u28 28),Z1749,Z1749⟩,(R (R Z3118 u116 116) u122 122),(R (R Z5299 u50 50) u117 117)⟩,⟨⟨(R u76 Z803 76),Z6272,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1883,(R Z7749 u28 28),Z1883,Z1883⟩,Z3517,(R (R (R Z5417 u26 26) u60 60) u127 127)⟩,⟨⟨Z1112,(R Z6552 u28 28),Z1112,Z1112⟩,Z2198,Z3884,(R (R (R Z5576 u50 50) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z5821 u60 60) u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u126 Z1541 126),Z6905,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 Z2813 126),Z4699⟩,⟨⟨(R u76 Z597 76),Z6060,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1773,(R Z7356 u28 28),Z1773,Z1773⟩,Z3231,(R (R Z5350 u26 26) u60 60)⟩,⟨⟨(R u84 Z901 84),Z6348,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7769,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3608,Z5436⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z6604,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,(R (R (R Z2318 u41 41) u46 46) u61 61),(R Z4287 u26 26),(R (R Z5641 u50 50) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5647 u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1197,Z6628,Z1197,Z1197⟩,(R u126 Z2388 126),(R (R Z4307 u26 26) u60 60)⟩,⟨⟨(R u7 Z335 7),(R (R Z5831 u109 109) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1547 u93 93),Z6923,(R Z1547 u93 93),(R Z1547 u93 93)⟩,Z2825,(R Z4727 u127 127)⟩,⟨⟨Z620,Z6080,Z620,Z620⟩,⟨Z1791,Z7369,Z1791,Z1791⟩,(R u126 Z3302 126),(R Z5358 u26 26)⟩,⟨⟨Z909,Z6368,Z909,Z909⟩,⟨Z1963,(R Z7779 u111 111),Z1963,Z1963⟩,Z3619,(R Z5456 u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5699,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1277 121),(R (R Z6704 u111 111) u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2475 u46 46) u64 64),Z4427⟩,⟨⟨(R u65 Z427 65),(R Z5863 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1649,(R Z6994 u28 28),Z1649,Z1649⟩,Z2888,(R (R Z5034 u60 60) u109 109)⟩,⟨⟨Z680,(R Z6160 u111 111),Z680,Z680⟩,⟨Z1827,Z7534,Z1827,Z1827⟩,Z3355,(R (R (R Z5382 u26 26) u107 107) u109 109)⟩,⟨⟨(R u84 Z1004 84),Z6452,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2030,(R (R Z7815 u111 111) u116 116),Z2030,Z2030⟩,Z3738,(R (R Z5512 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5776 u42 42) u50 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1390,(R Z6841 u28 28),Z1390,Z1390⟩,Z2596,Z4543⟩,⟨⟨Z484,(R u58 Z5910 58),Z484,Z484⟩,⟨(R u65 Z1700 65),(R Z7118 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2957 121),(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R u7 Z722 7),Z6232,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1855,(R Z7692 u28 28),Z1855,Z1855⟩,Z3451,(R (R Z5401 u26 26) u60 60)⟩,⟨⟨(R Z1047 u23 23),Z6508,(R Z1047 u23 23),(R Z1047 u23 23)⟩,(R u121 Z2117 121),Z3829,(R (R (R Z5550 u42 42) u93 93) u127 127)⟩⟩,⟨⟨⟨Z267,(R Z5799 u107 107),Z267,Z267⟩,⟨(R u76 Z1436 76),(R Z6867 u116 116),(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R Z2663 u116 116),(R Z4639 u109 109)⟩,⟨⟨(R u76 Z583 76),Z6008,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1755,Z7277,Z1755,Z1755⟩,(R u126 Z3195 126),(R Z5306 u127 127)⟩,⟨⟨(R u1 Z823 1),Z6296,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,(R Z7754 u28 28),Z1895,Z1895⟩,Z3533,(R (R Z5423 u93 93) u109 109)⟩,⟨⟨Z1126,Z6572,Z1126,Z1126⟩,(R u76 Z2281 76),(R Z4119 u127 127),(R (R (R Z5583 u93 93) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5666 u42 42) u50 50),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z6648 u116 116),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,(R u126 Z2394 126),Z4351⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5837 u60 60) u109 109) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1560,(R Z6929 u111 111),Z1560,Z1560⟩,Z2833,(R (R Z4950 u26 26) u60 60)⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z6096 u116 116),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z7390 u116 116),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u126 Z3306 126),(R Z5366 u26 26)⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z6404,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1975,(R Z7791 u111 111),Z1975,Z1975⟩,Z3647,(R (R Z5479 u60 60) u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5706 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1336 u122 122),(R Z6712 u116 116),(R Z1336 u122 122),(R Z1336 u122 122)⟩,Z2498,Z4443⟩,⟨⟨Z440,(R Z5867 u127 127),Z440,Z440⟩,⟨Z1656,(R (R Z6999 u28 28) u116 116),Z1656,Z1656⟩,Z2908,(R Z5050 u127 127)⟩,⟨⟨Z689,Z6180,Z689,Z689⟩,⟨Z1831,(R Z7603 u116 116),Z1831,Z1831⟩,Z3378,(R (R Z5387 u26 26) u107 107)⟩,⟨⟨(R u84 Z1013 84),Z6464,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2047,Z7829,Z2047,Z2047⟩,Z3756,(R Z5516 u93 93)⟩⟩,⟨⟨⟨Z141,(R (R Z5782 u42 42) u127 127),Z141,Z141⟩,⟨Z1421,Z6848,Z1421,Z1421⟩,(R Z2611 u122 122),(R Z4579 u42 42)⟩,⟨⟨(R Z514 u12 12),(R u58 Z5950 58),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1706,(R Z7132 u28 28),Z1706,Z1706⟩,(R u121 Z2961 121),(R Z5267 u127 127)⟩,⟨⟨Z762,(R u58 Z6245 58),Z762,Z762⟩,⟨(R Z1867 u116 116),(R Z7736 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3469,(R (R Z5408 u26 26) u117 117)⟩,⟨⟨Z1077,(R Z6524 u111 111),Z1077,Z1077⟩,(R Z2183 u122 122),Z3861,(R (R Z5561 u93 93) u109 109)⟩⟩,⟨⟨⟨Z271,(R (R Z5810 u107 107) u127 127),Z271,Z271⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z6875 u111 111),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,Z2735,Z4663⟩,⟨⟨(R u76 Z589 76),Z6036,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1759,Z7300,Z1759,Z1759⟩,(R u126 Z3201 126),(R (R Z5333 u26 26) u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z6312 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R Z7761 u28 28) u116 116),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,Z3572,(R (R Z5427 u93 93) u117 117)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R u58 Z6581 58),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,Z2285,(R Z4263 u26 26),(R Z5607 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5677 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 (R u84 Z1213 84) 87),(R Z6668 u116 116),(R u87 (R u84 Z1213 84) 87),(R u87 (R u84 Z1213 84) 87)⟩,Z2411,(R (R Z4383 u42 42) u93 93)⟩,⟨⟨(R u7 Z344 7),(R Z5846 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1577 u23 23),Z6942,(R Z1577 u23 23),(R Z1577 u23 23)⟩,(R Z2848 u23 23),(R Z4983 u109 109)⟩,⟨⟨Z652,Z6112,Z652,Z652⟩,⟨Z1819,(R Z7446 u28 28),Z1819,Z1819⟩,Z3320,(R (R (R Z5374 u26 26) u42 42) u109 109)⟩,⟨⟨(R u87 (R u84 Z948 84) 87),Z6416,(R u87 (R u84 Z948 84) 87),(R u87 (R u84 Z948 84) 87)⟩,⟨(R u7 Z1986 7),Z7799,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3668,(R (R Z5498 u50 50) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5731 u109 109) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1340 u122 122),Z6732,(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R Z2503 u111 111),Z4459⟩,⟨⟨Z473,(R (R (R Z5871 u60 60) u117 117) u127 127),Z473,Z473⟩,⟨(R u1 Z1663 1),(R Z7031 u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2926 u116 116),(R Z5201 u26 26)⟩,⟨⟨Z704,(R Z6196 u28 28),Z704,Z704⟩,⟨Z1835,(R (R Z7630 u111 111) u116 116),Z1835,Z1835⟩,Z3386,(R (R Z5392 u26 26) u109 109)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z6480,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2068,(R Z7837 u111 111),Z2068,Z2068⟩,Z3801,(R Z5525 u93 93)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z5786 u42 42) u60 60),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1425 84),Z6856,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2620,(R Z4603 u107 107)⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),Z5968,(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1743,(R Z7252 u28 28),Z1743,Z1743⟩,(R u121 Z3046 121),(R Z5287 u109 109)⟩,⟨⟨(R u76 Z796 76),Z6260,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1871,(R Z7741 u28 28),Z1871,Z1871⟩,Z3501,(R (R (R Z5413 u26 26) u60 60) u117 117)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z6536 u28 28),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R Z2188 u122 122),Z3881,(R (R Z5571 u93 93) u127 127)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5817 u50 50) u109 109),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6891 u28 28),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R Z2745 u49 49) u61 61),(R Z4683 u50 50)⟩,⟨⟨(R u76 Z594 76),Z6048,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1764,Z7327,Z1764,Z1764⟩,(R u126 Z3208 126),(R (R Z5343 u26 26) u107 107)⟩,⟨⟨(R u84 Z892 84),Z6332,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1925,(R (R (R Z7766 u28 28) u111 111) u116 116),Z1925,Z1925⟩,Z3594,(R Z5433 u42 42)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R Z6596 u116 116),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,(R Z2289 u107 107),(R (R Z4279 u26 26) u107 107),(R (R Z5628 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5692 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1226 84),(R Z6680 u111 111),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2425,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R u1 Z398 1),(R (R Z5855 u50 50) u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6976,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z5018 u42 42)⟩,⟨⟨Z663,(R Z6132 u28 28),Z663,Z663⟩,⟨Z1823,(R (R Z7450 u28 28) u111 111),Z1823,Z1823⟩,Z3328,(R (R (R Z5378 u26 26) u42 42) u117 117)⟩,⟨⟨(R u84 Z998 84),Z6432,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1993 7),Z7808,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3679,(R Z5507 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5766 u42 42) u60 60) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1373,Z6774,Z1373,Z1373⟩,(R u121 Z2541 121),(R Z4523 u109 109)⟩,⟨⟨(R u76 Z480 76),(R u58 Z5890 58),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u65 Z1692 65),(R Z7072 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2930 u116 116),(R Z5222 u93 93)⟩,⟨⟨(R u7 Z714 7),Z6212,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1845,(R (R Z7649 u28 28) u111 111),Z1845,Z1845⟩,Z3425,(R (R Z5397 u26 26) u50 50)⟩,⟨⟨Z1032,Z6492,Z1032,Z1032⟩,(R (R Z2078 u72 72) u103 103),Z3809,(R (R Z5541 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1431 84),(R Z6860 u111 111),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2659,(R Z4623 u109 109)⟩,⟨⟨(R u76 Z578 76),Z5984,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1750,Z7258,Z1750,Z1750⟩,(R (R Z3119 u116 116) u122 122),(R (R Z5301 u50 50) u60 60)⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z6276,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1885,(R Z7750 u28 28),Z1885,Z1885⟩,Z3519,(R Z5418 u93 93)⟩,⟨⟨Z1114,(R u58 (R Z6553 u28 28) 58),Z1114,Z1114⟩,Z2207,Z3885,(R (R Z5577 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 Z303 7),(R (R (R Z5826 u50 50) u60 60) u109 109),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u126 Z1542 126),(R Z6907 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u126 Z2815 126),(R Z4703 u60 60)⟩,⟨⟨(R u76 Z598 76),(R Z6064 u28 28),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1779,(R (R Z7359 u28 28) u111 111),Z1779,Z1779⟩,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z5352 u26 26)⟩,⟨⟨(R u84 Z903 84),Z6352,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1951,Z7771,Z1951,Z1951⟩,Z3609,(R Z5437 u50 50)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z6612,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,(R (R Z2319 u46 46) u61 61),(R (R Z4291 u26 26) u50 50),(R (R Z5642 u50 50) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19389 ok19389)
