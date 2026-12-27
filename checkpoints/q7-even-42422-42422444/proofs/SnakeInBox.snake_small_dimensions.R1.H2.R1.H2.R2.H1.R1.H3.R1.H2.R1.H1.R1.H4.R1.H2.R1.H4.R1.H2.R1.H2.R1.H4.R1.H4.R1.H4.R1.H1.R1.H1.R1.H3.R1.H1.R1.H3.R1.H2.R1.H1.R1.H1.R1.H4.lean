import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s23348 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8855355984270085161004) (lf 90117) (lf 90117)) (node (lf 3355738132) (lf 9150639019429028773972) (lf 3355738132) (lf 3355738132)) (node (lf 2089183) (lf 855785095276511268) (lf 2089183) (lf 2089183)) (lf 1026920777309929483)) (node (node (lf 5435957257) (lf 8043735279319965663286) (lf 5435957257) (lf 5435957257)) (node (lf 55531042054213) (lf 7674611221371986198536) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454227529) (lf 936859780147445834) (lf 62129454227529) (lf 62129454227529)) (lf 1144014369366392856)) (node (node (lf 10805813403) (lf 9371972912422530613306) (lf 10805813403) (lf 10805813403)) (node (lf 128657491845314) (lf 7010528436916257636364) (lf 128657491845314) (lf 128657491845314)) (lf 135255098540210) (lf 1144042956669141016)) (node (node (lf 96768164659336) (lf 8634031099575349706824) (lf 96768164659336) (lf 96768164659336)) (node (lf 5704810516) (lf 101165808402454) (lf 5704810516) (lf 5704810516)) (lf 3326231) (lf 9371900838335818137628))) (node (node (node (lf 872488965) (lf 8486511174787770613804) (lf 872488965) (lf 872488965)) (node (lf 34638576050203) (lf 9150639022727563657306) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 936842187961401386) (lf 6913040483) (lf 6913040483)) (lf 954873077803057159)) (node (node (lf 1220629) (lf 8486511180285328752694) (lf 1220629) (lf 1220629)) (node (lf 125907840311429) (lf 7674737322161552801800) (lf 125907840311429) (lf 125907840311429)) (lf 129207784521898) (lf 126450682822680)) (node (node (lf 15100813469) (lf 954875276826345536) (lf 15100813469) (lf 15100813469)) (node (lf 114362968260748) (lf 8781650055176219508748) (lf 114362968260748) (lf 114362968260748)) (lf 16577781943) (lf 7822239228152575868956)) (node (node (lf 1417261) (lf 9371954905720602493000) (lf 1417261) (lf 1417261)) (node (lf 14966907031) (lf 118757994479642) (lf 14966907031) (lf 14966907031)) (lf 3178801) (lf 9150611967044938924060))) (node (node (node (lf 7231862348606289805445) (lf 8264979114614571089974) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 35738356244535) (lf 9150621013826612281444) (lf 35738356244535) (lf 35738356244535)) (node (lf 57181383442468) (lf 936857586492899398) (lf 57181383442468) (lf 57181383442468)) (lf 900805692213133336)) (node (node (lf 116558702747780) (lf 9372026953419035902006) (lf 116558702747780) (lf 116558702747780)) (node (lf 44535120453701) (lf 6124985642184786214924) (lf 44535120453701) (lf 44535120453701)) (lf 131957436268774) (lf 1026932871938015256)) (node (node (lf 1351717) (lf 1026940568519524416) (lf 1351717) (lf 1351717)) (node (lf 62127843418185) (lf 828752501322055700) (lf 62127843418185) (lf 62127843418185)) (lf 69826907979838) (lf 9150422815860589019164)) (node (node (lf 4228259887) (lf 8486457149184428113996) (lf 4228259887) (lf 4228259887)) (node (lf 136904298930389) (lf 8781650062872800903194) (lf 136904298930389) (lf 136904298930389)) (lf 3342687) (lf 8264961094718503436332))) (node (node (node (lf 80999653353768227677749252) (lf 7822320307239519846454) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 5033730115) (lf 828743704423596040) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941383) (lf 972888582937722942) (lf 135805726941383) (lf 135805726941383)) (lf 1008900880973791256)) (node (node (lf 10537361555) (lf 8486403096093294919738) (lf 10537361555) (lf 10537361555)) (node (lf 114912455598217) (lf 7010456379322219577356) (lf 114912455598217) (lf 114912455598217)) (lf 132507124760752) (lf 1144034160575987736)) (node (node (lf 10847144912193109417990) (lf 1117021358502264896) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6107603027) (lf 936849887495585812) (lf 6107603027) (lf 6107603027)) (lf 3260681) (lf 9150485866255372320796)) (node (node (lf 16107577516) (lf 9371927890719907987540) (lf 16107577516) (lf 16107577516)) (node (lf 999919527894007962) (lf 909831589071503422) (lf 999919527894007962) (lf 999919527894007962)) (lf 1035913683047514123) (lf 1035922479140831276)))) (node (node (node (node (lf 548875) (lf 8265096202707324796972) (lf 548875) (lf 548875)) (node (lf 531458844581576742) (lf 9372062998708729348180) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 6510329936) (lf 972881984123027492) (lf 6510329936) (lf 6510329936)) (lf 954865381221548039)) (node (node (lf 1812127763) (lf 8634031089679745056822) (lf 1812127763) (lf 1812127763)) (node (lf 117111478853827) (lf 118759604944904) (lf 117111478853827) (lf 117111478853827)) (node (lf 1925227) (lf 1071975472529522768) (lf 1925227) (lf 1925227)) (lf 981886979388424216)) (node (node (lf 10805813389) (lf 9150666026733141884986) (lf 10805813389) (lf 10805813389)) (node (lf 42336231399437) (lf 792710507210866700) (lf 42336231399437) (lf 42336231399437)) (lf 8121147447) (lf 6715389547731715719196)) (node (node (lf 1400875) (lf 8265123239698251857992) (lf 1400875) (lf 1400875)) (node (lf 118761551708308) (lf 855785094336987158) (lf 118761551708308) (lf 118761551708308)) (lf 3326235) (lf 8855419025868775440412))) (node (node (node (lf 2483134469) (lf 8486529189186280128556) (lf 2483134469) (lf 2483134469)) (node (lf 34088820228122) (lf 9372063002007264231514) (lf 34088820228122) (lf 34088820228122)) (node (lf 15772459235) (lf 7674737344151785357360) (lf 15772459235) (lf 15772459235)) (lf 1117002666804314119)) (node (node (lf 46731190542357) (lf 8486529194683838267446) (lf 46731190542357) (lf 46731190542357)) (node (lf 8412634141899923931268) (lf 7674755336560062316552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 69826572574827) (lf 918844280247222296)) (node (node (lf 2885984291) (lf 1035940071326974016) (lf 2885984291) (lf 2885984291)) (node (lf 6376005711) (lf 972859992816402452) (lf 6376005711) (lf 6376005711)) (lf 8121139304) (lf 8486322014807327686684)) (node (node (lf 26941055082509) (lf 9150611991234194735176) (lf 26941055082509) (lf 26941055082509)) (node (lf 999917878626533526) (lf 909828290133966874) (lf 999917878626533526) (lf 999917878626533526)) (lf 3277119) (lf 9150620974244193681436))) (node (node (node (lf 581639) (lf 9150422830154240180278) (lf 581639) (lf 581639)) (node (lf 69823350956079) (lf 9371999957110039068772) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369781444) (lf 118760813297738) (lf 15369781444) (lf 15369781444)) (lf 1026906483658555416)) (node (node (lf 1252030384766599174) (lf 981886979388473402) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 44535120453641) (lf 7010429357724455305228) (lf 44535120453641) (lf 44535120453641)) (lf 1974385) (lf 1144026463994478616)) (node (node (lf 15369281699) (lf 1117012562409111616) (lf 15369281699) (lf 15369281699)) (node (lf 53331750363153) (lf 738671709728833556) (lf 53331750363153) (lf 53331750363153)) (lf 140204243140798) (lf 981870486714056732)) (node (node (lf 7449468971) (lf 9150566957436944203852) (lf 7449468971) (lf 7449468971)) (node (lf 1794139) (lf 118758397181990) (lf 1794139) (lf 1794139)) (lf 3260783) (lf 8855256905078282829868))) (node (node (node (lf 112160656171140) (lf 8486403093894271664182) (lf 112160656171140) (lf 112160656171140)) (node (lf 14161584323) (lf 675614717875765256) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846502) (lf 891820485338775620) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 837769590141796376)) (node (node (lf 120409073885339) (lf 9371846811632964010042) (lf 120409073885339) (lf 120409073885339)) (node (lf 972891882211819656) (lf 8781343810401557757964) (lf 972891882211819656) (lf 972891882211819656)) (lf 974931) (lf 1080987063388209176)) (node (node (lf 15503646887) (lf 7822338331533634011208) (lf 15503646887) (lf 15503646887)) (node (lf 14698586323) (lf 7453367392674450538516) (lf 14698586323) (lf 14698586323)) (lf 3293453) (lf 8486421093999130017820)) (node (node (lf 417827) (lf 8855446078252865290324) (lf 417827) (lf 417827)) (node (lf 69825498701903) (lf 909834887606386756) (lf 69825498701903) (lf 69825498701903)) (lf 837764092583575563) (lf 7822320301741961707564)))) (node (node (node (node (lf 1204357) (lf 9150539918246993887276) (lf 1204357) (lf 1204357)) (node (lf 9076653869361651925158) (lf 9150593986731289870426) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025179297) (lf 7305766428382346068006) (lf 123710025179297) (lf 123710025179297)) (lf 1080966172666970123)) (node (node (lf 12013707411) (lf 8265123229802647207990) (lf 12013707411) (lf 12013707411)) (node (lf 125908377182403) (lf 7674701293364533772296) (lf 125908377182403) (lf 125908377182403)) (node (lf 58830449360938) (lf 1071978764487688286) (lf 58830449360938) (lf 58830449360938)) (lf 1080966172666970136)) (node (node (lf 1564833) (lf 981894675969933376) (lf 1564833) (lf 1564833)) (node (lf 42336164282380) (lf 7674701295563557027852) (lf 42336164282380) (lf 42336164282380)) (lf 17114800375) (lf 8043555121041219354652)) (node (node (lf 90068884532267569981440010) (lf 8855419050058031251528) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564352199) (lf 972881983183503382) (lf 14564352199) (lf 14564352199)) (lf 3162407) (lf 8486511165991677591580))) (node (node (node (lf 11074084997) (lf 9371981911925203976236) (lf 11074084997) (lf 11074084997)) (node (lf 12550824107) (lf 9371972933313251541088) (lf 12550824107) (lf 12550824107)) (node (lf 15504007363) (lf 1071953475720249392) (lf 15504007363) (lf 15504007363)) (lf 1144037459110920203)) (node (node (lf 5704425477) (lf 9371972910223507357750) (lf 5704425477) (lf 5704425477)) (node (lf 12027628456416746422278) (lf 936823496263729160) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 69826438324303) (lf 1026930672914726936)) (node (node (lf 12013838499) (lf 1008922871206674496) (lf 12013838499) (lf 12013838499)) (node (lf 6375989319) (lf 882793497827508244) (lf 6375989319) (lf 6375989319)) (lf 16712122584) (lf 9371765730346996776988)) (node (node (lf 26391299260428) (lf 9150620998433449492552) (lf 26391299260428) (lf 26391299260428)) (node (lf 1108007568218308758) (lf 972881983451938842) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3227975) (lf 9150666010240467468316))) (node (node (node (lf 13422895236) (lf 981884780365217846) (lf 13422895236) (lf 13422895236)) (node (lf 140200551866551) (lf 9150639029324633423974) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369535652) (lf 122060287705182) (lf 15369535652) (lf 15369535652)) (lf 1116978477548142616)) (node (node (lf 13745439023113) (lf 1080966172667019322) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729259970569) (lf 7674512144379207122956) (lf 57729259970569) (lf 57729259970569)) (lf 62129454063665) (lf 1035944469373550616)) (node (node (lf 15369281669) (lf 1117015860944044096) (lf 15369281669) (lf 15369281669)) (node (lf 132506252353741) (lf 6494019607249497178132) (lf 132506252353741) (lf 132506252353741)) (lf 3195139) (lf 1144000075715313692)) (node (node (lf 1450033) (lf 9371972922318135263308) (lf 1450033) (lf 1450033)) (node (lf 51683154083866) (lf 104465953980478) (lf 51683154083866) (lf 51683154083866)) (lf 3252619) (lf 8043618180232095678508))) (node (node (node (lf 647185) (lf 9371846809433940754486) (lf 647185) (lf 647185)) (node (lf 15235342531) (lf 693629116385280008) (lf 15235342531) (lf 15235342531)) (node (lf 9076870067985174806694) (lf 936856481612562500) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 954863182198259736)) (node (node (lf 981886983818403986) (lf 9371900854828492554298) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 99739700883462732043010058) (lf 891800696545394700) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 679987) (lf 1053967664244621336)) (node (node (lf 12416508069) (lf 8633995070778330677320) (lf 12416508069) (lf 12416508069)) (node (lf 1728707) (lf 972888580119150612) (lf 1728707) (lf 1728707)) (lf 3260687) (lf 9371864809538799108124)) (node (node (lf 12282388643) (lf 8634103163766457532500) (lf 12282388643) (lf 12282388643)) (node (lf 15101321435) (lf 108862389420102) (lf 15101321435) (lf 15101321435)) (lf 1116987273641295879) (lf 8486403088396713525292)))) (node (node (node (node (lf 1597587) (lf 8634058105779951190060) (lf 1597587) (lf 1597587)) (node (lf 9076653868811560468630) (lf 9150612001129799385178) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709958062240) (lf 8781650069469870669862) (lf 123709958062240) (lf 123709958062240)) (lf 119852807749643)) (node (node (lf 14161207443) (lf 8855419040162426601526) (lf 14161207443) (lf 14161207443)) (node (lf 117111478853765) (lf 7453367386077380771848) (lf 117111478853765) (lf 117111478853765)) (lf 129207851638955) (lf 116553870213144)) (node (node (lf 1826971) (lf 1053952271081603136) (lf 1826971) (lf 1826971)) (node (lf 112713566560397) (lf 8191291194421656813580) (lf 112713566560397) (lf 112713566560397)) (lf 17114783975) (lf 6863008536317934354460)) (node (node (lf 128654404575394) (lf 8486511190180933402696) (lf 128654404575394) (lf 128654404575394)) (node (lf 14564253847) (lf 855771900465889306) (lf 14564253847) (lf 14564253847)) (lf 3309863) (lf 9371954881531346681884))) (node (node (node (lf 13221601413) (lf 9372062976718496792620) (lf 13221601413) (lf 13221601413)) (node (lf 1532061) (lf 9150666047623862812768) (lf 1532061) (lf 1532061)) (node (lf 8634112179769926238370) (lf 104465953521726) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 774704900767711256)) (node (node (lf 85771907383428) (lf 9371981917422762115126) (lf 85771907383428) (lf 85771907383428)) (node (lf 15503794375) (lf 5534689831825006821388) (lf 15503794375) (lf 15503794375)) (lf 140203907735787) (lf 1117002666804314136)) (node (node (lf 15235080355) (lf 1080980466318344256) (lf 15235080355) (lf 15235080355)) (node (lf 53331750412365) (lf 118757994430484) (lf 53331750412365) (lf 53331750412365)) (lf 2089087) (lf 8043618171436002656284)) (node (node (lf 11611185293) (lf 9371999941716876279880) (lf 11611185293) (lf 11611185293)) (node (lf 15101272265) (lf 936833391868379162) (lf 15101272265) (lf 15101272265)) (lf 3342667) (lf 7379517379178834346028))) (node (node (node (lf 614411) (lf 1053942375476887606) (lf 614411) (lf 614411)) (node (lf 4362584112) (lf 9150666053121420951658) (lf 4362584112) (lf 4362584112)) (node (lf 57731273252903) (lf 882809987549134910) (lf 57731273252903) (lf 57731273252903)) (lf 900814488306286616)) (node (node (lf 50031738724379) (lf 7822320309438543102010) (lf 50031738724379) (lf 50031738724379)) (node (lf 110514274869385) (lf 8781316788803793485836) (lf 110514274869385) (lf 110514274869385)) (lf 62129386946608) (lf 1144030862041055256)) (node (node (lf 56628540137507) (lf 1144039658134208576) (lf 56628540137507) (lf 56628540137507)) (node (lf 131955422757064) (lf 7674638249566820237332) (lf 131955422757064) (lf 131955422757064)) (lf 3293443) (lf 8265042150715703230492)) (node (node (lf 62125695672337) (lf 9372026965513663807564) (lf 62125695672337) (lf 62125695672337)) (node (lf 122060489244874) (lf 114361558630480) (lf 122060489244874) (lf 122060489244874)) (lf 139646432641031) (lf 918828887084367916))) (node (node (node (lf 9961593105863934033926) (lf 8633995060882726027318) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 46734412128323) (lf 936836692550746120) (lf 46734412128323) (lf 46734412128323)) (node (lf 66528037642343) (lf 936857581124190278) (lf 66528037642343) (lf 66528037642343)) (lf 1035927976698888216)) (node (node (lf 1946370060) (lf 9150593969139103825978) (lf 1946370060) (lf 1946370060)) (node (lf 119860459299010) (lf 738667311682322444) (lf 119860459299010) (lf 119860459299010)) (lf 2023603) (lf 1080990361923141656)) (node (node (lf 11879620745) (lf 8043735289215570313288) (lf 11879620745) (lf 11879620745)) (node (lf 1744981) (lf 8781587009179482718228) (lf 1744981) (lf 1744981)) (lf 3211543) (lf 8486457122796149047324)) (node (node (lf 837769598262853778) (lf 8634112170965712289876) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1843423) (lf 7305658340891777351716) (lf 1843423) (lf 1843423)) (lf 900819985864507399) (lf 7822338316140471222316))))) (node (node (node (node (node (lf 286725) (lf 9150503889449974857772) (lf 286725) (lf 286725)) (node (lf 294932) (lf 9371999948313946046548) (lf 294932) (lf 294932)) (node (lf 1843297) (lf 882806693040783396) (lf 1843297) (lf 1843297)) (lf 1080963973643681803)) (node (node (lf 5436219409) (lf 8265096208204882935862) (lf 5436219409) (lf 5436219409)) (node (lf 55531042086981) (lf 855785093397463048) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500738633) (lf 999917878088810570) (lf 66527500738633) (lf 66527500738633)) (lf 102258876825624)) (node (node (lf 10537361557) (lf 9150620990736868098106) (lf 10537361557) (lf 10537361557)) (node (lf 1679437) (lf 765688909446594572) (lf 1679437) (lf 1679437)) (lf 2023543) (lf 1117024657037197336)) (node (node (lf 101166211170440) (lf 8855392028460266979400) (lf 101166211170440) (lf 101166211170440)) (node (lf 119311307530437) (lf 936836693490270230) (lf 119311307530437) (lf 119311307530437)) (lf 3162395) (lf 8265123215508996046876))) (node (node (node (lf 1409359877) (lf 8634085127377715462188) (lf 1409359877) (lf 1409359877)) (node (lf 32439015923739) (lf 9371999951612480929882) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181475939) (lf 999917875941326890) (lf 7181475939) (lf 7181475939)) (lf 954873077803057163)) (node (node (lf 1946329107) (lf 8855446061760190873654) (lf 1946329107) (lf 1946329107)) (node (lf 125908377182341) (lf 972886380290555912) (lf 125908377182341) (lf 125908377182341)) (lf 1071985919098699946) (lf 128649974513688)) (node (node (lf 15033704604) (lf 981896874993221696) (lf 15033704604) (lf 15033704604)) (node (lf 112713499443340) (lf 1071933684510949388) (lf 112713499443340) (lf 112713499443340)) (lf 2023607) (lf 8043600157037493141532)) (node (node (lf 26941055131685) (lf 8486529204579442917448) (lf 26941055131685) (lf 26941055131685)) (node (lf 16577716375) (lf 87971265839130) (lf 16577716375) (lf 16577716375)) (lf 3211569) (lf 9371972895929856196636))) (node (node (node (lf 73735) (lf 8412553067204515938358) (lf 73735) (lf 73735)) (node (lf 35738356244527) (lf 9371981942711529554020) (lf 35738356244527) (lf 35738356244527)) (node (lf 55531914428452) (lf 118760544862278) (lf 55531914428452) (lf 55531914428452)) (lf 954848888546885656)) (node (node (lf 1237015) (lf 9372062982216054931510) (lf 1237015) (lf 1237015)) (node (lf 57729259987013) (lf 6272559594774731063308) (lf 57729259987013) (lf 57729259987013)) (lf 139654084813034) (lf 1035940071326973976)) (node (node (lf 6778363941) (lf 1035947767908483136) (lf 6778363941) (lf 6778363941)) (node (lf 62128917192781) (lf 7231862348601457147924) (lf 62128917192781) (lf 62128917192781)) (lf 69826371108926) (lf 9371783744745506291740)) (node (node (lf 7449485359) (lf 8634031101774372962380) (lf 7449485359) (lf 7449485359)) (node (lf 136903762026697) (lf 101166076919844) (lf 136903762026697) (lf 136903762026697)) (lf 3211625) (lf 8412535047308448284716))) (node (node (node (lf 81000834017446539126980612) (lf 8043681236124437119030) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 5033746499) (lf 7674512142180183867400) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 936853183077679166) (lf 131407143297191) (lf 131407143297191)) (lf 1026915279751708696)) (node (node (lf 14698127515) (lf 8633977048683239768122) (lf 14698127515) (lf 14698127515)) (node (lf 119311039013001) (lf 7453178237092054122508) (lf 119311039013001) (lf 119311039013001)) (lf 132507124760752) (lf 1026943867054456856)) (node (node (lf 88859811120685952352403462) (lf 1117024657037197376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5704933443) (lf 118759605043220) (lf 5704933443) (lf 5704933443)) (lf 3178765) (lf 9371846795140289593372)) (node (node (lf 1466419) (lf 8412724220483030745172) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 118760007794750) (lf 1826911) (lf 1826911)) (lf 1053928081825431563) (lf 1080958476085624876)))) (node (node (node (node (lf 286739) (lf 8412670155297269645356) (lf 286739) (lf 286739)) (node (lf 531458844581576726) (lf 8412724223781565628506) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 6510329936) (lf 891802893152731172) (lf 6510329936) (lf 6510329936)) (lf 954865381221548043)) (node (node (lf 5570224147) (lf 8855392018564662329398) (lf 5570224147) (lf 5570224147)) (node (lf 125907571876035) (lf 101164197412872) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076604459) (lf 999913473465630800) (lf 61030076604459) (lf 61030076604459)) (lf 1008908577555300376)) (node (node (lf 720662262378037388) (lf 9372062984415078187066) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 44535388872717) (lf 909828289194442764) (lf 44535388872717) (lf 44535388872717)) (lf 8523800679) (lf 7379472334386467536924)) (node (node (lf 58827831877675) (lf 8412697192288196706376) (lf 58827831877675) (lf 58827831877675)) (node (lf 972894631594852500) (lf 909828289865531414) (lf 972894631594852500) (lf 972894631594852500)) (lf 3195173) (lf 9150566931048665137180))) (node (node (node (lf 4630814725) (lf 8855464070661142249516) (lf 4630814725) (lf 4630814725)) (node (lf 32438948806682) (lf 8486529217773582450784) (lf 32438948806682) (lf 32438948806682)) (node (lf 15369789635) (lf 972891880533131312) (lf 15369789635) (lf 15369789635)) (lf 1117002666804314123)) (node (node (lf 5704458261) (lf 8634103147273783115830) (lf 5704458261) (lf 5704458261)) (node (lf 8412670170696942895236) (lf 909801898499457032) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 62129856929871) (lf 954873077803057176)) (node (node (lf 2886000675) (lf 1080976068271767616) (lf 2886000675) (lf 2886000675)) (node (lf 7449747535) (lf 7674539170375017906196) (lf 7449747535) (lf 7449747535)) (lf 991350) (lf 8633895967397272535068)) (node (node (lf 26391299309604) (lf 9371972920119112007752) (lf 26391299309604) (lf 26391299309604)) (node (lf 1108007568621060246) (lf 936849887898239002) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3350935) (lf 9371981903129110954012))) (node (node (node (lf 1122313) (lf 9371783759039157452854) (lf 1122313) (lf 1122313)) (node (lf 69823216705591) (lf 9150666049822886068324) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369781412) (lf 118761215950928) (lf 15369781412) (lf 15369781412)) (lf 1035913683047514136)) (node (node (lf 1237139) (lf 1008908577555349562) (lf 1237139) (lf 1237139)) (node (lf 57729259986953) (lf 7231790286609372577804) (lf 57729259986953) (lf 57729259986953)) (lf 62129856913489) (lf 981901273039798296)) (node (node (lf 125905692565667) (lf 1144034160575987776) (lf 125905692565667) (lf 125905692565667)) (node (lf 101553901283135817486237712) (lf 7674593213570546450452) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 140203706269886) (lf 1008892084880932892)) (node (node (lf 4228243495) (lf 9150593979034708475980) (lf 4228243495) (lf 4228243495)) (node (lf 52232909905995) (lf 91270203375654) (lf 52232909905995) (lf 52232909905995)) (lf 3285391) (lf 9150404810258172526636))) (node (node (node (lf 112161729912964) (lf 8633977046484216512566) (lf 112161729912964) (lf 112161729912964)) (node (lf 15235326147) (lf 720660611901636616) (lf 15235326147) (lf 15235326147)) (node (lf 1071983720075411622) (lf 7674755369545411149892) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 100059853537304)) (node (node (lf 14698111123) (lf 9150503897146556252218) (lf 14698111123) (lf 14698111123)) (node (lf 1663051) (lf 765699906978791436) (lf 1663051) (lf 1663051)) (lf 974899) (lf 1117015860944044056)) (node (node (lf 127005875298467) (lf 8043699260418551283784) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295916739) (lf 7674728321559367811092) (lf 14295916739) (lf 14295916739)) (lf 3162383) (lf 8633995046589074866204)) (node (node (lf 417811) (lf 9150593983432754987092) (lf 417811) (lf 417811)) (node (lf 69825364451407) (lf 936856485370658884) (lf 69825364451407) (lf 69825364451407)) (lf 918828887084204043) (lf 8043681230626878980140)))) (node (node (node (node (lf 1335429) (lf 9371900847131911159852) (lf 1335429) (lf 1335429)) (node (lf 9076653869361651925142) (lf 9371954915616207143002) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025113761) (lf 855775195645329446) (lf 123710025113761) (lf 123710025113761)) (lf 1116994970222805003)) (node (node (lf 14161191059) (lf 8412697182392592056374) (lf 14161191059) (lf 14161191059)) (node (lf 117111747322053) (lf 855758702970912776) (lf 117111747322053) (lf 117111747322053)) (lf 131407411962059) (lf 1116994970222805016)) (node (node (lf 1826977) (lf 1008916274136809536) (lf 1826977) (lf 1826977)) (node (lf 43985633050636) (lf 972881982512414732) (lf 43985633050636) (lf 43985633050636)) (lf 16712130791) (lf 8412490002516081475612)) (node (node (lf 129205167038635) (lf 9150566955237920948296) (lf 129205167038635) (lf 129205167038635)) (node (lf 14967054535) (lf 7674737329858134196246) (lf 14967054535) (lf 14967054535)) (lf 3211559) (lf 8634085118581622439964))) (node (node (node (lf 13221568645) (lf 9150638997438796218412) (lf 13221568645) (lf 13221568645)) (node (lf 12550758555) (lf 9371981940512506298464) (lf 12550758555) (lf 12550758555)) (node (lf 15504007331) (lf 909831590682116158) (lf 15504007331) (lf 15504007331)) (lf 1144039658134208523)) (node (node (lf 83418980732527781374738436) (lf 8634112154473037873206) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 98531217785703672605851654) (lf 8781587002582412951560) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 110620845065368920025317422) (lf 1035937872303685656)) (node (node (lf 15235063971) (lf 1026937269984591936) (lf 15235063971) (lf 15235063971)) (node (lf 7449731143) (lf 891800697082265620) (lf 7449731143) (lf 7449731143)) (lf 16712122552) (lf 837755296893321244)) (node (node (lf 97318390292645) (lf 9371981927318366765128) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101272277) (lf 7674728324857902694426) (lf 15101272277) (lf 15101272277)) (lf 3293511) (lf 9372026939125384740892))) (node (node (node (lf 106507) (lf 1008906378532094006) (lf 106507) (lf 106507)) (node (lf 17114325179) (lf 9150666050922397696102) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 14497022056) (lf 1892455) (lf 1892455)) (lf 1144000075715018776)) (node (node (lf 1677901844) (lf 1116994970222854202) (lf 1677901844) (lf 1677901844)) (node (lf 57729796874249) (lf 972858892767887372) (lf 57729796874249) (lf 57729796874249)) (lf 62129789796432) (lf 1053958868151468056)) (node (node (lf 125905692565637) (lf 1144037459110920256) (lf 125905692565637) (lf 125905692565637)) (node (lf 132506252353737) (lf 7674611227969055965204) (lf 132506252353737) (lf 132506252353737)) (lf 3227907) (lf 7527172387765978988572)) (node (node (lf 35737416622125) (lf 9371981929517390020684) (lf 35737416622125) (lf 35737416622125)) (node (lf 51683154018330) (lf 107764488863812) (lf 51683154018330) (lf 51683154018330)) (lf 3187075) (lf 8264979109117012951084))) (node (node (node (lf 385035) (lf 7822338321638029361206) (lf 385035) (lf 385035)) (node (lf 14161633475) (lf 101165808287752) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243941) (lf 999906876395864132) (lf 62129454243941) (lf 62129454243941)) (lf 981884780365135896)) (node (node (lf 1286173) (lf 8855419042361449857082) (lf 1286173) (lf 1286173)) (node (lf 129206375243971) (lf 909815095054909452) (lf 129206375243971) (lf 129206375243971)) (lf 64877763379250) (lf 1080989262411497496)) (node (node (lf 12416589991) (lf 8855355999663247949896) (lf 12416589991) (lf 12416589991)) (node (lf 1728659) (lf 972891878654083092) (lf 1728659) (lf 1728659)) (lf 3293455) (lf 8043735265026314502172)) (node (node (lf 12282388627) (lf 8855464092651374805076) (lf 12282388627) (lf 12282388627)) (node (lf 140202833862875) (lf 114359947558992) (lf 140202833862875) (lf 140202833862875)) (lf 1144008871808172043) (lf 8855337969871575646252)))) (node (node (node (node (lf 1597603) (lf 8855419034664868462636) (lf 1597603) (lf 1597603)) (node (lf 16711622839) (lf 9371972930014716657754) (lf 16711622839) (lf 16711622839)) (node (lf 123709957996704) (lf 792726999885283370) (lf 123709957996704) (lf 123709957996704)) (lf 123151745286155)) (node (node (lf 12013756563) (lf 9150566945342316298294) (lf 12013756563) (lf 12013756563)) (node (lf 125907571875973) (lf 7674728314962298044424) (lf 125907571875973) (lf 125907571875973)) (lf 130857656139978) (lf 119852807749656)) (node (node (lf 1564823) (lf 1080973869248479296) (lf 1564823) (lf 1564823)) (node (lf 114912724033677) (lf 999917873928060940) (lf 114912724033677) (lf 114912724033677)) (lf 2089207) (lf 819740898383806492)) (node (node (lf 128655344107691) (lf 8634085142770878251080) (lf 128655344107691) (lf 128655344107691)) (node (lf 16577667223) (lf 882793498230161434) (lf 16577667223) (lf 16577667223)) (lf 3326247) (lf 8486529180390187106332))) (node (node (node (lf 11074183301) (lf 7379535399074901999670) (lf 11074183301) (lf 11074183301)) (node (lf 1417373) (lf 9372026976508780085344) (lf 1417373) (lf 1417373)) (node (lf 1876069) (lf 891820490707484740) (lf 1876069) (lf 1876069)) (lf 819740897712504856)) (node (node (lf 116558702747794) (lf 8855491097756464660534) (lf 116558702747794) (lf 116558702747794)) (node (lf 15503777987) (lf 5682263784414951669772) (lf 15503777987) (lf 15503777987)) (lf 140203907735783) (lf 1144024264971190296)) (node (node (lf 12013887651) (lf 1117009263874179136) (lf 12013887651) (lf 12013887651)) (node (lf 53331750412361) (lf 87970863185940) (lf 53331750412361) (lf 53331750412361)) (lf 69826438225983) (lf 8264979100320919928860)) (node (node (lf 792728653582860428) (lf 9150666034429723279432) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16711950553) (lf 8781587012478017601562) (lf 16711950553) (lf 16711950553)) (lf 3178833) (lf 7527091331768779194412))) (node (node (node (lf 1155085) (lf 1080963973643763766) (lf 1155085) (lf 1155085)) (node (lf 532542) (lf 9372063010803357253738) (lf 532542) (lf 532542)) (node (lf 61029808136231) (lf 7674737351848366751806) (lf 61029808136231) (lf 61029808136231)) (lf 918828887084204056)) (node (node (lf 50031738707987) (lf 8043681238323460374586) (lf 50031738707987) (lf 50031738707987)) (node (lf 119311039013063) (lf 6125012663782550487052) (lf 119311039013063) (lf 119311039013063)) (lf 132507191877809) (lf 1008926169741606936)) (node (node (lf 10846928735012479320070) (lf 1117019159478976576) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 131956429430988) (lf 792714905257377812) (lf 131956429430988) (lf 131956429430988)) (lf 3318163) (lf 8412616103305648078876)) (node (node (lf 62126769446929) (lf 9372062994310682837068) (lf 62126769446929) (lf 62126769446929)) (node (lf 122060489244826) (lf 14497022112) (lf 122060489244826) (lf 122060489244826)) (lf 774704900767711243) (lf 954857684640202796))) (node (node (node (lf 1140957193) (lf 8855355989767643299894) (lf 1140957193) (lf 1140957193)) (node (lf 55530505150531) (lf 118757994332168) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454243913) (lf 118760544206918) (lf 62129454243913) (lf 62129454243913)) (lf 1053942375476805656)) (node (node (lf 15944663597068) (lf 8486529196882861523002) (lf 15944663597068) (lf 15944663597068)) (node (lf 128656552321218) (lf 7305658327697637818380) (lf 128656552321218) (lf 128656552321218)) (lf 1859795) (lf 1117019159478976536)) (node (node (lf 12416491657) (lf 8265096218100487585864) (lf 12416491657) (lf 12416491657)) (node (lf 5704925252) (lf 999917874464931860) (lf 5704925252) (lf 5704925252)) (lf 3227927) (lf 8634031075386093895708)) (node (node (lf 3422855189) (lf 8855473099850629562452) (lf 3422855189) (lf 3422855189)) (node (lf 17114603743) (lf 747687705076613156) (lf 17114603743) (lf 17114603743)) (lf 900819985864507403) (lf 8043699245025388494892))))) (node (node (node (node (node (lf 548869) (lf 9371864818334892130348) (lf 548869) (lf 548869)) (node (lf 1499191) (lf 9150666041026793046100) (lf 1499191) (lf 1499191)) (node (lf 6510329936) (lf 118759605174308) (lf 6510329936) (lf 6510329936)) (lf 1144014369366392843)) (node (node (lf 1204243) (lf 8412670160794827784246) (lf 1204243) (lf 1204243)) (node (lf 46734412128261) (lf 891813890416492552) (lf 46734412128261) (lf 46734412128261)) (node (lf 66528037642313) (lf 1071975472126869578) (lf 66528037642313) (lf 66528037642313)) (lf 900822184887795736)) (node (node (lf 10537361549) (lf 9371981919621785370682) (lf 10537361549) (lf 10537361549)) (node (lf 44535388921925) (lf 7674638245168773726220) (lf 44535388921925) (lf 44535388921925)) (lf 8523817079) (lf 1144046255204073496)) (node (node (lf 101166882275464) (lf 9150539933640156676168) (lf 101166882275464) (lf 101166882275464)) (node (lf 119311307415701) (lf 118757994446870) (lf 119311307415701) (lf 119311307415701)) (lf 3195163) (lf 8412697168098940895260))) (node (node (node (lf 2483101701) (lf 9150593961442522431532) (lf 2483101701) (lf 2483101701)) (node (lf 34088820293674) (lf 9150666044325327929434) (lf 34088820293674) (lf 34088820293674)) (node (lf 7181492323) (lf 1071975469979385898) (lf 7181492323) (lf 7181492323)) (lf 1080973869248479239)) (node (node (lf 5704425491) (lf 9150593966940080570422) (lf 5704425491) (lf 5704425491)) (node (lf 8412670172896167502018) (lf 8191246156226359771144) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1957999) (lf 136347495432216)) (node (node (lf 1335331) (lf 1008918473160097856) (lf 1335331) (lf 1335331)) (node (lf 114362968211596) (lf 720658413683654676) (lf 114362968211596) (lf 114362968211596)) (lf 2039929) (lf 8264961085922410414108)) (node (node (lf 26941055131661) (lf 8634103157169387765832) (lf 26941055131661) (lf 26941055131661)) (node (lf 16577519767) (lf 7674638252865355120666) (lf 16577519767) (lf 16577519767)) (lf 3244337) (lf 8634112140179386712092))) (node (node (node (lf 188423) (lf 8486340043499488362550) (lf 188423) (lf 188423)) (node (lf 69823350956091) (lf 8855491123045232099428) (lf 69823350956091) (lf 69823350956091)) (node (lf 57181383196708) (lf 108864000032838) (lf 57181383196708) (lf 57181383196708)) (lf 981870486713761816)) (node (node (lf 1252013892092182534) (lf 900822184887844922) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 40136939708425) (lf 6493920523659648335884) (lf 40136939708425) (lf 40136939708425)) (lf 139654084813030) (lf 1080976068271767576)) (node (node (lf 6778298373) (lf 1053962166686400576) (lf 6778298373) (lf 6778298373)) (node (lf 53331750395921) (lf 7305649324896429572116) (lf 53331750395921) (lf 53331750395921)) (lf 140204243271902) (lf 900805692213428252)) (node (node (lf 3154468903) (lf 9150539935839179931724) (lf 3154468903) (lf 3154468903)) (node (lf 136904298930377) (lf 118758262964260) (lf 136904298930377) (lf 136904298930377)) (lf 3309929) (lf 8486322023603420708908))) (node (node (node (lf 112711552835717) (lf 8265042165009354391606) (lf 112711552835717) (lf 112711552835717)) (node (lf 13356277955) (lf 720658412878348296) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 1071961172301643838) (lf 135805189808295) (lf 135805189808295)) (lf 1116987273641295896)) (node (node (lf 102814874558611) (lf 8855337977568157040698) (lf 102814874558611) (lf 102814874558611)) (node (lf 972891882211819716) (lf 8191048000041778364428) (lf 972891882211819716) (lf 972891882211819716)) (lf 16174940336) (lf 1035951066443415576)) (node (node (lf 12282290339) (lf 1144046255204073536) (lf 12282290339) (lf 12282290339)) (node (lf 6107586627) (lf 7674701299961603538964) (lf 6107586627) (lf 6107586627)) (lf 3195149) (lf 8265060165114212745244)) (node (node (lf 450611) (lf 8486511196778003169364) (lf 450611) (lf 450611)) (node (lf 53332690034767) (lf 999903581619077182) (lf 53332690034767) (lf 53332690034767)) (lf 1116978477548142603) (lf 1116987273641459756)))) (node (node (node (node (lf 548899) (lf 8486457131592242069548) (lf 548899) (lf 548899)) (node (lf 105015642742935) (lf 8486511200076538052698) (lf 105015642742935) (lf 105015642742935)) (node (lf 794704) (lf 909828290939273254) (lf 794704) (lf 794704)) (lf 1026922976333217803)) (node (node (lf 10134659219) (lf 9150539923744552026166) (lf 10134659219) (lf 10134659219)) (node (lf 117111747289283) (lf 7231979435594699227144) (lf 117111747289283) (lf 117111747289283)) (node (lf 60480320979018) (lf 1071978771601277022) (lf 60480320979018) (lf 60480320979018)) (lf 1026922976333217816)) (node (node (lf 1319067) (lf 918844280247222336) (lf 1319067) (lf 1319067)) (node (lf 43985633099844) (lf 118759604977676) (lf 43985633099844) (lf 43985633099844)) (lf 8523800631) (lf 7527046286976412385308)) (node (node (lf 58827831861283) (lf 8486484168583169130568) (lf 58827831861283) (lf 58827831861283)) (node (lf 117112082825364) (lf 936849887629803542) (lf 117112082825364) (lf 117112082825364)) (lf 3227941) (lf 9371927859933582409756))) (node (node (node (lf 9463472261) (lf 9150611975841031946284) (lf 9463472261) (lf 9463472261)) (node (lf 12819325107) (lf 8855464099248444571744) (lf 12819325107) (lf 12819325107)) (node (lf 15369789603) (lf 118759067811888) (lf 15369789603) (lf 15369789603)) (lf 1144034160575987719)) (node (node (lf 1946329093) (lf 8855464076158700388406) (lf 1946329093) (lf 1946329093)) (node (lf 8412670172896167501956) (lf 972891877848776712) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 69826572574823) (lf 981894675969933336)) (node (node (lf 11208532131) (lf 1117004865827602496) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 972862191839690772) (lf 5302214727) (lf 5302214727)) (lf 991336) (lf 8855256896282189807644)) (node (node (lf 26391299309580) (lf 8634112164368642523208) (lf 26391299309580) (lf 26391299309580)) (node (lf 1108004269683425430) (lf 118759605092378) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3162439) (lf 9150638988642703196188))) (node (node (node (lf 9739988966106397196292) (lf 900819985864589366) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11732696719070832541742) (lf 9372026978707803340900) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 125909249589412) (lf 999913478834339920) (lf 125909249589412) (lf 125909249589412)) (lf 1053928081825431576)) (node (node (lf 12282159251) (lf 1026922976333267002) (lf 12282159251) (lf 12282159251)) (node (lf 57729796874309) (lf 7305577262904345001996) (lf 57729796874309) (lf 57729796874309)) (lf 62129856913457) (lf 1008922871206674456)) (node (node (lf 11611185285) (lf 1026943867054456896) (lf 11611185285) (lf 11611185285)) (node (lf 123709085556937) (lf 972868788909555732) (lf 123709085556937) (lf 123709085556937)) (lf 1148553160883421374) (lf 1026906483658850332)) (node (node (lf 7449468967) (lf 9371954907919625748556) (lf 7449468967) (lf 7449468967)) (node (lf 52232909840411) (lf 118758665617450) (lf 52232909840411) (lf 52232909840411)) (lf 3309935) (lf 9371765739143089799212))) (node (node (node (lf 112161730035853) (lf 8855337975369133785142) (lf 112161730035853) (lf 112161730035853)) (node (lf 13624729795) (lf 7231817306008113594376) (lf 13624729795) (lf 13624729795)) (node (lf 1108012517094375590) (lf 909834883848290372) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 900819985864507416)) (node (node (lf 14698373275) (lf 8265096210403906191418) (lf 14698373275) (lf 14698373275)) (node (lf 58829174317131) (lf 792721504743063564) (lf 58829174317131) (lf 58829174317131)) (lf 811091) (lf 1144037459110920216)) (node (node (lf 126456052375714) (lf 8412634141893413404744) (lf 126456052375714) (lf 126456052375714)) (node (lf 14295916691) (lf 7674737328758622568468) (lf 14295916691) (lf 14295916691)) (lf 3211535) (lf 8855355975473992138780)) (node (node (lf 3959873587) (lf 9371954912317672259668) (lf 3959873587) (lf 3959873587)) (node (lf 1576329145255452762) (lf 107762877792324) (lf 1576329145255452762) (lf 1576329145255452762)) (lf 981879282806915083) (lf 8265042159511796252716)))) (node (node (node (node (lf 1597573) (lf 8412697176895033917484) (lf 1597573) (lf 1597573)) (node (lf 9076626847213796245654) (lf 8486529214475047567450) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622460577) (lf 8191246172719034187814) (lf 123709622460577) (lf 123709622460577)) (lf 1144016568389681163)) (node (node (lf 10403111059) (lf 8486484158687564480566) (lf 10403111059) (lf 10403111059)) (node (lf 125907840344261) (lf 8781505937789120135176) (lf 125907840344261) (lf 125907840344261)) (lf 131407411962027) (lf 1144016568389681176)) (node (node (lf 1269911) (lf 1026930672914726976) (lf 1269911) (lf 1269911)) (node (lf 114912724082885) (lf 8191210129628363997196) (lf 114912724082885) (lf 114912724082885)) (lf 2040055) (lf 8633850931400998748188)) (node (node (lf 129205167022243) (lf 9371927884122838220872) (lf 129205167022243) (lf 129205167022243)) (node (lf 14967054487) (lf 1071975468637208598) (lf 14967054487) (lf 14967054487)) (lf 3227943) (lf 8855446047466539712540))) (node (node (node (lf 10000375941) (lf 9371999926323713490988) (lf 10000375941) (lf 10000375941)) (node (lf 855786745484361882) (lf 9150639026026098540640) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15772442819) (lf 118760007991358) (lf 15772442819) (lf 15772442819)) (lf 1144040757645852679)) (node (node (lf 117108525670547) (lf 8855473083357955145782) (lf 117108525670547) (lf 117108525670547)) (node (lf 12027736546106405347334) (lf 118756383457288) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 110621361578709332299202606) (lf 1053952271081603096)) (node (node (lf 11476983971) (lf 1035944469373550656) (lf 11476983971) (lf 11476983971)) (node (lf 7449862223) (lf 909815095591780372) (lf 7449862223) (lf 7449862223)) (lf 136905708208312) (lf 7379535384781250838556)) (node (node (lf 11611234445) (lf 8855491107652069310536) (lf 11611234445) (lf 11611234445)) (node (lf 14564368585) (lf 882790196339834906) (lf 14564368585) (lf 14564368585)) (lf 3342663) (lf 9372062967922403770396))) (node (node (node (lf 221195) (lf 1026920777310011446) (lf 221195) (lf 221195)) (node (lf 17114325175) (lf 9372026979807314968678) (lf 17114325175) (lf 17114325175)) (node (lf 61029942616135) (lf 7305793463174249873470) (lf 61029942616135) (lf 61029942616135)) (lf 819749693805658136)) (node (node (lf 1677885448) (lf 1144016568389730362) (lf 1677885448) (lf 1677885448)) (node (lf 114912455614661) (lf 8191020978444014092300) (lf 114912455614661) (lf 114912455614661)) (lf 62129789796400) (lf 1080980466318344216)) (node (node (lf 1026915284114751620) (lf 1080989262411497536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1080987069898653896) (lf 972870987932844052) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 3252619) (lf 7822320292945868685340)) (node (node (lf 35737416605713) (lf 9150639015030982262860) (lf 35737416605713) (lf 35737416605713)) (node (lf 50033282596890) (lf 108864000491590) (lf 50033282596890) (lf 50033282596890)) (lf 3219847) (lf 9150422824656682041388))) (node (node (node (lf 647179) (lf 8412634131997808754742) (lf 647179) (lf 647179)) (node (lf 15235375299) (lf 882793497022201864) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 972891882009526342) (lf 66527500755045) (lf 66527500755045)) (lf 1008906378532012056)) (node (node (lf 15944730714125) (lf 9150566947541339553850) (lf 15944730714125) (lf 15944730714125)) (node (lf 129207314784459) (lf 87970326315020) (lf 129207314784459) (lf 129207314784459)) (lf 2023651) (lf 1117018059967332376)) (node (node (lf 12416508041) (lf 9150503904843137646664) (lf 12416508041) (lf 12416508041)) (node (lf 14698569923) (lf 8191291198819703324692) (lf 14698569923) (lf 14698569923)) (lf 3326223) (lf 8265096193911231774748)) (node (node (lf 12550824099) (lf 9150611997831264501844) (lf 12550824099) (lf 12550824099)) (node (lf 15101321435) (lf 14496825448) (lf 15101321435) (lf 15101321435)) (lf 837769590141796363) (lf 9150485875051465343020)))) (node (node (node (node (lf 106663500726404) (lf 9150566939844758159404) (lf 106663500726404) (lf 106663500726404)) (node (lf 16644513974) (lf 8855473103149164445786) (lf 16644513974) (lf 16644513974)) (node (lf 123709555343520) (lf 118759605223466) (lf 123709555343520) (lf 123709555343520)) (lf 131948912050187)) (node (node (lf 14161240211) (lf 9371927874227233570870) (lf 14161240211) (lf 14161240211)) (node (lf 125908377247941) (lf 8191237149027105013768) (lf 125908377247941) (lf 125908377247941)) (lf 130857656139946) (lf 123151745286168)) (node (node (lf 1826967) (lf 1117002666804314176) (lf 1826967) (lf 1826967)) (node (lf 114362968260804) (lf 1071975467966119948) (lf 114362968260804) (lf 114362968260804)) (lf 17114783927) (lf 7379517370382741323804)) (node (node (lf 1053944578930204834) (lf 8855446071655795523656) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14967005383) (lf 891800697484918810) (lf 14967005383) (lf 14967005383)) (lf 3244331) (lf 8634103132980131954716))) (node (node (node (lf 13221666949) (lf 7822257256844736544822) (lf 13221666949) (lf 13221666949)) (node (lf 12483657884) (lf 9372063005305799114848) (lf 12483657884) (lf 12483657884)) (node (lf 57731139018789) (lf 936856486981271620) (lf 57731139018789) (lf 57731139018789)) (lf 837755296490422296)) (node (node (lf 116558232961156) (lf 9150639002936354357302) (lf 116558232961156) (lf 116558232961156)) (node (lf 126457260597442) (lf 720657313635139596) (lf 126457260597442) (lf 126457260597442)) (lf 140203773485287) (lf 954875276826345496)) (node (node (lf 15235113123) (lf 1144030862041055296) (lf 15235113123) (lf 15235113123)) (node (lf 62128917192783) (lf 6272631656766815633428) (lf 62128917192783) (lf 62128917192783)) (lf 69826908110942) (lf 8486340029205837201436)) (node (node (lf 3288719403) (lf 9372026963314640552008) (lf 3288719403) (lf 3288719403)) (node (lf 16711885001) (lf 999917874867585050) (lf 16711885001) (lf 16711885001)) (lf 3277151) (lf 7822239236948668891180))) (node (node (node (lf 42333143965709) (lf 1116992771199598646) (lf 42333143965709) (lf 42333143965709)) (node (lf 532528) (lf 9372063014101892137072) (lf 532528) (lf 532528)) (node (lf 131407143526599) (lf 891817186803892286) (lf 131407143526599) (lf 131407143526599)) (lf 954857684640038936)) (node (node (lf 10404224881745549475850) (lf 8265042167208377647162) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 119310502125705) (lf 6272586616372495335436) (lf 119310502125705) (lf 119310502125705)) (lf 16175186128) (lf 1080983764853276696)) (node (node (lf 10847144907794593103878) (lf 1144040757645852736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 131956429430984) (lf 855785094202769428) (lf 131956429430984) (lf 131956429430984)) (lf 3178761) (lf 8486403079600620503068)) (node (node (lf 11216124826914795126800) (lf 8265123246295321624660) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122060489179290) (lf 12349341800) (lf 122060489179290) (lf 122060489179290)) (lf 819740897712504843) (lf 981879282807078956))) (node (node (node (lf 3288473613) (lf 9150503894947532996662) (lf 3288473613) (lf 3288473613)) (node (lf 46734412161093) (lf 87970057879560) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755017) (lf 999907975907491910) (lf 66527500755017) (lf 66527500755017)) (lf 1080963973643681816)) (node (node (lf 1946320908) (lf 8855464078357723643962) (lf 1946320908) (lf 1946320908)) (node (lf 128657491853515) (lf 747674510937079820) (lf 128657491853515) (lf 128657491853515)) (lf 1859763) (lf 1144040757645852696)) (node (node (lf 12416589961) (lf 8412670170690432434248) (lf 12416589961) (lf 12416589961)) (node (lf 5704925204) (lf 1071975468502990868) (lf 5704925204) (lf 5704925204)) (lf 3277079) (lf 8855392004271011168284)) (node (node (lf 409636) (lf 9150621005030519259220) (lf 409636) (lf 409636)) (node (lf 17114587355) (lf 765702103586127908) (lf 17114587355) (lf 17114587355)) (lf 954863182198259719) (lf 8412634126500250615852))))) (node (node (node (node (node (lf 286731) (lf 8043735273822407524396) (lf 286731) (lf 286731)) (node (lf 34638307581975) (lf 9372026969911710318676) (lf 34638307581975) (lf 34638307581975)) (node (lf 794718) (lf 7231979450987862016036) (lf 794718) (lf 794718)) (lf 102258876825611)) (node (node (lf 1543675923) (lf 8486457137089800208438) (lf 1543675923) (lf 1543675923)) (node (lf 55530505150469) (lf 936849886690279432) (lf 55530505150469) (lf 55530505150469)) (node (lf 13282160193960349040712) (lf 118761215295568) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 954865381221548056)) (node (node (lf 10805813397) (lf 9150639005135377612858) (lf 10805813397) (lf 10805813397)) (node (lf 44535388921869) (lf 8191147079233580695564) (lf 44535388921869) (lf 44535388921869)) (lf 8121147495) (lf 1144050653250650136)) (node (node (lf 101166882259080) (lf 9371900862525073948744) (lf 101166882259080) (lf 101166882259080)) (node (lf 118761551708356) (lf 87970997403670) (lf 118761551708356) (lf 118761551708356)) (lf 3244315) (lf 8634058096983858167836))) (node (node (node (lf 4630585349) (lf 9371954890327439704108) (lf 4630585349) (lf 4630585349)) (node (lf 34088820293658) (lf 9372026973210245202010) (lf 34088820293658) (lf 34088820293658)) (node (lf 15504023779) (lf 1071957878195994672) (lf 15504023779) (lf 15504023779)) (lf 1080973869248479243)) (node (node (lf 1946361877) (lf 9371954895824997842998) (lf 1946361877) (lf 1946361877)) (node (lf 7822338331541218279556) (lf 891787499989942280) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 62129856929895) (lf 139646432968728)) (node (node (lf 2617548835) (lf 1026932871938015296) (lf 2617548835) (lf 2617548835)) (node (lf 5436465223) (lf 7674521155976508391444) (lf 5436465223) (lf 5436465223)) (lf 8121139304) (lf 8412535038512355262492)) (node (node (lf 24741897609229) (lf 8855464086054305038408) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108007568621060294) (lf 8191147086930162090010) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3244351) (lf 8855473069064303984668))) (node (node (node (lf 319495) (lf 8855274924974350483510) (lf 319495) (lf 319495)) (node (lf 69823350956087) (lf 9150639028225121796196) (lf 69823350956087) (lf 69823350956087)) (node (lf 125909316706469) (lf 936859785516154954) (lf 125909316706469) (lf 125909316706469)) (lf 1008892084880637976)) (node (node (lf 10256632912558071889926) (lf 954865381221597242) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 57729796874311) (lf 828743704692031500) (lf 57729796874311) (lf 57729796874311)) (lf 139654017663206) (lf 1117004865827602456)) (node (node (lf 10773348923200854310916) (lf 1080983764853276736) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62128917192777) (lf 7674584206371291693076) (lf 62128917192777) (lf 62128917192777)) (lf 140204243271870) (lf 954848888547180572)) (node (node (lf 4228243499) (lf 9371900864724097204300) (lf 4228243499) (lf 4228243499)) (node (lf 1117015867454554312) (lf 891803996422455334) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3342697) (lf 8633895976193365557292))) (node (node (node (lf 94568470126724) (lf 8412616117599299239990) (lf 94568470126724) (lf 94568470126724)) (node (lf 13624713411) (lf 7674521149379438624776) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846534) (lf 7674737355146901635140) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1144008871808172056)) (node (node (lf 120407060603027) (lf 9150485882748046737466) (lf 120407060603027) (lf 120407060603027)) (node (lf 936859236700815496) (lf 693631315408535564) (lf 936859236700815496) (lf 936859236700815496)) (lf 974947) (lf 1053965465221333016)) (node (node (lf 15503515811) (lf 1144050653250650176) (lf 15503515811) (lf 15503515811)) (node (lf 1745107) (lf 972881983049285652) (lf 1745107) (lf 1745107)) (lf 3244301) (lf 8412634117704157593628)) (node (node (lf 483379) (lf 8634085149367948017748) (lf 483379) (lf 483379)) (node (lf 69825498701915) (lf 891820489096872004) (lf 69825498701915) (lf 69825498701915)) (lf 819749693805658123) (lf 7527172396562072010796)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8634031084182186917932) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7010591510958326464662) (lf 8855446081551400173658) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025179345) (lf 118759605190694) (lf 123710025179345) (lf 123710025179345)) (lf 1035930175722176523)) (node (node (lf 10403094675) (lf 9371900852629469298742) (lf 10403094675) (lf 10403094675)) (node (lf 125907840311491) (lf 7305766411889671651336) (lf 125907840311491) (lf 125907840311491)) (node (lf 60480320978986) (lf 130856380121192) (lf 60480320978986) (lf 60480320978986)) (lf 1035930175722176536)) (node (node (lf 1319063) (lf 954873077803057216) (lf 1319063) (lf 1319063)) (node (lf 43985633099788) (lf 7453340366678639755276) (lf 43985633099788) (lf 43985633099788)) (lf 7986798647) (lf 7822194192156302082076)) (node (node (lf 90068884478223274941366282) (lf 8634058121173113978952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14967054547) (lf 118759605059606) (lf 14967054547) (lf 14967054547)) (lf 3309861) (lf 8412724189696705167388))) (node (node (node (lf 10000343173) (lf 9150620983040286703660) (lf 10000343173) (lf 10000343173)) (node (lf 12819325083) (lf 9150612004428334268512) (lf 12819325083) (lf 12819325083)) (node (lf 15772475619) (lf 1071975470382039088) (lf 15772475619) (lf 15772475619)) (lf 1144034160575987723)) (node (node (lf 5704491029) (lf 9150611981338590085174) (lf 5704491029) (lf 5704491029)) (node (lf 56630151028807) (lf 8191291192222633558024) (lf 56630151028807) (lf 56630151028807)) (lf 69826438324327) (lf 1008916274136809496)) (node (node (lf 11476967587) (lf 981901273039798336) (lf 11476967587) (lf 11476967587)) (node (lf 6375989323) (lf 101165808386068) (lf 6375989323) (lf 6375989323)) (lf 136905775325369) (lf 9150404801462079504412)) (node (node (lf 24741830492172) (lf 8855473093253559795784) (lf 24741830492172) (lf 24741830492172)) (node (lf 1108007568620961942) (lf 7453340374375221149722) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3211591) (lf 9371999917527620468764))) (node (node (node (lf 9740205138888510980100) (lf 954863182198341686) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819325111) (lf 9372063007504822370404) (lf 12819325111) (lf 12819325111)) (node (lf 125909249589412) (lf 114361558171728) (lf 125909249589412) (lf 125909249589412)) (lf 1080949679992307736)) (node (node (lf 1499287) (lf 1035930175722225722) (lf 1499287) (lf 1499287)) (node (lf 44535120437257) (lf 7453151215494289850380) (lf 44535120437257) (lf 44535120437257)) (lf 62129856716849) (lf 1026937269984591896)) (node (node (lf 15369347237) (lf 1080987063388209216) (lf 15369347237) (lf 15369347237)) (node (lf 132505178579145) (lf 747678908983590932) (lf 132505178579145) (lf 132505178579145)) (lf 3187075) (lf 1116978477548437532)) (node (node (lf 7449600047) (lf 8855464088253328293964) (lf 7449600047) (lf 7449600047)) (node (lf 51683154083914) (lf 118759068270640) (lf 51683154083914) (lf 51683154083914)) (lf 3342703) (lf 7379535393577343860780))) (node (node (node (lf 918828892453707908) (lf 9150485880549023481910) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 14161600707) (lf 7674539163777948139528) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720617126) (lf 8191291225207982391364) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 918834384642424856)) (node (node (lf 120409073868947) (lf 9150539925943575281722) (lf 120409073868947) (lf 120409073868947)) (node (lf 58829979623499) (lf 882793497290637324) (lf 58829979623499) (lf 58829979623499)) (lf 811059) (lf 1035953265466703896)) (node (node (lf 11879637157) (lf 8486421118188385828936) (lf 11879637157) (lf 11879637157)) (node (lf 1794259) (lf 7674755343157132083220) (lf 1794259) (lf 1794259)) (lf 3244303) (lf 9150503880653881835548)) (node (node (lf 12550856883) (lf 8486529211176512684116) (lf 12550856883) (lf 12550856883)) (node (lf 1576329145188302926) (lf 936857584882286662) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 1026915279751708683) (lf 8412616112101741101100)))) (node (node (node (node (lf 1335443) (lf 8486484153190006341676) (lf 1335443) (lf 1335443)) (node (lf 9076653869361651826838) (lf 8855464095949909688410) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709958062288) (lf 999890383721447462) (lf 123709958062288) (lf 123709958062288)) (lf 112155286831115)) (node (node (lf 12013723795) (lf 8634058111277509328950) (lf 12013723795) (lf 12013723795)) (node (lf 125908377215173) (lf 7305793433487435923464) (lf 125908377215173) (lf 125908377215173)) (lf 131407411765419) (lf 109955995140120)) (node (node (lf 1564827) (lf 1035937872303685696) (lf 1564827) (lf 1564827)) (node (lf 114912724082829) (lf 891789699013197836) (lf 114912724082829) (lf 114912724082829)) (lf 16712130743) (lf 9150359765465805717532)) (node (node (lf 102266125508770) (lf 8412724213885960978504) (lf 102266125508770) (lf 102266125508770)) (node (lf 16577667271) (lf 765699907918315546) (lf 16577667271) (lf 16577667271)) (lf 3260711) (lf 9150593952646429409308))) (node (node (node (lf 11074117765) (lf 9150666019036560490540) (lf 11074117765) (lf 11074117765)) (node (lf 1532077) (lf 9371999954911015813216) (lf 1532077) (lf 1532077)) (node (lf 15772442787) (lf 999903583229689918) (lf 15772442787) (lf 15772442787)) (lf 1144046255204073483)) (node (node (lf 117108525670533) (lf 9150620988537844842550) (lf 117108525670533) (lf 117108525670533)) (node (lf 12027736546106338197510) (lf 999873891047030792) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 132507192090855) (lf 1080973869248479256)) (node (node (lf 12013854883) (lf 1053958868151468096) (lf 12013854883) (lf 12013854883)) (node (lf 1712209) (lf 936836693356052500) (lf 1712209) (lf 1712209)) (lf 16711876792) (lf 7822257242551085383708)) (node (node (lf 97318390243469) (lf 9150639012831959007304) (lf 97318390243469) (lf 97318390243469)) (node (lf 16711885013) (lf 8191291202118238208026) (lf 16711885013) (lf 16711885013)) (lf 3195211) (lf 819749694476828716))) (node (node (node (lf 352267) (lf 1035927976698970166) (lf 352267) (lf 352267)) (node (lf 139650796044470) (lf 9372063008604333998182) (lf 139650796044470) (lf 139650796044470)) (node (lf 61029942616103) (lf 972885284402790462) (lf 61029942616103) (lf 61029942616103)) (lf 94562295316504)) (node (node (lf 1269787) (lf 7527172404258653405242) (lf 1269787) (lf 1269787)) (node (lf 119310502125765) (lf 666609717644263436) (lf 119310502125765) (lf 119310502125765)) (lf 62129789599792) (lf 1117009263874179096)) (node (node (lf 1368103) (lf 1117018059967332416) (lf 1368103) (lf 1368103)) (node (lf 123159329734856) (lf 828759098391920660) (lf 123159329734856) (lf 123159329734856)) (lf 3260675) (lf 8043681221830785957916)) (node (node (lf 62126769446957) (lf 9150666036628746534988) (lf 62126769446957) (lf 62126769446957)) (node (lf 120410684874907) (lf 111063023747146) (lf 120410684874907) (lf 120410684874907)) (lf 136347495104523) (lf 900814488306450476))) (node (node (node (lf 647215) (lf 8486421108292781178934) (lf 647215) (lf 647215)) (node (lf 1613893) (lf 891800696276959240) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 8191291226307494019142) (lf 57731273498697) (lf 57731273498697)) (lf 1026920777309929496)) (node (node (lf 1946370068) (lf 8412724206189379584058) (lf 1946370068) (lf 1946370068)) (node (lf 129207314768067) (lf 1071944681640542220) (lf 129207314768067) (lf 129207314768067)) (lf 2023635) (lf 1144039658134208536)) (node (node (lf 12416589989) (lf 9371864833728054919240) (lf 12416589989) (lf 12416589989)) (node (lf 14698569875) (lf 936830093333495828) (lf 14698569875) (lf 14698569875)) (lf 3277077) (lf 8412670146501176623132)) (node (node (lf 12550824083) (lf 9371972926716181774420) (lf 12550824083) (lf 12550824083)) (node (lf 17114603743) (lf 130852622024808) (lf 17114603743) (lf 17114603743)) (lf 100059853537291) (lf 9371846803936382615596)))) (node (node (node (node (lf 1089541) (lf 9371927868729675431980) (lf 1089541) (lf 1089541)) (node (lf 1531963) (lf 9371981937213971415130) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 972881984525680682) (lf 1859683) (lf 1859683)) (lf 139646432968715)) (node (node (lf 7748434236364146507923) (lf 8412724203990356328502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 117111747289221) (lf 882780300735184904) (lf 117111747289221) (lf 117111747289221)) (lf 130857655943338) (lf 125351036977176)) (node (node (lf 1827007) (lf 1144024264971190336) (lf 1827007) (lf 1827007)) (node (lf 936861435992506508) (lf 999876090070286348) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023655) (lf 7527091322972686172188)) (node (node (lf 128655344099490) (lf 9150593976835685220424) (lf 128655344099490) (lf 128655344099490)) (node (lf 16577716423) (lf 909815095994433562) (lf 16577716423) (lf 16577716423)) (lf 3309867) (lf 8855464061865049227292))) (node (node (node (lf 13221798021) (lf 8043618185729653817398) (lf 13221798021) (lf 13221798021)) (node (lf 1564735) (lf 8855473108646722584676) (lf 1564735) (lf 1564735)) (node (lf 57181383442500) (lf 107764488405060) (lf 57181383442500) (lf 57181383442500)) (lf 85766202163224)) (node (node (lf 954848892909928580) (lf 9150666024534118629430) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1646665) (lf 6051198665889813790732) (lf 1646665) (lf 1646665)) (lf 1144046262788374758) (lf 1008918473160097816)) (node (node (lf 8338730055520019054755) (lf 1008926169741606976) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 53331750395977) (lf 6493992585651732906004) (lf 53331750395977) (lf 53331750395977)) (lf 69826908110910) (lf 8855274910680699322396)) (node (node (lf 3288719399) (lf 9372062992111659581512) (lf 3288719399) (lf 3288719399)) (node (lf 123709622493385) (lf 1071975468905644058) (lf 123709622493385) (lf 123709622493385)) (lf 3318163) (lf 8043600165833586163756))) (node (node (node (lf 42334217805837) (lf 7527172402059630149686) (lf 42334217805837) (lf 42334217805837)) (node (lf 1597507) (lf 5460866824533992112136) (lf 1597507) (lf 1597507)) (node (lf 127008828350631) (lf 8781541996272953114686) (lf 127008828350631) (lf 127008828350631)) (lf 981879282806915096)) (node (node (lf 10404369013426299748362) (lf 8412616119798322495546) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 119311039013061) (lf 6493947545257412608012) (lf 119311039013061) (lf 119311039013061)) (lf 16175186096) (lf 1117012562409111576)) (node (node (lf 10847144912192639614982) (lf 1080992560946430016) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728595) (lf 891813891221798932) (lf 1728595) (lf 1728595)) (lf 3227913) (lf 8855337961075482624028)) (node (node (lf 16174686381) (lf 9150566961834990714964) (lf 16174686381) (lf 16174686381)) (node (lf 120410617757850) (lf 891817190561988670) (lf 120410617757850) (lf 120410617757850)) (lf 1026906483658555403) (lf 1008900880973955116))) (node (node (node (lf 3288473609) (lf 9371864823832450269238) (lf 3288473609) (lf 3288473609)) (node (lf 55530505183301) (lf 7674593206973476683784) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642341) (lf 8781650087062056714310) (lf 66528037642341) (lf 66528037642341)) (lf 1116992771199516696)) (node (node (lf 88521223397517) (lf 9150611983537613340730) (lf 88521223397517) (lf 88521223397517)) (node (lf 1053962173263995074) (lf 828755799320117260) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1728691) (lf 1117021358502264856)) (node (node (lf 101166882275492) (lf 8486457146985404858440) (lf 101166882275492) (lf 101166882275492)) (node (lf 46734747664404) (lf 720660612841160726) (lf 46734747664404) (lf 46734747664404)) (lf 3293463) (lf 9150539909450900865052)) (node (node (lf 409620) (lf 9371981933915436531796) (lf 409620) (lf 409620)) (node (lf 1827035) (lf 792723701350400036) (lf 1827035) (lf 1827035)) (lf 1026920777309929479) (lf 8486421102795223040044))))))
set_option maxRecDepth 524288 in
private def p23348 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x367e0eb82589b2b14546ca4d9d88421094455445d872609c42a2845d0579366e1c984669b3300ec05e4d9788c605b206ec08901b936561dd85309b271274556404d80fe01326c8c08701122aea676c04519d917562ea858701b9363e01f801c9b1b10c4290850089630ecc1dc82a687d70fac258853c9b17108422040c18a2e14ca05dc0c1002202ea6c4c29508910ab613682bc854b0a9400a82ac9b0f099c1534d858a62360e27a844a9b0307940fe4d7f89fa113a6bec3e7080d35ee1b483889af30bd46964d7785060c426bac4ed06f535ce1b4838c9ae3091411441ad80a6015c0d64d6f853a0e326b6c52307610e2e1b3838a9ad70d4c20e4d6983ca091c1054d6789f6112c224803f04d20a9a6b2c3670711358e14e844e9ac310a424d4d5f85ea0f626aec42b0891356e14b84489ab310b400e4d5787ce0f4a115c4f104553556282852a9aa70df46a8c4e90a55353e273843e9a9b02dc1c64d4b885a10ac00e4d4986d20f626a3c0e91a8b0dbc1ed4d43876610620d6c1d70359183e0c9849c8bc334fc2f0860e9a8310a42254d3f80aa015c69d4d3d8972137269dc1e7045534e609781989a6f015402980f88bc30154029823901f217822d9c423092116c602385b30b6233a467c800702b934d601c80689a670bf41808267064916de15985b7009d2fa6217849a95e72bcc1858be89a630dbc1ec4d2f8a36151a696c36f07e20f6268bc4c51a2e130a230c45d08c21402675c3f7082d09be138826f0a0130ce675815c97172e2c6194d2b84d60a9a694c367070d0ad627a853282bf0ad40af4d278a360fdc2a44d2588521122691c4b9093d348626d81e09a3f10842214d1d8792037a2d5c22101b904e61da83670271166e2d5859a9a3700fc1534d1984d60aaa259c1bf08ae13342594cf78852128215accf70569345e217846c9a2b079c1124061834a0182062c0c51972155a689c265054d171e00d82a88697171c1a54d11996e0552687c51b0a89340e04480c499cb0d3c2724ce384ca0aa22b4c31b00d5063e13282aa80c301842b4818e8bab33d4062426b84d609a428045d38a360fdc2a245978b2e32e4064459d806e04242ce45d18a46086210bc10900cd083e10784f9042d173e0b08cf70565173604480c88ab7014c2ad4049808e3392002c04900090ea61d483aa849b011c12645bb839616ea027c043009d0136021804c81bb015406e415b808e056a031c05300c5063e02b818e81bf015406f42b380920aca030c05300c10ac602482b0856f012415b42b580920ad20afc04702bd058e023816282c3011c0b040c9808a0322062c0450189031e02280c685e3016417845cb86860c322a9c5d10aa516362e8858c8b8f174c68145ab8b56173a2e2c5ab0b8d17062d585c08b7f16fc2e645bd8b7e17122c7c5bf0b1d162e2e585bc8ab317542c5400f8ab2003a2abc557001d154e2a9800e997f00ec65f4c0d8a2614c22d3c50f09e516760dc80668aab0ef465a419180aa08840448047039604ac10381910aaa16722cac36f07bd09360e5822119c609342ca85d10b4d2e2e6068207171516e62d585b89a1b0d3c18e45838ba6160a653c2b9075915c60198ca682bb011c0ae40798ae201e22adc55b00c515de2e585769a170d4c27245b78b5a15722d7c5af0baa16da2b5c04300f215ac2e9855d009e000c6724d0986a213922ddc0550112081c2b7434b8b760d2a2bac57500f1341e29d824c9a0b01e42b585d30aba013a111c22309e5340e2b5807899cb33940ae455f8abe16922d4c5cb0b5115b667a85868aa3003c03c856d0aa116d62d585b48ab7156c03c459f848a09622b4c59f0b7e15a2369c1b70b21193632680a701561dea326c6d3015e1932680c36106f915ce2b9807899ff079c0ff4cfd88ea14a267dc1ed0496089a2d1c1e703f915ee2e885948abf17442af456f808a01e42b785558aaa15ec06445a1805e01422ccc5a103b9164601b80668ac7011c2d1455b8ad6174c2b1454f80fa06a40ee40058b2216642a7855b0aba16cc0024cf98ade01e2002c005009d16c62e885b099ef16642df85b28b4704ac0ae45658aca17542d14cf399e601e267ac5d10af533ce2bd85d10add001600282b299e30b541544ceb99d61642677c5d30b2116162ea85848b5b174c2d6456d8baa15b2676c0790ade15542bd80c48afb15f42e5859699d7174c2ae4ce98ab61662673c423091933962cc80790ab615ca671c12b02b5168603c85a10ba615aa01ac03500cd3386285853e99bf0cdc18e4cdd8a0a14a266dc4bb0a8d04e61498386826f04dc09c850099b30f0c2984cd78a0e11f42934cd581b203da669c5050a81334628b8530999f32dc00e4ccd8a1a1502665c33709b933262888546998f005c00c8438998b04f40cc4cc38a1a091c1044cc1802200641534cbf812202e265ec26d05f12ab6136830095472ab41638aa29977147c15e4cb98b9615f265bc131026614021d4c51f057a0ea265ac5150a6132ce27a84fb075532c63f2823711a532be2888534875f0ebc27b83a8995b0eac1d4851f195532961338ca499570b54654c2650579329e1708050994b0c5417c4ca385de0f3a650c135032d327e17783d4993b1424295436d86d60db400e4c9b8a5613ac0fe4c9983ae136264bc1ed0482089264ac1d70355324e1a083471395) (q (ReplayFast.packedGroup 6 0x17c1884f4380be03e27a0c1e51e613cfe2528f3d83a2137a79dc16908d93ce60a084509e6f07fc278837e9e6b14ac27485050a5a326c1bd843d0f453cce29083b1041a11aa798c14103f93cbe77482fa81df0ddc07783da9e5b0cdc2724f2b84a23ca628e85489e4f2cc459982c316750b961a982e49e4b02bc6a94f23867e1032790c1ef1b193c7e13682fa9e3b0b9401982e89e37220412389e09e33016c07c4f178a361402238c51308e13c5667f81ff03ca210a789c0b500393c4623f84830ebd3a6600e80b91d313c3e23f8481136d353614f8d4c9e1b043420c4f0b81720e32784c0d91a753c1e00c801501793c161b8801c9e07074412e4f0186a2105a77fc4f103f93bf628682470a7d3bee0b4846a9df309d41804ef7815e33fa77ac51908e13bce1808ee984ea3ba2778c13d025e112a777c19f00360c02776c4fb09ea0e9a775c2951c291cae3d68251193a1caa774c26708913b9e23f852c9dcb31ec2934ee386e63b8604683b09dbf109c76a4edd884211cc21f4edb86c2108476cc1e50b4d3b5e767898e9dab144c2334ed3895212bc4d74ed1815e02ac3294ecf86c23832766c01d03ee2ad61b9850095472a8c55a4ecb86e603346b64ec9815e02ac31f434b81060d2a763c3511a653b1611f8d149d0b3a144da44e3866e138a761c0af06f93b060578dd89d7f13bc0ff4ebd8282080a75dc0af03fd3ae605580af0c8d3ade20f84909d6b02bc1014eb3829e1142758c76108fe1d7a757c34709b13ab60a7844a9d5702bc1c04ea9868e1032753c5110a91360e6c185489d4b077c272455b866a156a751c37d1d4313c40ff4e9f83823a76041859888bb0e5c22e406180fa0182709c4751c5536c613f8e12808f011c6d84e8f89fa3a3a031c02900c539761658e5c9c3312a470c4da988ea36a22eac0890ba933162398d8a892b12546624e9b85fa0bec1b48e9984ce0e3274bc3b51a513a5621284909d270efc20b4d9b9b3614c2748c3f10772105a747c235046e3312002c4fd08d9000e00180049c8304ac7204e8d87fa351247dc47f08f223ea745c2831b492c4e5898bb09d13120423d848514813a1e74289b3094e26e2742c4ad095226b263ac42708cd2a8e63a8aa2956b31d455a4e6192fa02bc3ad4c759cc231d2741c473090211fc4d84e819352369c4d14e7f824e072c0ad4e7d8e1a1c4c141870e9cf70da41ed4e798a0209ac5abc433003904d609a8198809b008c0264b418a3e119a096c12d02d929865ab8a6102f22d022c6c03900cd159e2b3858d028d39de25b846a9ceb0d841bd4da39b460eb22c7c58f028d39ce0eb825c9ce305dc2254e6f89f60e32736ce5f078d39761638e5c9cd70b0454f40638352018a734c5c10b01399e093815a9ccb13fc27c83b09cc7050c1014e6185960b246434563838a158a63dc4eb03fd31d663a82d318f5397e1b3838c9cbb0b0c54d4e5b884e112a237c4fb09ea0eb2235c46f09ea11aa578cb9d01ea2bc26b7c3671add16de17a849a85e3098c17840c184360302001c00d000616da648c2c917e116b62ae85ad056131fe16482c7156d306605583808abf157c0ee4c17847e08625c0cb2f01a22e0260acc7f182e305422a8c1898ff324463e845718fd324622c845b192139661238ccc9caf09740a081d10301395628885329ca7109c2364005800a0572728c19f046e0662016c02d00a1393e13382f89c9b14742a34e4b879a037a683c1cf1a0d15ce02285729c930dc413a85009c8307140b14e3f854600ec2274dc79a4e08fc6e38e3f04b6234271fc5091a4e094442d8e39847e096a6e3cd270ba6141c2848dc704aa38fa6e3ce411a4e08fc28484eb1b72391c44c87c91b8e38e2723c2551a4d391613b837a9c8702a41be4e419a4e08fc1fb84eb1a8a035c1134e3f916a12f445d4493892638f613a82fa9bd30ecc6df810f1bd138ee090841a9c7308ec3964e379c6a192405587769c6b029c05786ce9c6703641e84e318a2214c2717c4bb1c5b14642a24e2b8a0e149a714c3671c4f148c2804535843614d2712c28106fe13b42214e2385023886211843e9c3f13a41be4e1d86de0f6415683b09c3709fc241843e9c333834276848c9c2f0bd41914e15884e1122709c4771c23108421f4d878896112401f8d869c1f017c1894e0d87ce0f3a705c4a71c1310942464e0785160a6c00e4e05848e096a701c03900dd380615c846c986730cc0274dff87c610226fec50f084a13ca66dc51919b537ee11f85469bf311dc21f4df783da092c6dc4df58a2a14ca6f9c50f084213ca6f8c5130a6537be1a184089bdb09f41bd4deb877614da6f4c36707ee146c1d54de788fe14a220ec34d08393796141843e9bc712dc26f4de1815607fa6efc23f1a4d37760f28ddb814e07fa6ecc1e503fd329e28f8ca69baf0ecc6b24dd5884611026e9c2ef091937461b08dcf81560df26e6c4270a01372e2128dc98316123a589cb6701ea2c4a6e3c0d9044d37161228cd29b87090412d4dc1894a127a6dfc3f7083136f601c806a9b7712bc6704db98316089209dc13b027a14026dbc057037a15ca6dac06b047601a26d9cd45060136c60e58cf89b5f06cc6d6c12f032d00c601880509b5711dc2224da9890611fc4d74da788f211f423a89a69b4b108c2214da389f611b26d0c5090a4d0c1e18383051595) (ReplayFast.packedGroup 6 0x8e405f8f5b155a0bac1808275042e3b542528ce71e421dda10bc30104e609d427882eb042e12942d48511045a3a9a2d4cce713ee24cc4f78885048e36ea10bc2170e2a0bac2d484dd06a23d4440589348b5327dc40989ff130e152e0a184771ba913c60f785170a0107267ad8ef3039202fc7178217094a38220e4cf5b1de60722248cee905fd07260e48f5b09e23d1c2a541c9817e3d6c2a581c9127a355449d41c988460bf455682eb0392277c50489eb07ce3d442488ce713fa06242528d571c1a396406b835f111a3ccc1f2c1ef04690726264821f05d61c2c3958f47069e07244f68f6719b90726211849119ce07246aa84530a5613a42d483cf07ca12d22d4c5c90b5213a428483cf1a0e096a395cd5513c11c2e7098d5513fd152e05f89f71aaa27d205fcf5b1de602fc7ad854b0a223a9c180827304ea08b611685008a973d6c05f8e2f1e56152c385872b14a222f476d8a208e5702fc2a582390a3615246a980af0e551c2e5238f250f39152e2a58f5b1de5152e05f8f2b1c5e0bac2a58511047215142528ce71ed202bc2468dd9084a22a22a5c0bf1e5638bc1758217094a08e46738f69015e3c947b2421784a6152a05fcf5b042e3d6c38580bf05d61ebc11c87931d9e1e1a3d7c2390f5d21f6141828112e1085e11b821690f30a0c1bd478585020dea385c0bf1eb608dc779821705d60bf411c870b0f1e1e8c7678784906b00fc1554823895e2086285853c9033050c64d480d8156354a05fcf5b1de602fa10bc21709e30d4417e40bf81e620341758f5b046e02bc41088230a4a0c0417e801b003200541338155017e13c41a8834f106a20640a18b4305023b5c4cd44f18a4a02bc1758217106a20640a1820109e20df210bc21705f920d66ba89c0904702bc7928d011441206640c8ecf104520865248e63106920367ad8ef31e4a0c4411b8f5b101a20841a8821788360c0410b8ec6904302bc175887d19ce12942578e63155a0bac43c830104ea3b544108ecf102d21f655682eb10fa0c0413a8f51168a129475f848c968b3b5450a8ecf145521f65178ecf143120367928311046e02bc7ad8cfd015e03cc55682eb19ce1294180801b0032005413980bf02aa388c26e834f101a050c6d28201168a0a040f181e508aa21c46c689b2901b02bc43e880c9c47375471181430e2a1fda7b6c1431ba933f66808a1a842f005410b49f993e227e44448a010a1e33f2704c2eb19ce38244f74f6b84ee0e02117ce8d045e15227b4ce090f353d966ec88ae9ab3114422582a11ab13c8671a8dd901822212405c80b101e27c40a18d8101822222405c80b1eca050c6c08f21066e103406088829ecb278c79ac40d066e3cd2405c80b1eca20227b3c9e3090625ea7b2cf211ec70cdc2064f619cb63d7e0a08c9a9ebb05042254f5b81da35127aac0af06fa0e0427882771e7208027a7c4271e77148479d4dcd8a4637327a3c2eb1e411e7611c879c8e171c2c0a18da51e420a041a782031e7b02ac320470b99ce12943858281070202ac31c470b8e2a1c2a79ac25d03a21392790c42309c613726bbc1431d6935d60608a46901b02bc38a8dd9101a1ee268fc351083521f606088798e2a1fd4406c28107011e9627f82348e2b0d3c26e470d86a21372188c23706223cac11c8f2f0e1a1c5438787211d161dda3b5c5110a891c5611b83111e5e1c347958715101e222474589f08e2b0bac38a89330fb635d449047159e560bac38a876b19ce12942a28511111a3a2c408476b9c5e0bac4f7880d13e91c56717871519ce12942a5823f1e7a096238ac9ef10fa2212386c237062208e471788790e1a1dac38a87a50f3a0a0c4e1c1431a3d1c361758f2b047238bc4e18e2f1aee3d3c7ad870c9aef1e6c40687a09387270c7a78f5d0e19270e3cd872710fb143c295487986223cac11b887d015e0bac4e088791bb21f1c02f8d7690f3376443c49c19bb222aa43ec23706223cac1758f25015e27047a78ce7094a15142888dd910f9270605789c11386017c07e43c58a220f1429849c39bb21f0a4e0cdd910e92036212877b8a221514271c4a509190c4611c831109c61e043bd8f2f0eed1dee175877b1ea21de478f8ce7094a11ac0ab81690e8e3d7c39044e39e5e08dc18884e3101e270c02f82eb13e2050c0d88f47061d138e7978311046e0bac7b08f3505d63d444068f210286339c25289c100be0c3c27181b093833c7c4e08f5513893c8678f89f513de24cc17d827304ea3c8476a8e7d1109203678f82eb101620444068ce70a26129471e84669ec3355479a44e1894a13827afc1e519853cd64e3881313ee35d602f814319ce0c3c0d884a509c513860e884e0862308e411b8f5706221dac38a8d751e5e1e726bac1430506332e6ba844286233cbc18847138a0e14aa188c23704723d5c79a87131e3e0bac66583110f461d343d08f510f360bec289827304ea3c8423387271cfb129477e4ccb9e3e0bac3b787670ee2339c7a882fb094a1da413a8ed48e270bac38687131cfa332a79ac2391e693d763b38f5b8e3e3a2e0a18d8086230a0c2d98311034e3a2a7acce5b08d605bc2704f57815e3a8a7aace3d1da93d4e28f8dcc9ea31094257848c9e9f0a0c665cce7094a332c1864f4d8a663d2e0b984de9e930d4c26e44e383a2138a7a3c1d11e5906be02f81ae9e8b))) (q (ReplayFast.packedGroup 6 0x11440a0842b03a2344c035817702de05e427a819d13f202f4046901d092230dc15e8002986f203c15e840f076127e659c8101208a30dc4fc8d551fe2410259cc10b022a2ce2689d04d13f241547678efe838b071468982392066137c03d84c6838b33048278239038a36f4689807b1fc60484071810a9fc707447fc8d551fda167c7f14c37986e3fe612e8ff89a27071411c90590282111c6c382771a5a27e461bcd55186d2ce60858b8101ae40c46aa86950e0240bc3334b0d848a19a24fccc9b167107164fc807b206e412a03dce5b084e05a482b81511a25000e6298c43183a2c345448c49181e0cb4165845900f6071400149f99982359c11c903720b205040a8844702920a9c6c381f904d627e4281905507b204641ef5055a0aa14ac77f50599cb6112c27e84f5085a34ac0b68033043a060a7f8cff104b1415e290846ca0ab14ac59c505389fa13d41085051896e067a827c03d0179413680e801ca0970d5c4075023a046259a824c11102153e162918f84a08f062c0d5504587e235125c0cb8114e5410e1b389f8a08324ec48e827d125940fe0d18258a07b0a441b5838ca05712dc24e502983463452813cb85203d2ad628f8ab49fd710a425b849d19423f5a77fcfe31fda40a48158245204d30de80b8eff06f521767f5885d186e234a81dd0031c4d3f7e0738fde9c4f0dbc71350398852396c25b8daf093940de11c9033a066350281ac03f089140ce2148d87203d40c634986ff0cca40be0c58d3a9bdb099c00e4b399bda282253dca7b167140b621484a1170b3ba417c4a7b970a034453d4ded937e276c6f68a28a04f409c1f38fed0a8213ac2858db914a1409e401881d204e2042815c5a311f109ce13982f8a053168c47a50279bda1fd2812c35100d535a62868d68a047242c12088c2a043091412d501f885204be250812f201140761bb80e705f60f7a80dc0e307b540661ab84e4a02f168c47750158a42400c2804a379fe228da5c5c8c314b6276c51482ef1715404e64e8870a023091441d500f848a40360f38db898fb31f463f8c8a950b0b1c1698a84a017148c55a5009832e1282803cecf0a55400e0f890028ad300e42b445d584421752802c3f90835400e0f9801ca00313a41bd4a3791a6092c42e49cd914e27345c542118422046c10a49cd946e27341778a1290b3216425788569fff381c7fec52306e607cc2804ffb86da007405a83888ba3047c08e85d09ff3259c4ae8cd7123d3fde12282249feb090434a4ff3918e092c4274ff1848e09144244fef819e35b27f6c8ef11ea23ac6f688e69fd725241f389509fd326f419f89d88123024404985009fcf079c0f28840986f092c61b4fe588523ab27f1c92d129224ec6f6891c9fc3141c4ae4fdf86ee0f6a7eec3f9019e0ec27edc35d06493f6669983209faf147c2344fd5890621c27e9c3ad023a0e9a7e8c5050a1223027e7c143105d294e23b8a529f9b094466d4fcb87ee38ba20ec3b908393f1e1fb8fc71a4d35ae1dc8d6a9a8f0fc46a34fc9828620da7e3c3bb022210627e2c283050225aa7e1cc9d1f8335544584fbf8576119a7dec3b51c1a35927ddc51f1f7314045abc43116ad34361498d0c9eef10cc7bb4fb7851a0e327dac3671f67050c7cc4fb187c6101a7ccc20303fa02842778f9907193ebe1da8d649bcf14246f34fad993639d421e852c9f57047c7174fa983fe3e9e0508fa5876e35927d1c515076e14c21e8c4e907a13e8615c8efa9f3f0d0c2064f9d81563a8a7cdc0ab04053e6613b84429f2f12a47cb4a4983ae367c11f8a4919913e5e211848e9f2b050c0fe4f93850239d2712c0ab028638927c8c0ab1bb13e3e1418e209b37109c6cd4f8d894a0f8c3b54f8b83ae3e0c12c84a5047e33227c4c4a51f053e1e1b88f1699bf0bac66f4f8586e214027c1c1d709ad1dee11f8ea687a70bbc64f83d309da0f8c3bd4f819c0e112229ac4a91df9145e28b83bd0a693dfe0eb84d49efb050413b84509ef7109c7ba4f798a3e38027bbc16708d93dd615c8b409ee70f8c2a44f718a4238027b7c4271c0137b61b08dec9ed3004c00d82a69ecf00cc0c04923922209f44914f65867e3d6e177830c9e8f05442284f3387fa351a790c5090a0e215a779c3611bf93b6e2848507110d3b5e286853e9dab043c6564ecf8a0a142428388b89d8f1094253848e9d33130c2334e79876e38c20fbc1f503ee0072711c23f0a91386618083229c1b02840ff4e0984ce0bea6d5c1f5085a14026bac2ef1c31341e0b8853299fb14840b4842708d131ee0508ebc968b13bc0fe4b4383ae0d1c24284d89493129426a4a45847e0962501c4270899202e0d4820285ff099c17f470b8e1611fc24289a48e17291424189b4817f02fc385880a93fb0a7422449f98a3e39e24f8c1431b552706241852c933710b4224480b8472202c180480f898e1372405c01b04e6005400c8e988f5f1484219850089e3006400a80b88403080427884428f3b10b40a4844a8f2702843c3cc7b0a551cae216814b08951c2e05f836901da0f6a2e4c51f0a0116a6281852a89e309dc050838c86233274458422d807e072601d838c817f3d6c77980bf03923d6c4f88311046e203c0a1830104e609d4278822c862302fc0e48a011aaa280c7178f2b13f108b66c08888842f091c12c41c99eb63bcc11b83110392) (q (ReplayFast.packedGroup 6 0x41f637583430d8d33ae1dc8ceaa0f719c4057863a818f021c0635079862e0d6283bc127037e057269ac97b015e1d6218dc31b1a6941d60578760a0e702fc1ec507192fa11fc4c1506f82861bd2836c0ab0efd41ae2908218a0d30ec41d583b50579419e286824b0a7d416e217849c8dcf12e481b4675885e12f424e42a185421b8c2ea86e90cea3b9c37546758baa1ba415086e30cea146482d86e7097a415408f8546a0b7175437482a10dc6146482d84a50a8e419608f8544a0b7388467384d304ee0c14175833720b5418e1208258a0c3024400e505f814233fa82dc31d0d7d37ee2528dfa9c0310bc5a0c2b9097a2d0233ac47f09021bac2aa86ae8cc312f423345c78026171a150c661084e112414e86cd1cb60504150828f04ee380437580c11b0219d2700cc9d1cea19d481d86da8cc3198482d86eb193a19d2330c4270cc214640b48e00a0b71554330c5d50dd21afc21386af06823ab4330905b090a1bac54484a51f061a7282dd05b0d7e175437486af0682136282eca0304ee0c4a82dc4270baa1ba434e81d71d5a1982544ca890ed5416614e838687530ea400e5055897a1daa829c51b080215220bfc21d02fd413628c84bd08d1020e03f8082a09707a40ff4083810629e2820c47f0f3540de3b59033823e3322818c03700d540ae6eb83b3204b00f41c35013885e40aa805c08f01260f6a804c4b717d1173e22c81cb0b9d233e4ae88cf0496215a1e8c3e707a214f2711c3c10a612e6e23f8e2095df2e6c07a8aee974703d45d14567805206a42b3806295bb005c05c48059c5e193a400c13b032d1ffe02f86648ff700443fd47fd80ae015456e47fb80320aa22d8c01b003207e413542b3805e02f2004c5b10566002400680488fb30bd41ef465b87e60f6a2afc07f0abe013a2d4c65b100616a43ec865b10061f9c242880108fa1ffc2ea8d5510091f6632d88030ff6200423c87ff057211fc3ec87fc8ff7196c40187fb0ffe141c32d852b10051fee2ea88050cb6355440147f9807e05523ecc42708da05a464e87ba8cb737d410d87bb0fb2196c70288048cb71f6432d85151c620edc3fc8dd10ff6096c1fe8e22856b0ad42254e9386a63a4a802c4311fe30aec2364e3d89f638f41ef4feb8312127a7f1c4ff09f20eaa7d5c44920120c548194f73885e11a2698c36d070d34161b983ac8ef700fc6f6435b862e0d6a2abc3fd1a61098620383e30ef6096a015c2610056155a158c0431a09098e1968263056104f60cd8197027a126a77fc2e3081e0d5a6cdc497098501a618b8069002a0be2689c4290939314625c84de989312e424e4c35847e3dca307c42f0c1d30761208b8e981f05040c04bad810609725c7c1e7044d2e2e0688a7c96c7079c2794b39852e3852551c4971ddd018e03e80629513144c6cd4a7b86a212dc17d480b901609724fcc14f1cb521760538cfe8bab3eac66d45b988921e7470345ab87f6106a2c4c3611c85161e5b18a8901a22e3a1d1c3e71999021601c803d0215000e11d8003010a0d440909004810b000c248879d010a0a740e2844909f63c4c1c640858006021470a84910f3a1124215801d057a0f1c065846e810b000c248879d051e0214213844707450e96066846e874713d427d801d078e344c10ac0cd057a0eb2042c08500061e74248828f003a0ffc7ef4191819a0852042c2390f3a06440ce885d0896000c248828f003a0f1c079808506e6147c1d180970a010e8e1b983ab023e044c01885010122400c53d821d175a30745c785d51869032610981710431021611c879d0322067442e800309220a3c00e8085078e0c0c07983730192033404b8301043a095c6248bad183a30d428085ab07460e942c48c51188616e419783cd05e1032604283a90f3a067410e8257175a30745c78c350b56161c67a80c9040e05b4607419190ba112c3ce823909123fac80f819703210ea6801900a8323000c3ce8491051e00741e3837301960ab41d683a90a46047c10e816d175a307461a8b8f0322303a42ec79d00061244147885c939b05f4551449185423d1a108c58719ea1732001c23b0005071621582910891000e3ce81c50006041c1088e150522124427290251ff60e1420a810b10bb038400e42118006137c10884490852131a108c00309be131c0e28291020e124400184e5204a08e43ce8429201208445c2449180064062083c2a31e8d000e0e280031cb605dc2488d65020e2f6a248c1c50766000c70a81c5070a396c0bb816f02f205246de82a30522109c4fc81d10472147c826846d09220e4c1cc8b3902223f8c4e68b8b1fe221724e6cd55139a404c295840d0a120cfc43f4003847227e40cd80031dfe3fe6216814902ca07c409f4eff80063fe40e282a305223c4c77f50278282168a77fceff1bae07127fcc451089205bc0bb90529fdb05cc10c4fe3841e05bc2258ecf89fa13d41094003838a3bfc001844909f60ecc1c340039d9e0714148817902ee3bfc0a8806b02de08e44fc819b1bae0e1415e8f2f00053bfe4fc904a9d9f0714228844b054610b4689c16d186f0874028818293f3071411c84290892112c14882a31b7a0524813901f04233fec6f683851fbe039c089810a838b08e481981c51c2a084426384de8423071422484f509fa11440b781770422071422482391ace40cc4cd8f471c2a) (ReplayFast.packedGroup 6 0x43c55c81111592002c566807f158a073c5698ad905b61054006c4db06b9002e10384590596173c006815e801301c40128ac100162b3422c82cb0012011e0e589cc801700945608071009e2b3c02c8ad314ce2b24023857b00160e6455c400b8396081c0ad800b0add013e4f8804e80030734000404f84da009456084b5055a32ec22980771596009c168804f0aba33bc2b18ac3024a2ab46d9836f01da057609d819e824b10bc24b846880ef0ab418a83571e3e375c217909c80e30ccc56c84b515aa0cc41978acd159e09b403882bf05a20ab4565831506ae29ec1ac407186662b6403884b515aa0cc456680770aba0cbc567826d009e2b4c00f802705b62b2c18a84b106ad01de677858300ee0094560859708a6158c0ae81611586049400589011572081c4e6ca671591240608a811d15762b541978acf04da125c0cf8301043e34722cbc5970b7f12d456a4597865e2b3c4f882ac804b2af44e6810d0226044452f8ad315762b5456481cf00aa2b64563817302e22b5c5628abf00fe0704012859715a216fc1588331065e2b34567846305b60ab22dfc2d105962b2c56684631955165e16985968b372af44e68a5e8b2f0ca415844b582262af20e7cad7039e2b040e68457096a2ae455e810d0222364456482070b2e05820e7c1cf0ae72ae425ac10f1579073e533859b039e01544808aba839f297c56481cf158e2af40b9817102262b1456b8abf15aa01fc2668025066a14ec2b982b10b7e0b2c16882d3096a2b345658ad108a632aa533c111157927362bf859b82ea2b1a2bfcac102222b2408781cb021a2ae455d82070b9a15fc6748e670b35058e095820702c615f62be85cc8697133c1a5433386660cd456689cd15a927c616d8ad2939b0e4c569459b8b362afa4d0c26b1b1d244e040804e920b11640ae4901821a2af234ec3151c11000622b80010d39166e0bd8ac6800300040038c328adb166c0ae40dd8b9a15b406e48cf927a252c2c48750919b0d9c83448a7919e241412088b890a722c44ac82411201210e421885504962332421c247048a210a422c8cf048e09144224397872e0e442804821881e3fd435347df825a061a207c40f0d011f0651b90228e2324ec057874e8e1f3b4436c465d819e18e629183aa86170c2c05380ab0e1d0c2e32e80af0c710c1e1838b6a86130c2c5b7830915a10c2e1858305159d1a760e6856a8b6b144c2a1c4b71ee511c632580ab0ef1103e586866a88173e8c15b833707c61b9c28a8531081e03042388543081624c472c88828a87102c4f644718d3a214c28a8531056e103c1c984710226208419b83e30dce150c2da469d8a2a14c415b8fa3071e35042148d2502a21e740a785011f563b341188267094116d62da869d080a02ac376469d880a28cc4d08477167516d62058a308a87214c28a8531056e103c299839308e203040898821066e0f8c2a185711dfe05f4016817b1a4a137c70b8323094a0bac08c8497021606ec453869d0b6a3bf4449469d8b6a042c34e814312251a763df8ec10e2116d61b083ce88e312dc21784708a87145429882b7081e14cc060833707c61b9c2a1817703be35042da87c108121f7c34e8e2512991f0672c84070f82228444f828113e1150e28a8531056e103c0608853066e0f8c26f8181094a05042a182391227101475c8202914f101434e874b122602a41c08277050234944a6454382820cdc45384050a8609141238840914f10142d188ca90a714542998f4b0a6212dc1c78137018205b2410c0c10a2a16847d180bb0472208401e904f0b62024421482aa9043349428a85311f4602ec11c823b056e103c1c786e710a6004c008803b03f2208428048539a4a14542988fa3017608e411d82b7081e1b9c05e801701220554410c42f066e0f8c0b6818103a216d4202882104ae2534498895310a61f7c46582810286092c6034821904228c44538e8b104d208672c859f108116d620289a1122639644324581848e40421cfc88f11e2090449e42b79b2a0adc1f186e7073e101c4d0439f89ba12dc25284071042266215bcc3d056e00ce0198050856f137427284b7073e30ec4e68c3d14ce397416582c7023e04645488a6f076e425c53f84590396081c2e6857f0b0233a42da8e4102c62a040068497056e0cb45544a679cd60e7c61d8a6905960b1c5334a699cd60e7c61d8c3f059229a2735c4e5073e0e544e64e5d873e30ec0898c3f059229f261fc11317e530f61cf8c3b187a397461f8c71058a2ac261fc2c91cd530f6272839f187605f461e8c4f058230fa61ec2c3058e30f24e6c9cd0a6d0e7e1c9839f0a6130ee61d811317e130ee272909b00a205f40198c3b059a310284dc113213629da84ecd870549426e169811317dd42660a48d40a12f05bc6a080c102da4256009801b055531de55782cb18ed374e2128dd28b930d9c2e4509389a21032848c0a70f0d3d3e15c8f4ea11f08ec0aa508d852e3a5a59fc1a7034a2cfa845c1df09bd4226693823f1b3d2d760688b5c96670edc6684af195e22cca843cf410895341e213851308da341c72d400589f20012842c24519c1198628c842f0cc1420e1a78295064a11443698ce4a103006c00c81f8a0a305a40ef8181005a06ec26f905100260142737c29d1cde358a0a5c42d0296358a83fc3fd1a1d07ae0f580a303fd)))) (q (q (ReplayFast.packedGroup 6 0x301c5c7825b11a9049611d8237022a38744fc836f065e1ebc1ec83b104da0eac304812500ca05040a69015003a107c8058e6d04ee35542218b0280cb0dbc11b81151c3a0cbc1d5860920a20f1c1b7832f022a38743d783d9076209b4075801d00ca0a7c7ed41258c1208ec11b81151c3a27e4197816906de1ebc1ec83b104da0eac78f842f024a0e5c7fe903b1fae404c0f1814d094a0f1c6aa8b0303fe08ec050838d02b606ec0e8845909aa135c240907d014e1d8222cc4590e05162e27e8fd6865f0dbc1ec823b046e04541d8826d07561824603810d01d60cbc78f858b1c3a10bc1cb81f900262be478583c68b17095c1da858a865f043411b823b180e095c1b7811507620eac304832f0272162e16e80bb043a2e04619432f846e045470e8c0706de03ac1ec83b104da035c30481a1065e162c7e188ff149e40844ab458b980e162c6aa852d0c1732747ea458b8c1621242c58b8e8c17182c67d8c1d12cd182e4858e0519610cbe6ac84270e560cba304c5150c120ff45fe8e8c8c13145411d82370aaa3e8c2988d9510a6182430581e71d7607fc0558ed1164b408431f460b99fe182c3c090210e8d182e053870f20421a62304c123017633a439b868711e2231c46c860b11da18240538ddd081a101c592825b01ee17341948349049233ca674cc391d45333e0538ea11c8533060f38de097173e743c04b8796762e2c5c34c3f85023aaa31cc36f07b2351408a8d6d04da18e46e68e5b02a6400a31cc36f07b2351408a8d6d04da18e415e82d71d6530f60138218987702bc31f4c3998721cdc055863c987302bc05386869867069c5e8419f833e06ea60dc2771d55301e1fe8e8d17ff146c5fec1170a912fa682283f1021a106a5c6c79f13e63c945254853872a04546a248439086214a5b7d04507e23c32586c4b920fd2c261228b8e96071e8437a80a719fe23fa57cc4fd055237b4098844a95b33c443cf415d89f213fc0ae432d813603c2178c32d05e111b6201846c8863147c2184ad7885e413256ac51f20092b4e17185a08ffb014c3fe4ad186ce40aa030c1bd00c12b3e2918fdc8f5f07c43d747df8fbe0612566c2d506ad2b2e01d8cce920b06fc4824ac9816e02d45ab4ac7852a0c72562c26519e12b0e29484e71c352b0612b8c38957f0a740e2844909f610b41c68d4d1e252af62898e5b02e2394a55dc53b09a5289e513838680f701ec70a4ab9853a385253fc0af01ed0ade15b880e94f7147c1d64a6987fe406a0d8c05f0361299e25e8be8812f025c0fc4a5f837608dc0cf4a53885236240014913870a244a513c4171daa1062511d08104dd04fe0ca813e943f00f41c28cc10179158e11f856294370dbc6af47d9968a1102158c2b109f61f62506c48108fe26fa4f8c4fd03e607c47c049cd814e02ac3a34913807a3c1c1554901802e006c7b48d59055511c6238881f815e029c36845cf807234622dfd0010a5516b628c8548864f0904125891e80f301e419385ac8b77062c763409381263c122dcc4491a4a10ac70c459b82462f6a2cbc4b91a5d162e51b88c282bf057c744858b090611f451f458b9d12162c52543f587ea406a2c5c43b1d12294a2c1cd41007e34922bfc4b90a8d15ce2dc879d1a96381c7a3456f896e183a2b5c29f07190e9623683a50a1222442838a0d19fa282c7d089c11311158e0c4822488db11b41d285d288db0e942828507143e142444e8fa10a0a11b450d89c1132910c62188fbe88db1414284889d0a0e33f450f43a58a0e142428285030ac6284c44e8a1f0ad612dc51183a5084e396c70a803f02d2052480283a8874b141450d85050a0e287c284889d0a0605a4802856f0906265415c83b906a63ddc2368f1d074a00722b7c5050a0e287c284889d1eda207c0ef8d0b1baa050411b90508ad714145138507143e142444e81690a5a14142838a1f0a0611fc2428a1b1ede26522b1c52d0a0e14242b78563097615aa2b7c5070a12140c23f84850ad615bc4c4889114160ae40b48e528adf140c242850907f6152412a811b10c60ae41dc83ae8ad722547238a0c8ac7371c507455d88023fba25ac0ab014e1df222fc0ab014e1dca0d2c1a516122be40d18b0288b3029c3d8440f971a2d840688a8686670d9c82c433189ea356a197c1511bda112218cc1e51e62350217fc1951c0e34920c9c19309410ac617a84a0839f02ec5c041cb86320bfa0d3c40f1042091c1258682834b069460d81a717fd06960d481a517f9058608b904882bf3a046d48e831375056e01c8dec81030c541ac40798592244a03bc429089d01c60b682050b99013e03c858b07dd011e1ed8300804f117c2328500804b08dc09a82348013151427a849a8003166c000800915a20b4c56b400180122b4400083290b7d000655e800915a2009c0008025158215fc086811114be2aec5648055039615aa013c0810b350006229804f159a000452f802705ba2b4a013c04f159a0af400a80508003114c0278acd004e000415e82ad04ca2b3c565805900e1009e0128047158100062298ad3009e2b340128ac105ae2b5c5658001004e2b64158805700b201545618acf1576125c08b9053098d01c601382b0809f15cc55e800915a20c9c0128ac10afe04340888a5f15762b2404085ba801300242cd400b840e39fa004cad7004a2b040388009157a) (q (ReplayFast.packedGroup 6 0x14b423a85d50d650a86179802b008208ec18d86db0d5e191c06c8b090dda0a8466b86e4863700ac11d82f3193a029c392875920421e6412d823f1c9a0c6c66b8790863712ec107879485e700ac11d823705e61cec053868a85e708dc11d804101420bcc6b283b506360cbc1a683590d12101c1f183e70d2a38bc66b868e86b3029c39c840707c60f9c3a18e2f19ae1cf21a6c691014e1cfa197c20f06371cd4053868485e708ec11b8c3884230f9c66941c7829e077c228872b1a8213940dcc31b14bd06d61fc865c8113022422441639da21c3c053878082a7036403240f589fa13ec06ec0cd013d031e15e846e8137036453f40899a96054c22840698aaa2442013c137004e05a40fc402b8476026c0158dd700d22b4405c808d01120fe420b408982261162034c3f9083100ae1fc802a80cb117c05786ca805708ec05d832f01ba026c02082371e1a105c20c810f022201940e38055018e2e4458980450112340c03481b503720c6c65c8c61183e302462b81290055031e11b809b065e3c3420b823b0832043c088804101ba01940e38cb31fc60ebc05d8539034e081429182191f0a058c0638c8d16f603d458d8069036a320c24d8c2309161932063c041047614ec5be8b9501ea021c0638b1d0af201a40da8585190a30941108e4a838f32cc7f183af0a722ef45d8853b034e2efc29182191f0a058e23182bd06a61312032c0bb00ca029c59640658832043c1d78111082e02ec0b180d908be2d9c122824b10a233440324163814e2d9c59481630112232406f82470421058e5bd8b290a760f345be8b71154632f455682f316aa0d3415e81c708a6118c0b18b4c865f037404d8403008208ec11b83f91e1a105c20c810f0222414c7f18cb306b2029c22c80bb119e2cb45b38b2916f60fb44788d53065d0fb612080d90b9a39a41f643598dc21a5406c8bb1104238a421c86d8865f365448540dd87f208dc11d804101360cbc1ac8f0d082e1064087811108b202ec06e90210e921d1c4e68d0081bb1ccc61c8b2916ce2cb412380dc865f150426a832f0e851506197878c89ab079c26a83f708721e047068dd689ab105c20c810f0222414c21c878108b30d9c656838688733b4468043598c7a2c94329832f8a36073e1fb819f8a9204446df409b808208ec1dd83b3033e026c6aa878b010234043bf409b833e026c1dd83b3008208ec11b81cf20420cbc6aa88ee865f029c8108d531a0223d20e7c1cf015e30e458480d90d95073e0e78cff0d0d073e6a98d010dbd067e04d83b30776010411d8237033e073c0578d53008208dc0ad8cff11e90b7638385891451073e12d823f1a4e073c4788cd513c1067e1dd823b07720ecc0208237033e1e0439b877f0eaa0fdc67f852b0c86141c2388e2f096a083e242852c833f067c3228cc10e71067e68080811aa63b4405583f70c82335c2968471090a201204dc3b30776010411d823701361d1c3a7880d0c7d026e1d9809b1e4a1a6442e88c681370ecc1dd809a80cb019404dc94912760204680406580ca026c34d869902b70d84761409b814e33fc6a988c680cb1d243a38dd10c7d010611d82370342182403281250082026c399863f03ce27340ff409b824a301c0ad8d550135056e49e8ccf0d4d01060328237024a411406b823b180e01040ad80a70e1e2c2461c415b82b630e40558b090f0101063c3804082b7194c584863c808308ec304823700ca049416e83b9208a04541f88c0702b60cbc2918e1d041e05a4020814d822e0862040c439014e41b2020c06506de08ec11b9045022a0fc41dc85231c3a1ebc6968d6d04da049405d900317d20534828907906b202040208d7902fa067a107c115022e05a4107432f84ae087451b832e88731b5c0578650865f04345e842dd96de0192092c3b316dd01960328523046e08ec3048503034214ac603812512ce242c6e188c2824b28dc12d874f1962079c0ff80a70d49019630482370476301c092806502b6301c16e8b8b0ca50b763c381cf814e1c3a032c12506de01941ed83e30c1208dc11d8c07039e0b741da832f080e4244376432f8f321d0c3b18f230ee233fc0508d6f13821e8a16ec7931af5073e1f18c0705b904961b7806507b618246aa812506de0f6c1f18609046e08ec0e782450a8213ac20387971bb61baa092c3e3080e254204dc1251961019604d8d55013608ec03283e3180e101c37690910f31026e03283e30c12301c04d82dd880e28f204dc237047601941f180d70c12073c0f3809a839f101c47c41258e2233fa032c23b046e045406b8609180e0dbc1d58065076a04940ad809b03ce33a4477415b8f6a242c77b8a08824b0dbc11d811507620f64136832f0756019416b82b905ba0ed405d812301ae301c6aa8125039e400c81d84391ebe11440ad4439822e3fb20adc3d90476060409b84390932056c0dd41cf81ae08ec6038639029a01040adc05b01f21eac70987a2824b02ec0e7870f165d026e04d874f16121d0204dc1ff014e1a94584869280cb08dc08a8e1d065e18246038125013628f448589bf0b4610340a08347067e414403289d88137049411d8237022a3874197816906de1ebc1ec83b104da0eac3048c0708b208fc61e84fd0136400c7eb814d078e41446cd878701420e340ad81bb03a209743a890910d4d1166092823701ae) (ReplayFast.packedGroup 6 0x1d840ff80a11ade3c8c3b7407d8f52383421083671f5e0e343b082771bf101a607d823b01ea0de404080f5047603ec020823719fe1d02020c02b01ea010407d823700d223e403e80a70dd501f666a8a1080d303d402080fb00fa08dc47a81e71d7601a203ec0fb01ea08dc03e80d902b501f653f806981ea010407d823700d2277c477843901ea03ec36b406980d203d402080fb037601f404e843904b6090444d409d813a036436f409d983a19fa03ec1bb06ce01a401580f50476010407d8227046e148c0918201013a217436f86fb0bae1ae406c8cd50142028c1c68d6504b6408411f82430e0e15246548395173a2dfc15780f904ba01f467642018376079c7de41bb808208dc07d80f511ea056e03486931bb60794424852304b608fc2038d7d07c6152448540fb80d200ac11d82371f4606ec07d81230176056c0538b2f04363e7421c8dd91079056e100815b018219c2100c15b05ba1a1a07dc1bb01f608ec11b8fa30a2a01a42aa82010636190c32083611cea1e1413b8eb30c910c6e6e88dc30e6d08061008dd1018218ea100c32f098906ee0348041005608ec11b8fa308b21ce43b9812301761914055825b165e090410d872281f70104015823b046e3e8c07d878313ba15544c48c3f0376282a07dcfa301f61cec47680af024602ec597821b1fce07fa07dc0fb0eea3ae468040fb813633fc05386cc80d303d4015823b046e01a4465874b12a23e8c77b893080d3010411d80f501f625243a48fa3125e08044a08c3f00d1080607d8041047603d44a48fa3125e1d240ddcc1b1d6503ee07a84d50a82258c07d81b983be053c6a081b881f7135407a895709aa03d42a08963063624ec1b3823b086e068465880d901f624741da8e9703be3a9426f82d5094a06ec1e889668377146c20083a681f7089c07a84d512b615044b1823b063610dc0d08cb101b224ec23b822701ea256c2108367034232c40f38d3b0402062421f814104ee0e340ef80a10376016c07d454181ea0c6c26a893b044e256c2a0895708e6384413b8e971d5224722a0c23b01ea089c18d84370342135465880d91276256c846891d08f60d1c69d84d3031212942538d1312c1135611b823b01ea0c6c21b8fa3118e1a6421cc0a719a910de21b874e863708ec6e88c3b1a010b7606c8c1c837308ec0a78eb309ca1cac0dc422781ea13540d082dd196210e4020894901b200ac4a8822712ce06846588d3b03120f446ab84a50916416c4b0422781ea13540d082dd196210e4020894901b2079c113823f20a50b7607a84d5046e0c6c2a082dd1bb2212216ec2dd06ce1ebc21c831b040607fc0a081e30b9210bc07e825d00b6074452f4541863633fa16ec31b005603d402084d5087208dc28f8cff11f223d4477832f1afa0b7218dc439014e010407a84d50dbe08dc34980d9063513562a0843909aa158c66a80a1015e029c7d286988ac7150467f84390056028405780a71f4a1b340508fa50872029c05785410aaa158c75486aa8ac702847d286d52042175436c45418872135411b8541014202bc0538fa50d0d15067d18d011bb2030441e44d588721166020823b046e03047d1806519fe376441f443981ea010411d823708721ce43c587490182370c391443981ea00ac11d8459087203043cb4439846e08ec07a84390aaa1d040f381ff01423ebc0404439847603d421c84d50ec23aa43d844d58182116221cc23b01ea3cd421c44c58e6e40843c04459846e08ec07a843908b21d046e1872e88b3155411b823b01ea10e47d184c508b2374439b44c593f208ec32086491f26190a22ccdd11b861c8221cc74f0c7e374421bcfa30e8d018e03185650a9d03d607a8786865b160447440f18222414a04ec0f1013a0064291832d022a04647f78117187a0af21a6d003003a10dc71442f389062b0a0a9cba315e903d664e80a10476054c1a682f306ce0e34846903d054603d438d80a70cd503d61b390031c5237346a580f502320af47f742f38476054c4e68699008208ec0a980af0e920d841a682f30282391422842f38b460bca1a6c15304763b240a9823b069a10e434f80a70e9910e611d815301423ebc4e083598e8a029c34b434d8476054c150c9cd0d31054e17980a1008208ec1508faf069a054c18d434d86b2146c015823b01420a847d7834d0eea0cbe197825a869b02ac11d845908720d3222cc0410476191221cc0ab047627e47d6864886b300ac11d83591aaa1e621acc23b00820bcc21c82a1193a0d64398852b0a0e1eac22c87a31dce1ecc25dcf631d4911663958e15084e3ffa21cd0210f190fb625e8e4d0ac6416a1acc3e71b890cbe61a8406863709742d18d3b03a205040c48f1903750a86179823b06360a8412d9021047e14b42958507065e120c788876319b61d72197c75b0f461e6c2428cdb15b10a8619780ab05420c6c389823b01420d646b789f90eba3c8c3b44359847627e43bc432f84760c6c64e80a10c761904197864906b2335c4fc847086b30d9c1c6903d0546400c6e6834d8e26192a197c23b1382190218dc2a105e6327405080af014e0c6c197834d19ae408437b86ef0baa3aa4379434d8142327417982a1015e029c18d832f19ae27e4050881f1ade3c8c361432f8d621aac336903d06ce0e3415190031b9a1c4c359431ba0423b9c4e086b70d76))) (q (ReplayFast.packedGroup 6 0x9dc01587e90316326466f85b283db07b44be4221992a11040c4841f093907b64c2847f1b4221840f38e1307da25fa06dc0db05ba262a06dc1ed01b60d941108563044a3eb44dd837f0fea075c0a1904686ff0d842d1843d07a60dfa110c0db06ca14b44db82211ba90f4e11d86e0879f00ac3fa436593520d7e40686b0860b14b44d441ed831a237a06dc0db03da0b764c88ee7132507b606d818d03da057c3308ad7085e299c25e8d9302d206241128c9704e721b423f886e844b246c23f891c83db0d8406d818d03da1474112852d136210bc53384bd093a0bac0c483cf07c63b142a642259b16384c110cd0102861b8411d87f483db0d840f68221044a368448e4225992e06246d08675136108864348a67097a0bac1e783e31c5907b61b08421044207b42d342219c5621ba0c6c8e51dce239a06dc98b01b6268c53382eb06c20d7c1e740db9352369c7154041831a036c020896b12d20d8437389710182235c42f82210baa25ba110c1ed1bf904f609e8273100101060c680db008225e43738981044a236448782ef1d2a096c11083d28083063406d804105ba1d1c06082fd9222218c120825b12210b763a388da8083262c1b080411c5e1c941f18ca3134901064c5836113461b9c4d2842505ba01043b542dd85de138a143cd230d2a31220c6c0db031a25a44b5836112da235c1438cdb047e1c944b8842316c613ac6dc802b0fcd0a1e4ba896d1c2625ba0c6c18d131625e44c98fc50b7d063606d818d0e8e261470982258baa25fa111c3370619002625c80090936047c27a857e831b063406d897d135224541b08225134a0bbc64f8ca307c638bc4d18507084a088c74a427583be3142112c4b918a20744112906310cd089628e90651c99063646f88db0e8e236206dc0db12d625a41b08dcf0d51036e11280db12f23f141c080ab0d59036e112827505ba0bf418287471306243c3a386210c460bbc67385b3094a12ac0c683d30ed6036c1f183cf06ca174c4bd85cb06960a1c0ed855302b50c161128275130221f473a422584ea0bf44be89a513160bbc1b089a7193e328c06c83e31c161d6c11289a285fb238c46f88d911b6239417782830e723e3a16ec2dd12ea25cc773896c85bb09d416e8979130225f41778ce7094a260c4be898508fe25e44c082ef0ba60bf41aa897b0686320216ec27505ba1c6c39b873304ea0b7438d873705060c144c98b9b131d0c1613a82dd0e361cdc14183050ac60bbc39cc73919cd0c161418e21060a26da39cc4cb06191cde4d2898b06c2327c65180d907c61d6c112c225031608ec3f7471b91c6237c47288e708fe3e3a16ec71b05061cdc4da89bb05ba26ba39bc2831dba26b45cd89b08e37262c4d289a713460bbc70544a387c63a9c11f8b8e86bf0f8c32743059bca139c294427584ea09cc533827504e613ec182896b11ae24344b6897312de11cc24d84a1094a06247bf87e704763c243a943058e3609d41af84a312f2260c4be897f00561fa448784731dba3e2c182873c894713cc25184f30e671d1c4c844a385061d1c251471b84ea1c6c1398a668e4b198465e8a668e37057c39d815f0e3609d41af88790e6d13ce39f898a89473b744c6427589460bac399851105f209d428081e30e721c944b5897312d225b44b7836108e613cc3f3890d0e7b3dfc7c683ce89e725b44b7842112d625a41b0823b0ea613cc0578e1e8e73415425e90328e4b0be413a87390e4a260c4be897f08e600ac3f4849d094a3dfc48747258e7a1c944c5473d8e8e1cfa39cc2f900361cf2399c4a3197a1ccc4ba897312da11fc29485070a1225bc42f842f097a05a477a4733894632f4330873302be1c6c3a3873689471ce4251802b0e8625cc3f3896f121a1d2c4b64743894600ac39987430e8e260c3f4890f094625fc3a5c4731b823dfa3a3c2831ce91d0e4be873f86c2373c35844a3885e12f425147398e72144409d873d8056065a39cca6702be1ce439dc9751c5625ba39cc02b14ce057c39b871b05061ce470889ae8e733b7422281430fe11cde0af89a91c56268a399c98b12f21c964c8898d1f8a3b7238dc9851c5625fa387cc7318da0f345da470b854638fc1c646e580de380c01b8076833f0fcc0cf46e1a0ea2612365c4bd0c1d1b0e141890e8d2b10d417c46898a361a1e6a281151c39193e25e8e2c844b14642d68545047e129411284ef091d15461a285508c9b388c1e084f70711192e1c2904e87930f2417c4647848240fc64b463d9b6a042a269c4a709a518e623c85268c13267c2408a388baf26946dc87ee8b9b200425045af9b563b3212ac25520a516361298d2e8af3107c22544d18996134461745659212120447345638e16291c7878a588a83396c155446f80a6016457143ad8a460eb423784ff08b113561b6838c898b092c46844599f0a0ea221bc50106ee0dd400e43d197ee2fc422d8bca86970d0c26b84a50ed60f8c6f7432b8226105a18dcb5d15050bc6182848c85bb11d4710402f805e4182157c1430b45098e1b783aa844f12d4057864e84030cac1a541bd967e00020ddcc89099a30aa0adc057037a33e207dc2f10b5e098a044c35100d101f6044872b1c0d01a6190858d063901061f18ca2805708ec11b802b01ea089c07d80410e82079c034807d0efd027625c854480fb1e5c03e87a1211a) (q (ReplayFast.packedGroup 6 0x1bbc67f80a101563ebc4f740d9890a036c06c862b057213ec2ae40db84e6121406d8d550dee3e747cf89f70272274206dc52501b507ee0fd862a84e708e40ed41fb95923eba0edc1db0f1e424437141db83b61e7c84886f283b709cc242875b19361e1c0fd81da8e3735543d1427384e6424434f41db83fe38dc09c8f9f0ecd036e06d81db20422452370cd5503b51ab64cb848514591a566aa8a428ceb3554526459f83ae167a315c1691ee1189e0b4842f1ee1188e0508fae8c131c4c51f45d795ae328433a45cb86e23eea2e0c42f0b910fbe13b8e5e8747092c1d143ed867a01044df891d1c0a21ba1e0c3b31a510dfe1b383b3144d0d6674587f6867b32740208d5510e10cb60c58f96864f337447441db808226ac50689bc833b0674426819d064e23120cec32d04821604438413b82760672012c1ef023a04640128218827b12e409e404180823e8c0ed42dd86d23eca143c5a311cd076e0ed86b901b2076c34b86b104b6384c11f8cdb0d65076e0ed82dd050e247405382370fea0c1640580fc85bb076c143885d11cd0a1e84881db85ba076c3a28759044b146c19741db83b608ec1128c9d04873a2c3fa4225993a26a20edc04103b608ec28d836704863ecc11242439f661f5a112c32f0fd9076e48a8867132e1474197413d827a0a1a0c6c4c10a8d03660c6822501b2076c657874504361a5c6ee884c83b7182406cc18d1c62063411282dd0486170406c82dd06fe076a121c1db02463ac45fa40d981b22314112835919fd03660c68e3101b107b61b6838881b3089406c89a713761d7c121852c81b30b7418281ed01b10c161828273132d07b6773833d11cd0636020818d122a0edc1f6418d808206341f783c103da098473982370fd90fbe06c83ef031a0dfc2e0c6b7212226ea1bfcee706fd10e628c8fb887df172c16e81db932e269c1398304831b01041db860905ba03640c685d703b62f7412189bb133e09ce849825c83b708940ed40d9844a03643ad418d84e6086c16e8225031a036c0ed8eb104860cf642e86b8848711fc84886b683b726a43ad90910d610636182818d07da0894182853901b214b4315862913761ae44cf825b080e0974206824303b60cf42ba85c108720fba304c3ed122909ce02083b70c4609cc4d48c9d10cd09ce1398c9d0c11189604f856b0039188e2968609923a096c473891d048221ba2ebc22505ba048a2a6c519097a15322e5c3b7008103ee1e680fa8ac7004c0cb426f822e414a112c239044a39e4020422585ba0894137856307c6172c20386088b9711fc7d8899c8ac73ec44cb426f844a0b741f1852d080e267a112c26f0a3a0b74020856302be036c0b483670bae172c1124621959240522e5c7af0b96188423f825d0c4e18944ce881904b61034203824306523a72310c9bb0c123e7c4ba45d7934e24544cb80410f5e14747cf896d0b9735342e580b515923fc400e45cb871216ce7368ad5053e400c82180cd0b4f38e410c456380820d9c182823b0a5a3ecc3fa44f382c21522137c0410a360d9c02084f3016a02dc137801d026e2b2c61b443582360ec2137c0b7016a420413783b11f7610d408d84c10a9913ce020838d0a3616c4279802b0a8a152408d816103c20ec4834802d08c606020c1c033030513ce65b803f211d036e06d88e685bb37a40204221815e3cf206cc7611dce1d7a020c221121e03644bd8261008103667e3804180820364110897d130a327470988611f9a25fa110c22105ba0304255c84d1f221a5a16ec22105ba036402084ab07fa2c341b790728957010411c8261131234d468044a384721d6a16ecfc70443088416e86b91e4a190216ec221101a333c3b040d981b2243c02089831ce608dc3f440d984420b74288804109463e740578dd90cda07bc1288f2b19a2086c06c44a39f3a190221ac4351f0d0d9614186a885bb0d9416e83ed92363b9c48e42dd80820b744dd837f9ce60bf611b87f485bb088416e8f250ebd0b767738364844308e402042139b3e1fd204dc09b205d0106603804083db09844ce409b81ae3a32020c213008225f416e87550442376405386aa8083084c0608041042607b41bf85d505fa0d841f6809b0eba12ac38e43ed9cc23764433437f8e6a02bc6ec837e83db084c020823b07da128c0f682af06c217543f884ab09c703043dc44ab83ce37ca251c9150946030443344a383ce090437385d687db237c46d85d506c223842108ed906ff030441d4213842623644be802b055e1fa2109c02b0426262c4c988190fd5084e020821300560dfc7d682af0fe90dfe4d487130baa268a1bec46d0a55084e47388df042620643e7421384763c9439a41ed855e1faa06cc3950425010602081ed12f223644be890f01b21d5416ec23b0fd2050c6c0822081b3036460e8221818221820f6c041044207b472a84f305ba086c4318f910d590b7673a843d0b45088602081ed05ba0df44c5899112221fac0a18f7f1eda1294110898e86fb0df44d383d30fe50df61b0837d06fe1f5c1e9c1430fb10dfe52483611b9e19621bec9150fde1cf47bf81e705d61294664823f0bae3fac68a42dd84760b7477b875685bb0d8416e80d906c2128c71942dd8476373c32041ed91b60d841be80ab0d09036e46f847f11c9010602080db1306243c46c897d130a11fc0f689811c42) (ReplayFast.packedGroup 6 0x21fc43c888e81bf17541888eeb01be08e40028c9d1aaa212c37185a281f3147c15c8da281bf0c4406f85731cb6050470a828b0536001407c8d81084e168c38c851f06e616ba07cc311057e114c26480df0876121c2de8e5b1c2a09dc7758b39193a0504188800501f2342c0e88eb50f7a06c443940f9800a3ad43de88730bfa220c07c81b1035e0ce41a28db681f31ef4707887281bf327406f80050e4e206438440df993a1754370845309920c4415f80050e6a121c45888750f8622ac30085ff10aa170c2e2850503d6017c2c2825d204203e40e981d501be0fac2ba4735800a20646aa87cc8dc71f340a188b08dc30c4409c85d50dc232740028d55111d1b8664e8c9b000a1b843e18709087a3aaa370c0050dc2050c39346e18baa0014755843d1f811ab6406863a86231b8c23e8485062200143568c9d11691ab637087350a4a1cdc3568de900051cde370873506221ab455f8107038a11f4002879d003a02d480e84d504ee327445088b310ee3d9444a47358622327423e80050e52424433c46ad86221ab2399c00510d211e443646e18dc21b8e64e8311000a1c4c43446e186221ab423e8311000a32744438c9b1efa16fa356c47d09061a560028c9d115119d633e90910e5919767e8852a8c6b0fe41bf4621950a2a1c1658c408c17327444546099fbe071a2e6c0bb000116ce64e888e86233d8418845a79c2a09dc2df4311862201042428483000a169c64e88ac8b4f1754188c0051aaa0c44002860a8abb2d5c2344273888e157210ac2f919ed07c62238ffc80f70dcc10a400584aa01ec24284790b4e00140f8908d04e5057e63d845080f7001403d81f10e26057a2d3cf5f000a07c4304435f8a4610a46a08d250ba23ab43ce81c70ef6268413481ef0b9907c6213816915aa3ff472d81c78f3a054400e40cf8472066a03dc005019e01ec685857313e2071c1a985d1101d071e2b985211cb605a40bb819082d7071c1af407b800a01ec0e280cf0a4a000c3ce810706da05ac2139014838f071422484fb09ea07c20b5c1c506ce0ecc6eb8ad10113085405c407b8a4a001400181c7019e0014292800300f635542d9407b9c2a01ec1478e5b0c421394369816b1c2a00fc21385a7207634cc0444621884e0d446b385a705762b3a2e7c0b50719033e0678005211a173a2e8c4291ff9173e06780050ae603342e889f10a46173c304c45104ee355429584e90a0e0dec4ff45cf8192355411f85ce8ba3033c7a780048b9f14ac12d8fe0854f2ab41c98fde819f033c1538d550b9e1c4c4d942158a4608522e7c47d14663c8c4e945b38b6611f44c38f250ec516ce4ff8f250f55169e2248d1b089515761c1850086bf114422582a31a950a9e15380cf000a1e74248835f019a0f1e00e8d4b075b0a3c224435f89221e7406383ad19521122195c451051e3562153c0cf0a4a001400183c7038a0a746b7852308a2112415e803b197e352c0668ecb07c6032411f8cd304b60a9a063c42b018d0a9e4ae847d123d033e29280051c2a396c01f8427019e385472d803f051e400c01f842702921162067c0cf038a03661b39014819f0a9c6b383c715aa033c21840a9998e0242002c255000a03641d983670369001605480d9000a0c761a983b9065635aa002c31d000a11f44be847d06bd0016002831d13de203437744619aa221e21d0c4a51c99036612a871301b2001434a432985123fea06cc475000a03646aa8a3281b3355423a800512ba18d42f080a90992036218ec00508ea120c139cd55136509361b78a68841b0e2416f838c82d712dc26e415d863a173c19040cf88c6033a017d0250711001605485d5000a0ca46aa816a800b05a4002846b0b161484017815d0742169a0aec1691fae13ec32e402f82d20014235858b0a420e642d340059aaa02a40b4802f0ba205a42908543040a07bc002815d0726047c089811917422f245f1824d179900be194820d101a09cc017836708c23fba0f8cacb071900be194820d101a09cc1b3816915aa148427e81f303e2400c78183f7071a2b2c017818087ef00fc7b3432982d20ae400285d10c5613ec15c8fee84e7261c24189f6841b1bdc24186ba83b70bac6a4416b923e120c4ac415f9aaa2952054c52502d6057c054847508fe076c13989fa83b711fc23a880d0df105ae29280a909061b8431584fb057215740b540d99032101c206825d04b60ca474f40a981520364304419f85de3d4206cc0a901b2067c0ed867483f7033460b41db8a4a37a45c6419f82d202a406c81fb13e61bcc0558d011982285c6a388fc815311e40ed86ef01b214940af83b9041a1a5423c85231bd2349c0cf89ef04a228540548cd511f5076e0ed84850a4a1b82106c20d08f20364292815f0f361bbc1fb8a151ba227bc7d780a103fe079c11c88fa87ef0ee423c8523033e1a52106c0d9090a076c3ad86b102d207ec8388dd11982262c6a388de83f72b541b38dd715a218820edc0d902d60ae41dc8d2707ee3bb41d7820d20ad05ae3158fa1085e130a06cc1db01b228b43568479145607ec4f1880d0dc5036e0b59056819f033c53d40d981b2036c379852502be20344f982738f263eba06dc1690a4203640ed852512aa1bcc56a880d13e60d9c3d781fb134e036c6a690151ff62b242d940db9e46273a06cc27308f2149406c815f11f6))))) (q (q (q (ReplayFast.packedGroup 6 0x16343cf8671090a10bc25e8f750eb51b0e38d8d550fb1163625c858d0e8519be3b480090e9a1a7c053876900123b940028dd910a909d6015823c844701044bb417f885e4052004c753001205fc111847f193a21ea111c17f1b421c7c77280a70cdd05fe004817f193a088c23f876909060cf418885ff0e5a3c942d988190f9208dc42381e704b607fc12280a1076a23046bd8724844711fc64e885a82ff36843b486c304fe0cf466e83111dca1cc4709817f014e380433c417f9c021ca2004c009062214b423a848302fe13a44e9874512ed05fe24184750a4a088c13a81e51d1616a40ef817f02ae330a13ac48308ea0c4449487451219088e18888770e8a217a004c52d090611d418887690fda355419e82750906355419e847506223a2c6c0843d00121d143f040098972002426e82eb04451f86292883104b608dc15c42759d161d144ae82750fc11fb63b4852d090611d4188833d1aaa1d1418888b910ae3c0c62847318e62029c34047e788421102300c47f0c011f6645881e51bb61bda220c1430881139e36086cf04fa1ac21b2c4e706c91f3e0028cdc80f7006403d433186623362312c36b0c49019607980648f9b0fc420d47b385f2064a3d8c3531d21052e03b84290546052a3d7c4291c9e1282063c0c708951eae151829107390226184801d09fe0aec1d8402f86ce359401784f10111052e148814a8f4f12e468947a38a3e3b322b3c1270acd1e4e6a080de8f23271402f88108f1f12dc7a446df8dbe0bbc363454d822e153225ac18b036f36e46fd848e806f00dc0db4067896a019a3c6c05f13911e1e69280de87870f0c668478586de3c5a3b2c34706821d923bccaef16611dce4198e2110591afe088854887571a4c120867e81270074049808d07551aa635f86a88ee300d470c47699a820c423afc1bd1679150e29081690a851d761a98cea8ea7001429647438a362c3409e4689862213a625c84e88a0714ac28185070a1222a425e87428ba712e42e941cf839e1a223a8cf3f0a7d1d1625b87448e970e1c0178ce28e8f26dc4ba82ef13251d162178f748e8710bc24e8ca108d1169e2d38743151a0b2c62a474385a20b0c54743658d560d94358437581d20dd417b83de8e7f319462f82cb15291cf622b845518211cee63b82d318fe2a9239cca9318c60b2462e439f873e1cde7f98245048e20f2362cc930d89197623f865c8573210c15c87c0863711cc417407986362e22010c02100f11c261e68aaa8dd332445f945cb885e0c2655a85cb00390c1e184830716d11b164dd89750686267a354c6b70d520d0c35746bf8d8a1ba41a086be89ab1c2426a46c5867e0d1c36241b3836634e238cc02300420002384ce870e11122e5598aa909162a02310c6210e311cd614e8354837706ec6478c2d099e321a38cca8b189e0b2462247099da626f2371c33f13ad13b61bd84ed087d135674289b8873b352c0a5d0031c51019e737829d207a386401b84d50296019a172c3871d260e7417246e19b1a2d5c80a46c39a9e14a22a8c0df19b909ee13d85508d7b03a471e469584fe1b0a25ac29d1ae50a8676482a0816f39bc6b180b7016a352a113c227096a1b5233dc7db127224d42dd88c68bfb394411a41838282060a127c29d08a1073e28d81ce818f109c0634025849e00922e2c04113550eb621583ac88df0154237436b86d63eda100c1c3040101e616480788b7f004c48045a798ba2a4c1628c5889cf0a0413f86bc89a30dc41d8431181be14b20ddc4d10375037e06f8479193a00142fe85c50b7e1a540028c9d0bfa0c4477585a7049a139c44b867b1ba222222d3c873101a19ba273c3110d2a3dec25285fd193a16fc12680050a56139c24682ef0b4e22022fec5fd0d2b001418880df08fe327423c88a90cee20340ea88848c17079477940df81be0c4430586e10d2a182c18886ad8d5a3eba370c5fd0c151ab60508dd88ceb0fcc71d460b81be0014305880d0ce906de0db806a839f0ee40e7469583aa17fa33ac0df000a327433e46718d2a11e48204601993a17fa2dfc5bf0cea11e418880050ce2180414b86ad0b9e1ca2356d091193a19e2300c6710c0219d2338c31103aa16fe33a8479000a16fc64e85c5910e203433c45bf993a00142df86ad0e4116fe2df8277000a424475586708b7f17142df4675993a037c00286748d2b1e9c23a879e8c0311fc23c86948b8b3d7c50145bf8b8a16fa2ffc005115a11d445a45fda11a0c422e7c1e51e7207f22dfc00501be32742df888a8b8b11fc00285c3993a221479287268b7f3c9439645bd89ee3ddc1b645b3800a222c23f88848b0b0ed41c54575852e114215cc475057115ce08e811b0a9113a62008d0e890f142428388a881eb03b41ef40df81ea037a15cc845114d037e18882b901be0d9c1da90530a36046c20083aa81bf121c188857305720dcc28d80df20a61004065823f07560ec416d84e503a2161216bc3ab05ae0ec2243c0df090e037c15c8311000a33940e89053047e15d2243c0050a5613a428485071db6121c43b4585800a15d612c8f210a55094e1299052890f21e445443eb9ab60a5c08384fb0b9e352a1a2c005114211d444f42b9800a401c06fc31101be075628f82b9076a074e1b38fd281bf175400280df1c2a09dc6aa85bf0b65037e06f80051aaa14ac64e84e91162) (q (ReplayFast.packedGroup 6 0x16747808d95004208e411b8d39021a043c11a84ff197e0c441c48587007e1732092c41706a63654010821d1e521e740dc8003033208f408683e481db10ac227406980d2396c20a84130896114427d84f519560e9a034c4dd1cb601a41fd81111b0501a6263802180420d4427281df01da008421483510892124426e8121051e01a411e8111021a0492076c429004236241a88d1f01da077c224849109ba0a3c69e840b023e294c08c8069047a049624b809681db3424010403f8d8e1ffc32840218852049411c823303a203b48048d610326136c3728d41089205040bc803f1ce218d41fc841701760ee42588ca904be1884110800114c22d840108b5e81db04945c280ed208908ce6f182331b2a10a427284490ae21f7a119c125085207bc7c28e270f661c32092c429089210a422583af0466174c21483dd07e204941b7875a87bb10a43d78ead1b590ebe2148d411a1611243d88daf0f5d0ac61d78d12846740e46f140f58faa20e412287e4817f08cc05f80ed056102fe11980bf07ba03b43d280f487bb047c07683dc8b2b050c457423384660bd405fc3ff017d08ce11985948eb70f642248d87062a357c40745cd810217322d0c02d0b42042a39cc7390eb6316c1658a908fdf2eb420647e183ee1e123bac7870a511d463a982108e5b13ec223838c8e531cb42568728842f085c0158808842f085c49846cd884a12bc6e442178ea21f8444186cd11da090412c86cd11da07440eb89e909be129410b86e70baa279c6e589e48ea31f844f5831111063a2c18c89e2842f27b43f08883048e14343a882168d9b1f8444182390d9a37743ba47e181821d4c4f546e982321ba400e47a9892e066a325c08d0c951dee2878247095a14fa3aac14f0ed11bee7758002845f09d41fe822e8443088435580a70ea90e861d086fa8e3f3cdc38f8eb48df7256c417877b0f520c143bd86fb0f5106ae21481aa8fb3294c81643a187421f823bdc3a10472240a1d0c77b04760e845208fcf0b450e86417895b0b46050432388b70fb2295c6a0844b074229423f6c44b0743107c1d047e1846e240a3ecd02112b51e7e05380fc8ef7079c3d481ff0df7029c37d448f9d7e123a3afc78f20251ba627d84fd013d0e0e1c182aa837b06f43af46b780262b721bbc3770d6e0b2c1638a788d6f2fbc1698a768c131e3c22545479ac232f463a44938a8e124c4dd8005193a21b22a3c4930a5a26ea27bc123165d124e6fa821b0d6e21b47c88dd91f4e260a21bc3931579099e128854681d7149c66e80ea81df26fc48e824511cd03ae28389b2812b3ba417c809509ca099c07581191dd218240ef823d04ce03ac08c8ee901de071a1bbc6e914f9099e04a844b09261372131c4f509fa3fb476740eb8f3e112c77483ff07b60ddc0e3409783ee08d204acf2f085234946a087d91c9e099c04a8353213a39ec07581c6812b3cbc6928d41007e099c727842920763cbc6928e4f04ce02541318d251a8200fc214843703ee025a21bc149086d025e098809684c70d5c7978d2505be02543ec82631c9d0ebe6d784de812b0d5c7978d251a821f640a482d509ee0b7c727877b07b602541d747df843a1f7a3eccd2507fe393a3d3c4490f3f10ac21482fa8f2b0e5408d8ea68f1f08e46d647658eca0b0c1688a768b5f0d9c14882a30b5d06ae7ae81aa8f1b19940c586928ecf04440898ea68ecb2f9c1658a748eb70b4c1638a8e8eb3392417d474d966e29e40688b828e8741bc332473b8eb21d943ca41918a46064206ec1f301b91cc61d983328e4b1e3440e471f84ee050403b471b895e14f21d0c1e7031636e4247823f07411c566928d410ba20a2c0e3470d8f3a10a40e4870c878f1e7424883c68e1b1e746a085d1203e1dec692457f8a3a15fc3d38251032d1bce39d8c7c839307bc224844b007e11620aac1550ff20722371c7ad015e2802362c811015e1c5a361c1431f3506f600081bd03522d42360c717014e199218dc31b106d06460f981908cdf13c41b5465d82861fda300c6c514721b8c4dd40dd86e60372194c3291a610d6621d852d09060cf429683110876180424183590e8a401a300c311087614b4300842f09060cf45a0865c8bff08ec10845b395fa116c58b42e598ba116c6094211993a14b4172847f04221cb42d982370f9116ce23f843b0bfe050c2d942e58a5a120c188866f08760b941acc3bf00810b9610883110cde401c25b856f20261c340c4874505c90d160a181aa85cb0c44337842f0b6e14b424182e5068a38141ac43458cde0c0c3dc887110c617e443285fb028606ac28283e70a7a080420442e5909a0ae674587d6842314b464e848308760cf423f866f062208441df86c08423120c21d833d08ea11fc3618211108e217433e42118cde11fc23a848308760cf436183110e2a0bd417287450a4a0ae445c889504220d12172c78f05ca1bca38ac4750622402468686f39e4a221a361c3110e5a1d1439446c19c0217fa1dfc4b90e290b9614983bf05c919be7af80088b67037c75a81fd1b02078c2e085b2801319bc3b480090d8600143b38ee5014e1b02361c769001219bc64e88748ce30bac0c484a08cdf0c443a9802b0cde00243b486c30ce21bcc3e18da10b1a20ac2428479067a380441446f380be03f4053858d1ce61bca338c0090ed21c9c6d087690012) (ReplayFast.packedGroup 6 0x1a3c0c687450d2107ee3498769028203bc0fe866909d6001429341f5894a419a033c0bf0cde019c14e8770831b063435a821307e610a40fd84931a823ab40a481f50cda15fc07542138d2e099c12782130d71099e21d80410d76050c134424f849e10ec13342698cb208dc8108684849f149421d800507d907ee0fd86b9049e0fcc23f82678082337435d424f83f61ae412781410a5a00146c0866c849f07ec35c879303f614b435c41fb83f607d60fa83f31d1600ac32c41f5831a0c6435a418d83ea099c34b82690d760634249802104c21aba0c6c2690d76099c0fa818d094a129c54486b2831b07d4060866d1e8207d413380c1031a093c32c89f90e5605b2127c24f04cd0636133818d0cb2093e2bc82671b921a1413c823908a2093c32082771d561aaa13cc1f50d2e365426486a91f05063613c8697099207d413486bb0a22099c24489f9148a063213cc2670d2e12240e881d703021964016872b14bd09a634b8267087614e407582690a6a124a134c26904ce10ec29c80eb0d2e3bf425284af09be1acc0bb8e5a84d3099c21d853901d607d429984f5210d099e02086bb03ea1a5c13384930a6a07ea133c0410d761a5c13381f50182422c73e866c84cf0fcc0fa86590286084e6c081fb818219b20fac48906221ae20f5c7650601076e25b83f0836706cc17d41d984d20e0a06dc43301b5072628e826683230ce413d40898a3e0222013c465004d05be0d480fc81ef029c07b41519a26062464a40ef8a1236040a081d881d704841f980ef0182076c075816f04ee054414e8191000a33747728763015e261a0c8c7611d5626120b7c23901dd054611c827702a21da40a48769088e07220a8c23703de26fc3fa876112ea26dc7a282eb0e8e3aac4c28d4906d20f8c6e68823074103ae1f981210892030421680eb000611440a0820301421cb411040eb88a2109c0ed84bf09aa10ac27a80c101de07bc0a7815101d607ac613816f032200720f5c17702e230c4002801d137e0e8428581fb0a7d03ae24981eb000a03aa0f5c91d03ae1fd20edc0ef0ba210a40f78f85038e112a077c0c101dd056e8138d4081df03bc0ed89bf02b6239a0edc0ef03b6124c0158551123e39cc3fb40ef81de001419385a30282396c07540ef83b6124c48e80ef1fca084a0edc0c1000606e411e41d98f26149a0adc551027f408448e412187e60484249813f0e3a06e43dc83f510be017c0fa80fc827f08e441d813f10d608ec0ed87b8827f35040a082390b4620ea090c3f3024204fc0ad81d9047608e43dc886b1076076e0f3819d1b7107666a08151029207141db8ffa82b70fcc090886102b607fc055866c82b7079c11c883a824321c42fd85f90e3a0fd442f81eb0612350443584a9024221840578ebb1d56123c82584ef04ee0a1413c82f1091a3acc2a984d705da1ee40ec815a824321c409f83091a8221ac25483f510be1324090886303b613ac7d441db9a8221ac438853d07c6076c6a484251e3e21a42618ede8243067c6ba886902422192184c71d0282080c0fac0a70cd904fe09f886f0f2605240a884c90e66037c0a0842903fa078c184413f90e204fc66e886e827f21c4426813f204208dc41d413f8f7221340eb88711efe096425684a9033a0fac434886b0866059c0a481f5027d0fae3dc8f7f094a12b4254886907d621aa1fac71d1eaa21846b78c7b049d0fce1fa88df09460fcc4338ddd0d610fce06083f287eb245481085c487e726a43e785c485630ac46a043f18a263d342da43eb885e08cc2898d1308d210c43d18ca087cb0fac00141af835e19c47a243dd851638520edc53d07c6076c24643af882a0d72117c22f11f20ebc1ee422f8aaa08ba1d7c3af000a3b941f28217101a1a2a1f2c623045d0ee615e8ca91ab908be11783b9042e3e6c345422f845e050422882770772085c60c868a87733e8c47c83b907bb327442043b99f461d4c47c422f91ba23dc11789c111f108be47b80c1045d0ebe06088f8845f210474587d3047609d20e7ca5d048a258a081c1cf020614641174103820613fc1fa41038206073c28c867507e634b41d7831709e50ebe69681cf07e6193c28c87588207040c05d8369039e0fcc2d681170cb50e9e2d98b2282070dbc081865a839f0fcc0e7431d88f211f4249430197e22fb41628a7c851f16543e541b3817e0c02096c2970f0d049606f8fe50b1904862898e2280d310a44fe402180d2008469640318ae200c422840219dd2048401082fa80db030409640699b2a04940d9831d07f2048403480211e5e01b400184191f960a3c5eb823b04be0e9c50f8451089200ec27d84f50856352c15e8ee0874f2e0408a863d02160214818845080db01b403483f91a8501b609283af0042048412f83a7005601b42e687910b121c921d7c12100423cbc09283f900d2350c05d808116690e9e3d6878b05de1dba147ce470439097e36f86fe846740d422541b3863a0fe4034803108a215c420d412580420c42090c06906a216ac6ca806902421074001412182420d440108e5b101d04860348351004204843e68fd882430d4436984e480d30484092841509ca01a40a88021036606e4208823d021a04440878e8f046a025c22484ff09f209941d8412582260444034814f024a105c1a9823d1b2a349c001412580d2105c1a98031024a))) (q (ReplayFast.packedGroup 6 0x40c3758d7304ee0a5c14e818d0d8e155c19f82eb0619026e04080cf0dfe026c11d8664813701d404d8706819f01640ad86f480b301641b48fb30056199202cc43b019e08e402c828a819f1b5c32880811aee01ec1424075a04207ec11b80750e060256739866480eb40840fd80bf0d8e01d406786650472194401f8f4301fa035c0408369012a0f7a067c1b900eb40840fd807500f708dc33240758dea40840fd8143040608e40a1808106d23e62039c7430b4501c605d812300e1016611d874280ab00ac3a1403b8176111c1c2803b0172024414b851f00f60872003c0070ea6001c06785090a4e01547a0879280ab038c03a800700b2033c284852708f2178423f805500e617bc365860f1cfa18ca071c059035a01d2067c07500aa016411b81ad0bcd01d603a860300e6001c067823f0b2e355430240cf84b6016202bcc5103be163202ac00700b2015469f85f50a12149c30a807300ae096411f80cf0c2212e466d82b10bc2384c30640cf800e015469f85f50a12149c30a807308fe11e430685e113f2175a02bc07300b2001c0e88c510c22075c23f85e91fca183202ac0cf00aa015c6b88058819f17d403acc9d000d01ce188800680d73ba40d94059800e327429680050bed001e69b800700b21774060806a80b3001c01585db1b02016402b81410286177c6a0844b1d6e178a035c0071a6e1792003c2191b2a001a029c0ab042d001e11c806b000e086c02a805900a62c2c0828ba880d7001c16b805500b2014c12b806b00e618542fa824700e901ce16b800700d6095c02a805900a601cc302824100eb2ebc0828b0e80e70b5c035805500ae35c2035c0550c0e01cc30f400780aa01ac06080070c0e01ce67d85f6800f001c1f1806b018234fc72c85f480d70b5c00381190182185430f805500a6095c302824115c204245cc4007800e01ac12d860680d7001c02a80570451001e035800700e604140718075019d038e123824b0c0d033e2fb82450be901d6029805705b101ce16b81050c2a187c0298057022e2c0412082d90c0901ae003823b00d63bbc1eb8515027501ae16b8007022e08ec3d48ca1093201cc03584dd00ea03fc0f080cf077a2f8c0dd82be819f3f5c2f082ad182901d611d82d70f5201cc03584dd000e045c0298b1516422c6415f84cb163d01ae039823b0f52001c029806b1642098c0298b2105ae045c58a823b057e078458384cd163d01ce24c823b0f523284003807300ea033c14d82d7045e038c14982f10bc212b411542f18a2611a214dc23b00a6098e0ed85e10f5232840cb801b01c60be41a782bd074e115c22a8afa819f08ec3d484dd00ea01cc11d800703c208ec16b8117019e014c0868293099e2bb2067c053160a2c4429d82bf0c3e075c2f94075820a001a039c007020a001c11d87a900a6043457b400784760bc43d4823b05e2033c17882d704760154029800715ca2f040358bb709ba07845d384cf052501ae2b1806a800f0bc411d8ca100aa014c14d8007032e004c0f081db0bc2098c035c31700d5001e244800709be0d6a003c00700ea01cc02a805315b62ba45738adf0966115c2b6429b85ae08ec02a82f31776137414981e105362e92179c2f1093208ec16b822f05e6137414942f386860bcc0d6861f0c2e0f9c2db861885e717ac2f985b707ce17b2117c05500ae186c3188d71045d0bc63fe805500ae04245cb42d78476015402b82d705e20bcc753876b0f5204445cb42f3823e414a178c2d704760bc40cd849702321daa178c10500a6015c0808aea85b3086c57f42d785ae015402c82d902122e7a16cc10505af11bc16b81191d4d0b5e08b846e845708ac31742bf8c3a18dc1228610853713345dc429380aa015c30e86371ae21842115c05500b2015c6ab83d504561852131cadb15d2115c57342199a7e08e430941d584320752111c26308c207560ea8359087627046aa822284c708640ea8359138225a210cc2f303aa10ec19e41d58432098c0ea831105261d146aa829b1dce230214dc4611bce281a149c219200d075640c802b03aa3ebc0508e131bb21f12131c3591032098c01586ad0f75098e10c83591aaa271c40686c8843317fc1888e011032384c64e87c483e721bc48e8e59137d06d610e812317b9024e01780b8811f0be4250407181022cba017c29b005e0dcc0da402f805e005c03880bb052e024a038c02f019a148c14d8d0505b20b541b982d7011e028405d8293052e047c7fe8523019a0dcc6538017057e07cc10c826319a21004004812300e21e844ab8a4f20422f145e788ff02de077611b882c80e3002403883a0810708dc3a1407197c62f145fa8bcf038211cc0418143028a07742af85a514d6299467a8070853700bc1da80ba812700ac3fc402f81760e140f980bb005e033429180190022005c0498169023e086203ec29b00fa114214dc29b00fa3a5a14dc55502820a6c11c87530102080a14dcc9b0517405c2d18f9b0d2501f6829829b0516400c12882f11ffa11647fc807d0e2a066a178c29b0a3a13ec6a580cd08020b5a176c23901023762142ccff042509ee83d80a701561c8213cc47308ee124a134ccff045d099e23f83a0849f0fec35f85aa8427084c0fd86830182069c12d4213842608bc7e381fa842707ec130868283f71a4c0fd868d0a5a037c23a848308fe) (q (ReplayFast.packedGroup 6 0x396c49941ab8182213c3738937039224cc0dc8021036206aa0e4c6e7126e243c23b8f6d00561f6a0e0cd95042d06ce75482168357122418881ab03660bb46e188ee83571224188821712761f6c49081ab12720d0c6ec82a11b023a2c1a58239028224cc0d4905d0cf506ae2448311127624843ed81ab1266050c6d285550d2906ae244831112761a642ea9037094a12242aa81aa837708e410941b384c2085a0d8c5550a2217541e383b906e606b6200843520a506ae7978557035624d44908dd3125d06ae0558dd112460e020c9c21704c2213a035c4e904aa0c440a883a100d622f42128311117a1f2c446851b00f6212411c8f570e5d01ae0c9806b04ee173a0c9c15109d20c44062881080d7146c75584e907020c44035824d032639d440e419389d20c4428d83811d5601ac11c824d032239d4510406b82a213a418886e30d8a109403d8e750e821e2c0358556832307942128dfd00f60d8447a415b9832085a076c29101d9054628d85d5038a414c200811b119900de01b8dbd08a104960028eae818b24ec06282170a3639cc12d8a05047e09742a481d107c63cb420440c59a4e08fc49d8d9f140a1d7401085d31f9626144fa8a010a960e82003c0070189045e0038190820b001c100400f800e003a024c007009103fe003859881c72754401818b11d5037e5c08054819f0d0c7c18d41094a05040a840c9a0b60e8205fc4c512c9026e0bb853280e3013c7e3809b009d015e754803f809e00fc02b8071144a124c1e2809b941e14441978946812b050c6654071809e00fc02b80710082155404a8a18813309744a4409584aa226c745808380562072038c02100e2264c4888261131101c628d855500e2252203dc1e7096901c6010832f1421015e038807b00ae124c18888f30b4605043b48a1703aa384c3138a1c80af015c188407b812a020c03d8d89069e2b1c1df8ef880f71754389898c80e301c403d8095808201bc1df831080df285c037852c80f701c403d808389263bac50e8507052a1dd203dc23921061d5c2ea8f25131a25e4283829d0ee901c6015807109260104092852c80e301c43b4807b04a20254726407b8622163464e889880e301c440d8819142d01c62c68310807f00ac0278071007e01ea03ec189035501ee4a480759ce6207201fc04f007e01d4773807d0106129403d8941013200147bf40999dce0c4444984bd1b4211e450a407b8ed2025418884bd00f5025628e81ef04a2032404a81150469025624a85011a72026417f408383923b9c18880831126368423c8e011429020e18884291ac2362465e866100f703bc44a807b0c7101f6020807d000a1e4c7a0886280fb24440208f7f094a14a4284850710c633f44c6407b8a0e01f444a4075809e00fc3f5807b102a01d406f84790f0e205c14a8519097a151a03dc04f007e11fc3f580758a52142428387bf102e07bc128862b0c4e05a4747811520d500fe038808300ea00fc40e8a1911ea25240a181d71b02411c662889b1442189c1d0407580e2020c01f80751dce39cc4a040759dce205201fc0750ed201d447a894903ce15d44ef81ff015600fa03ac14100f6207447a894903ae411c03a8a208107236c8138071132601043c98e2b1cb6263203dc76900f614b203ac42900ea349203dc0df0f0e10a403ac12f052a393a038c5550a2224441978d951311013e0388a29009e15544ca407388da14a2027c04f145201c664e87531139013e003862d1b2a252c509825d04b61fbc206840703820cec027406f800a0d62033c399188101665278103145d0156352803f805601c438180550dfe016433280670d8e097c03980750ca200fc7a2830f04ee0cdc03d802100d6048c57980fd00de041c040407b8cca1bd43a18ce709c206c203ac23900e7015402c806704be1bfc109878d00e6168c74a86f50282396c1d0406780aa1bfc33280750dea019c11c821303ce168c6dc824502820eac3f6870680cf0154038870300ea1bd43288f550dae019c6b780a1050901d602a86ff0cca108c0a18073047219446bb820308861b5c05083ee80e71994034c2af0425015603486c700aa07ec039870300ea020c6a08141046e19940eb81b100f5020e1d087030dea020c6624075885e016403480730e0601540fd8075197a064c04a407b8472194203ac42f0cc21c1c7028f3b0cfd01ce02a81fb00b201a40399009096e15bc65e866500ea1bd474585430cfd01d670a8ca51eb101ce1d0805503f608dc02c806900e6199436386f50e8636c44e182030d7209dc14180a10b0a1b5a039c6650d8e10a46a08449028209dc3d781af0f1e194202ac15b00aa168a034c02b00d2084c039806902b6084a034c23900ea1b5c11b866500d23ed437a40758ca201d437a8d7700f501d6057871e80b3026c0fd8059017e1c0c038c02b0129016603a8707013607ec02c86f5019e01c4071878503c613e40ff80a10b5e35ca071c6bd0ca21b1c71e80d700563d0c33240718d8e033c03a870702061bac04d81fb00b21bd407f80e30d7a01c4791821d00fa1ae207fc09b03f607bc176867e819f01d43838103013607ec02c86f50852033c07181ef043a3ccc03840e380ea1e1438340cf80ea1c1c04d81fb00b21bd421483690e161f8481e837509e1026e02c86f500ea1c1c04d905f019d026e04d8cfe819f) (ReplayFast.packedGroup 6 0x26e015807b013600c424980eb030e075c21d8191020a04843bd813f0ec608e483188e8830f026c07581910fee10ec0c3409b87e6064403d809b0fee030474588708137026c075807b1c0a138a04dc3f301d6114c03d87e7028606646c080c1033a1294257845508ae137c43581d1068a062424e849f09ea0ab4299809b02e62fe20cecce104ba01ec06085811b0207442728203066e06742068864833b0284060864d047209ea0ccc2790fcd03ae03d87d701d60fcc0a180c11b022132075c07b0062124c0c8891f095a10ec285853f0a7a0f8c07582051bb236040ce81410896350420f89191db2382c11c82eb07960a846a48910832301ec06081911cf201ea0c8c19110c23e740c64191805604a6094807b008200c4249818d1f221fa40eb8dd920c6088411c88d8825306ac7c8818c801f04a400741879c0a03aa09fcddd03190416060807a815b029c101407b80f60c44056807b067a1d4c03d40ad80f61d4c03d80ad09d210ec64e8120815b02b42498105027e05e673987b8827f1d5403d4105993a01ea056c07b193a213203dc1050ec202b409f89bf008207ec1d0807b136e168c0a0817880f704143b0823b0fea01ec2dd849282f304fc4df8d4100810416082811783ce028c0ff410591ce0bf448e807b1ce6124a056c23911cd01ee03d802107e606443fa814303321d8410180a3814e015203dc179046e061c12a87f5123a267c0cc876100f6264c0c382050c5226fc1f380eb0286096c204820303fa092405680a309de13ac0f4825d088614f408b8104833308e40bc4187830e064611b8178830f21bc0c3824307e5061e03d899310de061c2ea84e902a20e844db860b1309061e010899f00f6264c4df83e703e505e61e788e700f6061c43783ed02f217542748151074226dc28d8191130905e6010899f00f605e44c94187840a061c15783f2830f10ec0c34179874626fa03dc179047200ac3fa807b07e6050c143407b82f200ac3fa80030baa13a411c83a1136e146c473842500f505e63b0817910de377402a417982f210ec102818784aa03aa0bcc76100561fd41f98d7705ba2612097c12f02df085c08fc51b023d04be0818d9513e9047e19781aa82070c443a98103023e03ec13a411fa13210a428d811f19ee08cc7748ecc823f10a428d823308923b34118826a820703ec10885c281f708e43a9822301f6040c08f852b0622121c2a68e8c823f0ff407d410381f608ec18884290ed204bc17b81c707fa3f7a07dc23b0ea60c4411185030ea60c4421486890a3614b43c987870bae36b42d882151b120c7464e8733090a22d2039c10300e5025e1a8824e801f163c007406d82de080a01bc6090fb100c601884010aaa00c408f8119018203ec3ce81b90042102c0cc8037056e131c1d68491066e0af426f809702f201b43ce816d023e04741f183b71bea05dc73884510dd209dc0508187031a069c39f838103661b420c3c40502b503ee0188c0d086e37c201bc031056e00841ab4031806206e43ce806d077a14546fa81771ce2396c6a0845109f613f42158199057a0ec43258115023608d40878037021609d201bc187006201b428a83bd1bea39c427d81771cb610ac15e83b1018215cc08d810f09fa06e43ce8d410332045411a83db08a205e42b4803703960c0c07d86f3033a2f9207dc1df0e722f8407d8b98830f00c40368515077a37d473884fb02ee396c21582bd076203042b9811b021e13f40dc879d1a82066408a823508a205e40c3856917be077e1bb819c830f00c403683bd1bea39c427e81b90f3a05dc6a081990a2a13ec72d842b057a0ec408a84510c96042c08d823504e905e60bc817d056901b66c281770a6d00c62728cb500da0b8c018406d80da32d427282db0f3a137c0608d970302061c1d682bd084e07261cb81b183c63cc20c3c4e505b6077a036ccb5030e06c40ef8cb5030e06c4272831500d906c62728ce505be1e9a0c3c5551a0e06c4036c4df09ca32d40608d0700da34940c3844909f606e42288141004214bc19b83b7076204541ed81df040208e43ca811b0432169c0c68f9b039108660f5819c840316442dc41df804240620e4c40d042d06c665a84e505be1e740dc802100da06c42148d410b06407c2978ecd075a0d5a0c3c767098d01b60c2806d030d06c665a84e505be03043ce84df036205b426383f70a223a9c0a88d2b023639920d8c4df0362131a0d9c73d05c906ae0ca81ab0ea624ea0d5c0c1032b065449c81ab121e06cc49d8485039106ce0d5890f032a24e46ca81b2835706ac2aa893a835708040d541c99b42213a0d5c5551276075449941958392065449a8689127615540d541c983be24ec0e4852d000a0806077884e83bf065449a893d0a16077c100908b094a14f2100c1df0182213c6c08141032a24d449e850b0fb6050c38d89331a8224da0efc195127a077c10b83e307ce24bc2aa85150d0d077e01081c91b2a24ea0e4c933032a384c49a41958baa072449b9013201210bc0ed893b03be15bc0ca87db103224cc77482330f45077e46381c9126e24ec0ef893303f7409c72d41df8a8607520e4c93d091207ec0e481de83f708044998e5b028208e40fd4201846e1f6c11c814303f70a8410141df8aa224ea0e4c8c703921f6c49e80c12116213c1cf84a51dad07262d181410286)))) (q (q (ReplayFast.packedGroup 6 0x8944ab409781fa202c0ee4059949e100c02c851b1bbe08ec4ab821f105a367c8068a4b148e025c09e4103a052168a07dc6470b4503be746800481d708e447f40cf819e2fbc5f982c317d5033e0678bed058e2f9a067c2cd05822fc2064c3f70302076468840a394da0f3454c408f843a166a041cc9d0ced01be48488d31ce61f5202bc3b318a500fe7af8769007d013e11b883c807f01044e0803f193a215201fc0091f8637a464e8fc30082227c01587c316861a244564037845a3442004c1031f85001600480370d3600140378057076e06ac0558f6b1a49002601b800500ae00c44a38009128600fc0278041127e11ec1a384d3128901be65a80048013015c00480371cb608e40a085a31191015e01b8941006e1a6c01b80051f4606ac361805680db0a441519002809f15540024037800a013c29c808f0342032401b80831c0a01bc0364083819200dc047804f000a020c036859f0145020e04180048193023c0a185a31b02028e0028009047204b204cc47b0081023e015804f0012408404740839f4e3762027c0051f46001402780371f8e013c0418099042e3e4436d4099800a09840274083800a1444197889080df013c0378d9f1c0a3c6c7ce867280df1efc4038f910cbd00fe6ca8004806f0304002c06f006e00fc4e0808300120014037804f006e03ec0a88753112501be6aa8036800b00dc0378005142e03ac40c881a800b001401b80738ea60752002c005006e01bc4a08099009e00fc015881503ae01cc6d0889280e704940398a0a8133001466e8036800b00dc002806f08fe224c4a084851c0a00fa037c099028200dc04187530b4601bc41f40998ed200da047c2390fa1020e64e80378056020c4e48037143220740a181fd040613bc050844304ee09fc14180410b0a277a03ec14300eb2d14221403781d6207403788f500ea013c01b8a2103ce36e41228948806f01bc47a8075009e252440e8037144a075c04189c901320d04020807d074212b4842407d88520f7403e808e8133207401b8a25129201d4027806f03ae135c0648ef1032d01d601b8a25103a020c4e4894901322884051881d00de23d401b8a25129201d4723889a8133207403788f5006e28944a480751136020c4e48539007e0d0404c8f8919f9028e0678a10806f002411c881d001223d401b83a10baa396c02780030ebe28846fb8f4f113500de4a488f5006e028c0274037801214e41228dbb144210a401b40838012020c29c80ef144a01bc47a81051432294c11d86fb1442207436683a0820b0024082806f055e23d2077c00901de286411d81170472288440e88f503f6026208bc0ef14323504037902711e9041611d881c81df020c077809b09020104075881d00de23d41968a21085e18ac7ba81f5113503be004823b025103ae11d80088193129425680c88107020c0758a248107020c01f80ef143212041e940ef81de2afc00440ef80aa3e744ef40eb809e002411c823b1292028e12a804f11ea079c40e889b048236e42748a20813316ec1d0407583ae418a037c239001101961a080408013019403780091b2a0152038c281008101b6449803111310196015806d00de019450c8071014e398c40e406580e2029c75e806d00de01c4053806500ea272467f88f501fa017c07740758cde0a74737807700561dc2037c37d00110196038806500da01bc75189de80df040c037407180da0024201878b074a14aa036cd9500130024060800900da05e4391406d801201b433985150a620edc7ce888080db00246ec8fa300c9015e01587dc801300243c5805711ea08dc40e8099014601b2004c009062213a4037cd55009d015e8138057022e1e2a02bc7690ea632741088892801301d402b88f300e228942d1814100121da4037407191e6251c810807080af03ac02b813f0e92061c4a48f250a0a06ac08287511281061e03a813f11921d240f38cff1d7602847d281aa82f319146ec80a11f4a117a09fc07501d6015c8108e7300561f42096c0c1107d03ae03a86db0f06029c1344075827e03ac03a8ddd0db501d609f80eb00ea04b40f281791bb23aec0508fa5032905e612d823f048e013c01f80711d4e0d1c6ff40eb825a2144075889880eb04fc0968075113207946ed86dc80eb01d44a48c9d10a101d603a8e0501d739cc0754075807e01d4107889a80eb00fc03a8c9d14322844240834709b2075c077c237103901d6077823700e904fe09687230e9238143c480570f0504b63a9812d01821e2a096c753025a04fc11b80c1103904fe0c3813f02f1061e739894882f305e47398f57035505e6739893f12820cc4090413f87a635dc7398481035625241e18040825b1d4c0608a2482530f4c40e4105820a14a2090cea900810416242812d008103ae11b87be815b3ae410b409b88e6099a03dc4631b2e006c15e40418082365403d4041820a010404d807b0a2602b40ca80eb07e6385472d84270282168c2d788c481d70104426802b057102b62558041815a010407583f310e207940fe802b0cb903ae02080ad10e2079404d8f311cb502b6702802b015a05e424940ad81d61ee403d803107e6050c2d1883b04720634056871c81d712ec432409b813621a448b80411c0a26ca020c09b00f614440208917065e2662020c07b0082303421383b71d5a06340948f9d0325) (q (ReplayFast.packedGroup 6 0x32c2b880db824608745ed838501bd032602e829d00120c5480480250846026c047800904ee08740c1844281370034047805d0a420d9c0b4809b01920a34801803d0dc20374066814c819305a456a82a91cb607c40e3409b82d20d9c14f82a301362b341d9874a801b003403cc29f011e01e204dc46b09b60fda03ccad106ad003602e851f00ba00340b38169002600ac2b480550ae2026c00e80cb016a08e40b0821d043201e204dc2390b6100361b38125011e017404d826519762b1401583510ae200dc0c0800d1fae162c2ae84331592032c07086248137049402e8e7708d6136c2b88009004a09dc6078da4811f017417082df05320b54047832902ce036c23584db0309023e14b81390056017414c82d50b7a002414482df06a60cdc13b809b01921a742a1808e8193063408c810481370f2480480250846110c7ad8102810708a40ca40738766090a02ec1d303da09dc02e824b0459017602e81d3002608bc13b8083024a01cc004408380ba074c11782770136020c004409b802604a419b8277053a06e40ce8e0f03ad020e00980738056270c0eb405d83a608bc0f6827700ba01cc14b80090056270c0ef407380ba074c11781ed066e09dc04c824503aa0a7400181ff037207ec70781de80bb074c0f6805d00e6091414e824b0372091413b820103ba000c19b8e0f027901ce02e81d304ee0a5c015822f001210840ee8143088501760e9822f04ee381403982e105be0a6414b8009013600ac004842102720cdc02e832900121084221823102ca395a02ec0090886040c189814303ea084412d805d0812097412483e901fd01ce0e981ed048a0a741258003037201cc0fe820301060322039c1d3048a07b4125800303720a8c3ce836d1c0a08bc285827700e6009434e819f095e14f41f1810480e70cdc1af80731c1e061a0c2c21d0309092e14b873483a732ac1db851503a507b613b81ed06a60a5c2aa822d845e00244e1802b045907b66ca83b3048a090c14882a3043a1e747fd803d03d90916117803f0011090e5ed841306fd04fe291813e8483024c08240418582010211fc2c7008108d61a4804083e70b1402041ef859201020f5c2cf00810766169804083a30b2c02041bd859a01020dbc2c3008106b61688040834b0d1c020419b89020102002c3db000906361ef800483170f84002416d85ea00120aec3ff000903a6074800481270dbc002403d807a024a097c51b035904960188124811304bc4fb404596ae0222003c045000d045e21d836481eb0f8c1f38116819f004c07a40038026000a064c1fd060a080205ecfb30011027674581d080d709fc020401384a60954067806b0a2200c42ea8555008214c40c6818b09fe0dcc1b8838f04de02742a28db30ece00ac0cd8533017a348400980c902f600b401985a102ba0c2c793415d837a069423884771c6d03262ea806b006214442aa8531031a062c1c785450ece00ac067809d09fe0dc41378db3017a348402081eb106a16fc0b680c8817b144401880bd02ba0a920c6ca230579062e03585110359033e7d1806a817b033c02040978b620aaa009cd99012e02f40c0801302d901ae03584e9004901ae015818d00d600240f3818b1f2a061a0c5c18d00561754117818b1b8607720c5c1e7084a062c28d81b680d700ac2ea806a831b00ac2ea8193031a01ac004418d9d1606320cacdd9030d040e0a1820281cf0cfc02040a781ce0012012c02b004a07cc0f781d9060a020e053805480b31144004402583b2016401281ef01060914081825880b308e40ca400980120162037c00900dd031600480c481c7002407140df8012037a02ac00900a9073e00481ce8463002414740f5801203d2117c009074108b6004831a845700247e4422980121b02111c0090ee508860048600843f00242b240818012020210cc0090f8108560048710842300242f8420f8012234a102c00912c5080e00488028403002449641ff8012272a0fec0090edd07ee004879683eb002438b41f380121eb20f7c00912c107a6004881083c7002441b41df801220920eec0090fc90766004883283af002441c41d5801228e20e8c0091149072e0048a5c833b00244ed4199801228220cac009120d064e00487d483230024484418d801221220c4c00911dd061e00487ca82a3002445f413d80121d3a094c0090f69020e0048a5a80e70024397405f80121dfa012c009004a258201fc4770081009602f803f04a214740128f28807f002445e802b001220cc0398009007e20ca039c00903ca3e5402c405f8012017c01f802b106500fe004803f0f5a0c1473986e302a2296202fc009120e079c02c802b1f2a20ca01fc009007e25841128a34807f00244b08009007e002411c8907047620cc1578058807f08ec010883321122962004c02b007e0024039813d193a1d4c09487270f8621d402f879f010505e61fe8004827f07bc280403f827e1d4c01f413f80e604fc00482390ea63ebc0508f14827f4234004c009027b14b47af879280131d4c0398008825b376444f4129827200fa092c15107c9045e50d8004820b0f6400240fd9cf60012075c06d04e502a613e8040812f02a4159405992ae00ac41680590f421bd4053830480b308e447f80592042293a02cc05500b21e840538957012e2c0c02cc0eb01fa14e402c40fd945e) (ReplayFast.packedGroup 6 0x2ac06a403380120ef407c400980060022017c071006d0026004802f04e9002601d8033005600ec01e8009033206ac2cf81e8807708e402681888013002401d803d039501460b68320807700241028539047206440e7819103ce08ec7fb85a3207e078a004c0510356002460c80548013014400481dd046e083c01d8051001208ec0ee400980a209dc0048239041e015c2d1400980a206840d5813d1dee002410740578282050c02c4051809a00ac0098199204200240c4403d807a01367ce8054807b031401581e88077085467f4037833613b2019c03319fd00d60018216806702ac02a402f8056002611c8008802f03a400240098006020400180090006005c012cea30355005e02a83051f3a017a004cea303d1000e01980131f46000c0178025048a147c004801706ce00d40158239043a095c10c80371802050c070403584ea3e8c0018009002e0d9c7d98237010500ce7d1800300560d9c004802f004a066c06f402580563e8c00b804d1f46005c10e8fa3004a004c00b81b5047200f2012cfa30066000c004802f06ce055409981310076014401a87e7045e3db4012405186ce09dc1c38033005e0144627817b15620e5c0f98c7880a300bc1ae403b8066000c7d1814100a100d60f181a503bd00ce01580171f4608740018009007600cc017805b00ae087401a8123034a08ac5e1405b9f46000c01d8033001200bc00b823900b6375c01a81a50456168c0c8405b80ba005c7d1821d00ce000c01d8033001200bc050891300d6015c02d406b834a08ac602406780063e8c01d8033001200bc1e08c031cbe08ac05081a500b5017601d80331f46000c004802f002e09dc1e08e5f014200ac04d81a5006901462228008807700ec11c80511f46005c0da40519f46005c026c21d00ad00ee00b8fa3009900ce00b8fa3043a00ec019802f00ae0d7201dcfa300a200ec019801706a206d2028c0171f460874017803300a208e401e8de906b9014611c804d8026087401ec219158100ee019803b005e0d5a01dc0331f46005c0394035813a077a012c5c1004900ce7d18017007900865dc8c8b079a3202001cfa3002e0874001400d94c62ddc0e88b6c80073e8c02a802f001a375c6b7800304420d546278021081e2a1c0e88067189500867d1802f001a375c0198e6d0715000e0068367071a008415181c5001a375c0178fa3002e0d9c001839b0196352c00e844b02621402001c0330006036a010cd65001b00bc7d1801706ce00d40068003004201341c2803b0b3501360e2802100060e1c70a804c801b3e8c0178017001a0a74398833300a22ae41d6804d857a0132028cabf001b003405a816b001a02d401a8291038d00f610e8c4e801b3e8c01a802f06ce32fc01e8291070a00ec028800d189608fc6218f53057900f67d1802f002e0f041aa82210079014601d805706aa08846274035806a00bc2288385018d013610e812317a62f5402081f3007a2b4c539403d843a048c5ec4035806a08e401a808d022a046c35b80b9054601dc6bf85fc806b0d9c01580ed007a0a7405b8077022a047401a8047064500f6076803d005600bc7d18115023a18d407e83c9009a000c11e403d802e3e8c10e402fa11a0d9c1da83891f46002401580a1002e3ecc0ca402395520f345574017966600f4083803d0a4600ac1b3837900de00bc6eb8d6f002e03cc0018389071a0d54110806d00a203ac3d58dcd0296033406e80e51952009409d84c11d36029c064802303a2122a00bc017007a00bc81e839c802f00f40178dd7024601bc00b8019019a0ea4213806b00a201545c3805d0e9a0af403c406b9cbe00be03580b5005e057c01e406b817208e401e806f0172000c050802b00d501be846803d966600f2035ccff00dd016e73181de807b02f401e802b00120d9c7d980a119fe064a01ec0bd0472016c01e83c080b708e405e805b007a3a5a02dc02b04720d9c09f841f001202f406c81df03ea015401e806b081a10fc02d80e70b5101ae01581df00aa08e40fa800900d6080c02dc79f081a016c19b8324817b0d9c7d280bd1f4a00ac06b80d10472033c070c25b03b9035e7d2802b1bae077c1b3838d04ee3ebc02a81f504520384073820301ae088c0ec80d481af0dac1b3856b1f4a01541a680dd01ae03da070c02b1bae10340ef40d181a2375c0158faf01b204840ef40d986ce02f2068c02b00120d9c06f40c9804a08841aa8c2119020bbc07140b381260574002404d86aa08840268c468137398c0f1408f822e139a043cab70e1229c203cc07903de08fc53e407994ee07645f8404d989a0f345d5402396da2a845c98023010e034405985770ac201340f08c2880bb3e8c006c09b15a2003402e84270522036404d8073843a01ca006c02b001201e40cd82d500ba026c144800d04ee00240cd85bd041a02846f48075011e05fc2618efa811f3764118407980f2003402e80c90ff6171c5628b5706da3cec0a8808f046e07e421c81cb1c0a0812047c00d0192171c1b6808e81bf08ac7cc40c9801a002402e828d005608ac064836d1f31032600484330b46087c0fb85c88137003403c8367049600240cd802b011f02f40f1407980ba0b7c14c828905aa0d9c28f8a7b1aca02345ab801d026e3de2006c079011e003431a8356801b01741a8828d013600340648167003a))) (q (q (ReplayFast.packedGroup 6 0x3c4137801b0042042c0d282271662009e0de8b3a8047000c10b81210119008600180290566008422e8ee2803709bc00a802d01e205e400d810b01423404011401b8006018c004839302f209bc00a802d01e202ec02e801b00460c9400180bb00ee002c0518e748037000c0318009071e09bc00d83950176027c00a802d01e20e4c02e83e300320cac03b800b081202b2011c003001205ba00dc01b09fe04ba010c00300520244159401b8006018c0048015003213f422684ff005a019c1c98bff0042062c18f801b00b6026404782250045006e001800900ce00a4354801b065e008e037805302590086031839300450056031801507220e4c5ff8021004709b41568027008d0086010818a803702744928065129d001e00f801b000e019c2568023095e22ec7f28d411a4a1f240a085a3108e001c25784ad1176114c01f82390e5100fe13b8429035e3ad443d829d1115006e00d800700ce12b401188ad007e1f248108237108d00fe0038067095a008c33e8e630156000c4454023894a422c0188067000e12bc01188ab1b3a1f1c01f844080471294229807909be010c0118c150a7606cc08883d108ae11545e3401b800e12b4252804100ce007c42d80312116137c42a87b70036008c01f814317f6116c6054041803e001c22984a500ce010c42c401180ce19aa003ce05008a01042568539094a001c02780030356015c00840079c0a014402081e50a16082c00181ab00ae0dec00181ab02b236040a280070701015e001801f00e206aa003c08b01560d8c003405183ca330c022804103ca12b42858539094a007c00181ab00e2004402782088023422c0088380809f1f8c11b80be808b3a2c0204043855a0af4138849a80830104702869f00063e440d540419c0a12b425780310632257a01dc175007500e60be803a804705cc01d401b82ee00ea00cc17b007500561738022802302ac32b400580c200140218122800b01840218003002a09dc0028337021a02cc20680a6800b00ec001801f002200541528239009e001401c81090b62044c0868db3064100560898005003e00e400a8357021e043400c8db30576134200cc109064500560088005003e00540808db30081005600d8019002a043c02240418076000c1208021005a03c40be831f09ca0102002c01f00c201fc1d78005047608e42eb810900a20c9413b800300ae029e73a821680af000c20380f51cea048450340058076007c030807f075e10bc008803900060a94013800508ce345c0ba8022800b0184013801f00fe00441c8839300ae043400240578006010602b840d0082101a02bc2171cea028c68040278cc20e4c3274011803e03c4030804300c2048c213800300aa00446a082330362172a008c03b0006109c018803904723a642618391057611a40b88027140600442a0404187ce015a011c0410045028e055808e807b00f43c0409d834a039c495409b807e01c470840778e76039c0d2876c80af01dc03540558292015a011c09b00aa008a04dca9b18e2074463340978472025a04cc1ab00e202a4493405b80b631ba004cfc7001101fe0ed8008806300c4004407b8f2a002203cc40b0011018e718800880c3303400440438776002201cc513001100a62888008801b099465480030a81002e01d800b16b22ddc006817502f62d2c5a381bf024e007c01680010052241483b8b6d08a602641568ca9060e018a00fc5550011003600485550012002c5ac8a6300fe010c030800d16ee000c01d821b16e606b41c98b6b16ea09940c782a5212a20d400f803907ee0c0c6cb8b4700022de40d481c30ab500a601481a90b2615ec2ac85a5028e066c2a7400b807605cc5a58177168e2cdc0878111021a2c9c5b28b2b040e15f4005400d801200341de82e880c3002403c83bd001a002401d821b16b22ddc531807f00860ef41c98b7500c22d2c0b8807b168e35045bc81c3099a0cd407f81a1034604d45a9406180122ddc53183bd035a2dac1328d950a2a000c5ac815703020fdc0a4814f088e071c68d8ecd032e2d4c0958b3702460424079832100021c640308489054d023601e877c810f00f43bb4083807a1c82040c03d0c8501e665a800880ef06947f4406b801201ac0188a310dda000c037c21700e2056a035c06b0476209c51d8e7312a501ae3cc80031eae00f6004806b007a01bc442821b1bd602ec71a84f680df002403581ab006201bc10d888b1ce601ce01587bc80df00246ca812301762cbc060827a80d700f4035806d0012085c2aa812080db3654004406b9bba002436a80310d9d00f6004803d0381013e10d8008807b00f4201811f0012048c05d8163165e086c6ec888e807b01ac0d5803d1c0a013a01ec40300da002410d8227007901b600481ab04b6145c0d2819b15761022027c1ab111639cc810804f0f7901ae00480c1097606ac70287bd04f60c12033c0c10011017e0f5803680bb1de457881b702a62cea00bc3e307ce005a02cc0710701015e2df899a80ab06b40db8aa0808301040ec81bd047e2a5a020c055153e0104553402398f207cc55840218042015c02c805b035a008c537405b98d60f345d9405983b206f4051405780ae07640de8a9c80af2abc0d68c6e8043021c38781eb004101560f581ef18d1013632a81430ced00f609180bb165d00ee6fa8008806f) (ReplayFast.packedGroup 5 0x27fa00cc003111d005e0018088801b000c41e40058006005c00680070f3600140438e370c9202ec01b8b3b035a0e0200bc003001a3d5c043400d8016000c0098011002e003470280670105005e001807100ea3a8c0a1802b0615004600f802b000600440d58071000606ac60c801a80231a7c0018f9d0355001e003801d002e000c0d58e8b0016004c008881300da3a947b18216802f0064003401581560162003c01f000e00740058013001e1bdc008869e800f000c00e800f000e06ac0088088800f002c00980ab000e01b403580150701001e001800f003a0044036894d000e02ac287800b0026019c670853d10860f9c04980170176048c1c08027081900760018067001e00744428f9d0ced007600580670032000c009888f000e142c041853f04721cda00cc01f013500460038efc801f00c4005400d800600f2005c0670032002c00687050022381433e400b8006003400c800b0022007401081a10bb21b6421d80670d023acc4fc8fe503ca09dc37e87011e6e3b1c6fe80b1014a0d8c0078d808043008c00186670db203ec76082130472194a00ec011003200ac0338e051ce61952008c00b001a0064008823700ce1a9c33581a713f2143400e86a08023006400686a700160044001865703563b046c0863f028235043518df70375002e00c80210d3e002c32b81431b020042010c021001708ec00540218016003400c80210375008e03386808043168c033804d1c0a03ec333401b80fa195a005c0190036019c001800b015e02ec0108dd90ced008600580af1d5601b40918eb5087a2cea00dc019001a194c31f8e0500ce18ea00cc06700060064055800d0036058c0108239073d008600180190156096c0d5401b8006006405581ab0036008444581e51dfa14346668007066a27ec6b482090186055c0e68d8100da00cc0938053009208d420640218032007c03680030242014a00dc003003202ac0d582471116000c055801b03550076003853e8033000c012801f000600640109021003a01b46ec80671116211c2038d01006e024c025801701a6103405d8123018607645c34021803a01b46ec8067114500766ec801b8006019c7398f9d00e500660018dd9001a019c751888e802b017c206400d803e0002005c00301010006137800b000209dc00480ef1cea008a005c4010006000413780f1010a019c014809700aa002c1b883730039002e014806300f60ec4031800104de03c4042845d03920032000c00906ba000c00480630036005401680f104de008408580230076006401c803f015a002c000838100e206f45a78b4916b602a42b3403f881a000c0318015005a)) (q (ReplayFast.packedGroup 3 0x1e002823b0022001c000807100ce025460c8e050ca9001e0058005047200040098071070202ac03486668003001c0098000800f0014003801700ce00640f28f9500560082003c0670022001c11d8239001238140a185a300190026702801c800f00440338e050045000e00a8009000e006c00880671c0a000a004c007002a002400980350242009200ac011000e00540148009004e0cbc51540278026001c0388c19005e1be200ac067000e00543778f91115100560038071002a306433c4015802a38140084015800e290c00a86fc8007000c4434025800627ea011c003110900860018812803b000c3de401b8006) (ReplayFast.packedGroup 1 0x3e003c008800500060004005801300fe001c00482391f3a1bdc3788663201e084a004c23b0009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23348 : (runProg 6 (evenMask 217) (s23348,get4 s23348 0) p23348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h44 h46 h54 h61 h64 h76 h79 h84 h94 h96 h107 h116
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have u90 := (R u26 Z1288 26)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s23348 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5265,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z5784,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨(R u107 (R u79 Z2446 79) 107),(R Z7522 u28 28),(R u107 (R u79 Z2446 79) 107),(R u107 (R u79 Z2446 79) 107)⟩,Z4347⟩,⟨⟨(R u7 Z341 7),Z5465,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1726,Z6824,Z1726,Z1726⟩,⟨Z2678,(R Z7835 u116 116),Z2678,Z2678⟩,(R Z4812 u76 76)⟩,⟨⟨(R u94 Z681 94),Z5576,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6973,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4900 u76 76)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5668,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R Z7192 u16 16) u28 28),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,Z3430,Z5020⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5293,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1461,Z5833,Z1461,Z1461⟩,⟨(R u57 Z2509 57),(R Z7680 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4473⟩,⟨⟨Z440,Z5489,Z440,Z440⟩,⟨Z1757,Z6864,Z1757,Z1757⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4833 u76 76) u96 96)⟩,⟨⟨(R u79 Z788 79),(R Z5598 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7035,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z3059 121),Z4956⟩,⟨⟨Z1076,Z5692,Z1076,Z1076⟩,⟨(R u107 Z2233 107),(R (R Z7303 u16 16) u44 44),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3545,Z5045⟩⟩,⟨⟨⟨Z87,Z5424,Z87,Z87⟩,⟨Z1554,Z5855,Z1554,Z1554⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7749 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4739 u76 76)⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5507,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1819,Z6888,Z1819,Z1819⟩,(R (R Z2874 u87 87) u103 103),(R Z4853 u76 76)⟩,⟨⟨Z864,(R Z5626 u96 96),Z864,Z864⟩,⟨Z2042,(R Z7085 u28 28),Z2042,Z2042⟩,(R (R (R Z3234 u61 61) u64 64) u191 191),Z4977⟩,⟨⟨(R u7 Z1137 7),Z5712,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2280,Z7396,Z2280,Z2280⟩,Z3757,Z5215⟩⟩,⟨⟨⟨Z268,Z5444,Z268,Z268⟩,⟨(R u1 Z1666 1),(R Z6738 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2656,(R Z7783 u44 44),Z2656,Z2656⟩,(R Z4777 u76 76)⟩,⟨⟨(R u79 Z626 79),Z5527,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1857,Z6923,Z1857,Z1857⟩,(R (R Z2927 u116 116) u118 118),(R Z4882 u76 76)⟩,⟨⟨(R Z942 u20 20),(R Z5648 u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u57 Z2089 57),(R Z7132 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3355,Z5000⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z5767,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R Z2347 u125 125),(R Z7455 u16 16),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z4103,(R Z5242 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5270,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5788,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R Z7535 u44 44),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,Z4381⟩,⟨⟨(R u1 Z398 1),Z5469,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1740,(R (R Z6844 u28 28) u44 44),Z1740,Z1740⟩,⟨Z2719,(R Z7845 u44 44),Z2719,Z2719⟩,(R Z4818 u76 76)⟩,⟨⟨(R u94 Z692 94),Z5584,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1931,(R Z6990 u116 116),Z1931,Z1931⟩,(R u57 Z3022 57),Z4922⟩,⟨⟨Z1023,Z5680,Z1023,Z1023⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7248 u28 28),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3449,Z5033⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5298,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5837,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2538 121),Z7713,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4505⟩,⟨⟨Z453,Z5494,Z453,Z453⟩,⟨Z1761,Z6869,Z1761,Z1761⟩,Z2827,(R Z4838 u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5603 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1986 7),(R Z7049 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z4961⟩,⟨⟨Z1088,Z5696,Z1088,Z1088⟩,⟨(R u107 Z2237 107),(R Z7356 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3610,Z5049⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5429,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1562,Z5859,Z1562,Z1562⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z7755 u28 28) u44 44),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,(R Z4745 u76 76)⟩,⟨⟨(R (R Z519 u15 15) u43 43),(R Z5513 u96 96),(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨Z1825,Z6892,Z1825,Z1825⟩,Z2878,(R Z4858 u76 76)⟩,⟨⟨(R u84 Z894 84),(R Z5630 u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2048,(R Z7093 u116 116),Z2048,Z2048⟩,(R (R Z3260 u125 125) u128 128),(R Z4983 u96 96)⟩,⟨⟨(R u7 Z1145 7),Z5730,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2295,(R (R Z7419 u16 16) u44 44),Z2295,Z2295⟩,Z3822,Z5219⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5449,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u65 Z1694 65),(R Z6762 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2661 u116 116),(R Z7801 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4799 u76 76)⟩,⟨⟨Z635,Z5531,Z635,Z635⟩,⟨(R Z1869 u116 116),Z6931,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u57 Z2940 57),(R Z4886 u76 76)⟩,⟨⟨(R u84 Z952 84),Z5653,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u121 Z2115 121),Z7146,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3378,Z5007⟩,⟨⟨(R u57 (R u26 Z1244 26) 57),Z5771,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2409,(R Z7462 u16 16),Z2409,Z2409⟩,Z4199,Z5248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5275,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1389,Z5821,Z1389,Z1389⟩,⟨Z2487,Z7598,Z2487,Z2487⟩,Z4411⟩,⟨⟨(R u65 Z421 65),Z5481,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1746,Z6851,Z1746,Z1746⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7852 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4823 u76 76)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5590 u96 96),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7004,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u121 Z3045 121),Z4929⟩,⟨⟨Z1049,Z5684,Z1049,Z1049⟩,⟨(R u107 Z2217 107),(R Z7261 u44 44),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3498,Z5037⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5306,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u94 Z1478 94),Z5842,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u121 Z2547 121),(R Z7732 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4671⟩,⟨⟨(R u26 Z460 26),Z5498,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1787 u43 43),(R Z6876 u116 116),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2839,(R Z4843 u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5610 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1995 7),(R Z7074 u16 16),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),Z4965⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5700,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u107 Z2241 107),(R Z7366 u44 44),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3645,Z5054⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z5435 u96 96),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1592,Z5864,Z1592,Z1592⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z7763 u28 28) u44 44),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,(R Z4749 u76 76)⟩,⟨⟨Z548,(R Z5518 u96 96),Z548,Z548⟩,⟨Z1834,Z6896,Z1834,Z1834⟩,Z2897,(R Z4863 u76 76)⟩,⟨⟨(R u84 Z906 84),(R Z5636 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2070,Z7107,Z2070,Z2070⟩,Z3319,(R Z4990 u96 96)⟩,⟨⟨Z1182,Z5742,Z1182,Z1182⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z7444 u16 16) u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3854,Z5227⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5453,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u65 Z1701 65),(R Z6777 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2665,(R Z7810 u116 116),Z2665,Z2665⟩,(R Z4803 u76 76)⟩,⟨⟨(R Z650 u69 69),Z5550,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1893,(R Z6939 u16 16),Z1893,Z1893⟩,(R u57 Z2947 57),(R Z4890 u76 76)⟩,⟨⟨(R u84 Z998 84),Z5659,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7159 u44 44),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3386,Z5011⟩,⟨⟨(R u121 Z1276 121),Z5775,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2428 107),(R (R Z7472 u16 16) u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z4245,Z5253⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5288,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1393,Z5826,Z1393,Z1393⟩,⟨(R (R Z2503 u110 110) u128 128),Z7631,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R Z4439 u96 96)⟩,⟨⟨(R u65 Z428 65),Z5485,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1753,Z6857,Z1753,Z1753⟩,Z2764,(R (R Z4828 u76 76) u96 96)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5594 u96 96),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1957,Z7028,Z1957,Z1957⟩,(R u121 Z3055 121),Z4952⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5688,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u107 Z2224 107),(R Z7298 u16 16),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3505,Z5041⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5312,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5850,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2556,(R (R Z7739 u28 28) u116 116),Z2556,Z2556⟩,(R Z4734 u76 76)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5502,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u107 Z1799 107),Z6884,(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2853,(R Z4847 u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5614 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2032,(R (R Z7078 u16 16) u44 44),Z2032,Z2032⟩,Z3211,Z4971⟩,⟨⟨(R u94 Z1119 94),Z5704,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u107 Z2273 107),(R Z7390 u116 116),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3670,Z5210⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5439 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5869,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2623,(R Z7774 u116 116),Z2623,Z2623⟩,(R Z4772 u76 76)⟩,⟨⟨Z609,Z5522,Z609,Z609⟩,⟨Z1848,Z6900,Z1848,Z1848⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z4867 u76 76)⟩,⟨⟨Z932,(R Z5642 u96 96),Z932,Z932⟩,⟨(R (R Z2079 u72 72) u103 103),Z7123,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z3325,Z4995⟩,⟨⟨Z1198,Z5751,Z1198,Z1198⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7448 u16 16) u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R Z4045 u76 76),(R Z5236 u96 96)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z5460,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1717,(R Z6788 u16 16),Z1717,Z1717⟩,⟨Z2671,(R Z7825 u116 116),Z2671,Z2671⟩,(R Z4808 u76 76)⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z5570,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6957 u116 116),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u121 Z2957 121),(R Z4895 u76 76)⟩,⟨⟨(R u84 Z1008 84),Z5664,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2136,Z7166,Z2136,Z2136⟩,Z3424,Z5016⟩,⟨⟨(R Z1282 u90 90),Z5779,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 (R u79 Z2434 79) 107),Z7494,(R u107 (R u79 Z2434 79) 107),(R u107 (R u79 Z2434 79) 107)⟩,Z4321,Z5258⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5266,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z5785,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2454,(R Z7523 u28 28),Z2454,Z2454⟩,Z4359⟩,⟨⟨(R u7 Z344 7),Z5466,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1729,(R Z6839 u28 28),Z1729,Z1729⟩,⟨Z2680,(R Z7837 u44 44),Z2680,Z2680⟩,(R (R Z4813 u76 76) u96 96)⟩,⟨⟨(R u94 Z684 94),Z5579,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1924,(R Z6980 u116 116),Z1924,Z1924⟩,Z3018,(R Z4901 u76 76)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5669,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2164,(R Z7197 u16 16),Z2164,Z2164⟩,Z3441,Z5029⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5294,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1464,Z5834,Z1464,Z1464⟩,⟨(R u57 Z2512 57),(R Z7682 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4475⟩,⟨⟨(R u26 Z446 26),Z5491,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1758,(R Z6865 u44 44),Z1758,Z1758⟩,(R Z2771 u125 125),(R (R Z4834 u76 76) u96 96)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R Z5600 u96 96),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7036 u116 116),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u121 (R u107 Z3060 107) 121),Z4958⟩,⟨⟨Z1077,Z5693,Z1077,Z1077⟩,⟨(R u107 Z2234 107),(R (R Z7305 u16 16) u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3546,Z5046⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5425,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1555,Z5856,Z1555,Z1555⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7750 u28 28) u44 44),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4741 u76 76)⟩,⟨⟨Z493,Z5508,Z493,Z493⟩,⟨Z1821,Z6889,Z1821,Z1821⟩,(R (R Z2875 u87 87) u103 103),(R Z4854 u76 76)⟩,⟨⟨(R u26 Z882 26),(R Z5627 u96 96),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z2044,Z7087,Z2044,Z2044⟩,(R (R (R Z3235 u61 61) u64 64) u191 191),Z4978⟩,⟨⟨(R u7 Z1139 7),Z5713,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2282,(R (R Z7401 u16 16) u28 28),Z2282,Z2282⟩,Z3794,Z5216⟩⟩,⟨⟨⟨Z270,Z5446,Z270,Z270⟩,⟨(R u1 Z1672 1),Z6743,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,(R Z7789 u116 116),Z2658,Z2658⟩,(R Z4778 u76 76)⟩,⟨⟨(R u79 Z629 79),Z5528,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1862,Z6926,Z1862,Z1862⟩,(R (R Z2928 u118 118) u128 128),(R Z4883 u76 76)⟩,⟨⟨Z943,(R Z5650 u96 96),Z943,Z943⟩,⟨(R u57 Z2091 57),(R (R Z7133 u28 28) u44 44),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3372,Z5001⟩,⟨⟨Z1235,Z5768,Z1235,Z1235⟩,⟨Z2401,(R (R Z7457 u16 16) u44 44),Z2401,Z2401⟩,Z4107,(R Z5244 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5271,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5817,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R (R Z2479 u16 16) u44 44) u64 64) u176 176),(R Z7550 u116 116),(R (R (R (R Z2479 u16 16) u44 44) u64 64) u176 176),(R (R (R (R Z2479 u16 16) u44 44) u64 64) u176 176)⟩,Z4383⟩,⟨⟨(R u1 Z402 1),Z5470,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1741,(R (R Z6846 u28 28) u116 116),Z1741,Z1741⟩,⟨Z2735,(R Z7846 u116 116),Z2735,Z2735⟩,(R Z4819 u76 76)⟩,⟨⟨(R Z700 u110 110),Z5586,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1937,(R Z6995 u28 28),Z1937,Z1937⟩,(R u57 Z3029 57),Z4925⟩,⟨⟨Z1032,Z5681,Z1032,Z1032⟩,⟨(R Z2186 u122 122),(R Z7251 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3489,Z5034⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5300,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5838,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2541 121),(R Z7723 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4507⟩,⟨⟨(R u26 Z456 26),Z5495,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1762,(R Z6872 u116 116),Z1762,Z1762⟩,Z2828,(R Z4839 u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5605 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1987 7),Z7063,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),Z4962⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5697,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u107 Z2238 107),(R Z7357 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3613,Z5050⟩⟩,⟨⟨⟨Z141,Z5430,Z141,Z141⟩,⟨Z1566,Z5860,Z1566,Z1566⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z7759 u28 28) u44 44),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,(R Z4746 u76 76)⟩,⟨⟨(R u107 (R u79 Z532 79) 107),(R Z5514 u96 96),(R u107 (R u79 Z532 79) 107),(R u107 (R u79 Z532 79) 107)⟩,⟨Z1828,Z6893,Z1828,Z1828⟩,Z2884,(R Z4860 u76 76)⟩,⟨⟨Z897,(R Z5631 u96 96),Z897,Z897⟩,⟨Z2053,Z7102,Z2053,Z2053⟩,(R (R Z3261 u125 125) u128 128),(R Z4984 u96 96)⟩,⟨⟨(R u7 Z1146 7),Z5736,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2306,(R (R Z7421 u16 16) u116 116),Z2306,Z2306⟩,Z3823,Z5220⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5450,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u65 Z1695 65),(R Z6764 u16 16),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2662 u116 116),Z7803,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4800 u76 76) u96 96)⟩,⟨⟨(R u79 Z638 79),Z5540,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1871,(R Z6934 u16 16),Z1871,Z1871⟩,(R u57 Z2941 57),(R Z4887 u76 76)⟩,⟨⟨Z958,Z5655,Z958,Z958⟩,⟨(R u121 Z2117 121),Z7147,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3382,Z5008⟩,⟨⟨(R u57 (R u26 Z1245 26) 57),Z5772,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2415,(R Z7463 u16 16),Z2415,Z2415⟩,Z4211,Z5250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5276,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1390,Z5822,Z1390,Z1390⟩,⟨Z2489,(R Z7603 u116 116),Z2489,Z2489⟩,Z4415⟩,⟨⟨(R u65 Z422 65),Z5482,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1749,(R Z6854 u116 116),Z1749,Z1749⟩,Z2757,(R Z4824 u76 76)⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5591 u96 96),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7005 u44 44),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u121 Z3046 121),Z4931⟩,⟨⟨Z1058,Z5685,Z1058,Z1058⟩,⟨(R u107 Z2220 107),Z7273,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3500,Z5038⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5308,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 Z1481 94),Z5846,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u121 Z2548 121),(R Z7735 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4691⟩,⟨⟨Z462,Z5499,Z462,Z462⟩,⟨Z1788,Z6877,Z1788,Z1788⟩,Z2848,(R Z4844 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5611 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1996 7),(R Z7075 u16 16),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z4966 u96 96)⟩,⟨⟨Z1103,Z5701,Z1103,Z1103⟩,⟨(R u107 Z2269 107),Z7372,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3649,Z5055⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5436 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u79 Z1595 79),Z5866,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2613,(R (R (R Z7764 u28 28) u44 44) u116 116),Z2613,Z2613⟩,(R Z4750 u76 76)⟩,⟨⟨(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),(R Z5519 u96 96),(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1837,(R Z6897 u44 44),Z1837,Z1837⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z4864 u76 76)⟩,⟨⟨Z909,(R Z5637 u96 96),Z909,Z909⟩,⟨Z2073,Z7113,Z2073,Z2073⟩,Z3321,Z4991⟩,⟨⟨Z1184,Z5746,Z1184,Z1184⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z7445 u16 16) u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3866,Z5228⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5454,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u65 Z1703 65),(R (R Z6783 u16 16) u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2667,(R Z7815 u116 116),Z2667,Z2667⟩,(R Z4805 u76 76)⟩,⟨⟨Z652,Z5563,Z652,Z652⟩,⟨Z1903,(R Z6940 u16 16),Z1903,Z1903⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z4891 u76 76)⟩,⟨⟨(R u84 Z1001 84),Z5660,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7163 u44 44),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3388,Z5013⟩,⟨⟨(R u121 Z1277 121),Z5776,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2430,(R (R Z7481 u16 16) u116 116),Z2430,Z2430⟩,Z4251,Z5255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5289,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1429 84),Z5827,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7641 u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,(R Z4443 u96 96)⟩,⟨⟨(R u65 Z430 65),Z5486,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1754,Z6858,Z1754,Z1754⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4830 u76 76) u96 96)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5595 u96 96),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1963,(R Z7031 u44 44),Z1963,Z1963⟩,(R u121 (R u107 Z3056 107) 121),(R Z4953 u96 96)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z5689,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u107 Z2225 107),(R Z7299 u16 16),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3506,Z5042⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5419,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5851,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2560,(R Z7741 u28 28),Z2560,Z2560⟩,(R Z4736 u76 76)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5503,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u107 Z1805 107),Z6885,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2856,(R Z4848 u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z5615 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2035,(R (R Z7080 u16 16) u116 116),Z2035,Z2035⟩,Z3231,Z4972⟩,⟨⟨(R Z1125 u118 118),Z5705,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u107 Z2274 107),Z7391,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3689,Z5211⟩⟩,⟨⟨⟨Z247,(R Z5440 u96 96),Z247,Z247⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z5871,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2632,Z7777,Z2632,Z2632⟩,(R Z4773 u76 76)⟩,⟨⟨Z618,Z5524,Z618,Z618⟩,⟨Z1849,Z6919,Z1849,Z1849⟩,Z2914,(R Z4876 u76 76)⟩,⟨⟨(R Z938 u20 20),(R Z5645 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z7126 u116 116),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z3326,Z4996⟩,⟨⟨Z1202,Z5752,Z1202,Z1202⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R (R Z7449 u16 16) u28 28) u44 44),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z4055,(R Z5237 u96 96)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5461,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1718,(R (R Z6789 u16 16) u44 44),Z1718,Z1718⟩,⟨Z2672,(R (R Z7828 u44 44) u116 116),Z2672,Z2672⟩,(R Z4809 u76 76)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5572,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6964,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u121 Z2961 121),(R Z4896 u76 76)⟩,⟨⟨(R u84 Z1010 84),Z5665,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z7167 u44 44),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,Z3425,Z5017⟩,⟨⟨(R u26 Z1296 26),Z5780,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u79 Z2437 79),(R Z7499 u116 116),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z4323,Z5260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5267,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1341,Z5786,Z1341,Z1341⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R Z7527 u28 28) u44 44),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,Z4367⟩,⟨⟨Z387,Z5467,Z387,Z387⟩,⟨Z1730,(R Z6841 u28 28),Z1730,Z1730⟩,⟨Z2683,(R Z7839 u44 44),Z2683,Z2683⟩,(R Z4814 u76 76)⟩,⟨⟨(R u94 Z686 94),Z5580,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1925,Z6987,Z1925,Z1925⟩,(R u57 Z3019 57),(R Z4902 u76 76)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5670,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2177,(R (R Z7198 u16 16) u44 44),Z2177,Z2177⟩,Z3443,Z5030⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5296,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5835,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2518 57),(R Z7684 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4501⟩,⟨⟨(R u26 Z450 26),Z5492,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1759,Z6866,Z1759,Z1759⟩,Z2825,(R (R Z4836 u76 76) u96 96)⟩,⟨⟨Z811,(R Z5601 u96 96),Z811,Z811⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7038 u16 16),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3071,Z4959⟩,⟨⟨Z1079,Z5694,Z1079,Z1079⟩,⟨(R u107 Z2235 107),Z7348,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3547,Z5047⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5426,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1557,Z5857,Z1557,Z1557⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z7752 u28 28) u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4743 u76 76)⟩,⟨⟨(R (R Z515 u15 15) u43 43),(R Z5509 u96 96),(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1822,Z6890,Z1822,Z1822⟩,(R (R Z2876 u87 87) u103 103),(R Z4856 u76 76)⟩,⟨⟨(R u26 Z884 26),(R Z5628 u96 96),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z2045,Z7088,Z2045,Z2045⟩,(R (R Z3258 u125 125) u128 128),(R Z4979 u96 96)⟩,⟨⟨(R u7 Z1141 7),Z5715,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2285,(R (R Z7407 u16 16) u44 44),Z2285,Z2285⟩,Z3799,Z5217⟩⟩,⟨⟨⟨Z292,Z5447,Z292,Z292⟩,⟨(R u65 Z1689 65),(R Z6749 u16 16),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,(R Z7796 u116 116),Z2659,Z2659⟩,(R Z4782 u76 76)⟩,⟨⟨Z631,Z5529,Z631,Z631⟩,⟨(R Z1865 u116 116),Z6929,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z4884 u76 76)⟩,⟨⟨(R u84 Z945 84),(R Z5651 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u57 Z2100 57),Z7140,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3373,Z5005⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),Z5769,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2403,(R Z7458 u16 16),Z2403,Z2403⟩,Z4115,(R Z5245 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5272,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1384,Z5818,Z1384,Z1384⟩,⟨(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176),(R Z7591 u28 28),(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176)⟩,Z4399⟩,⟨⟨(R u65 Z415 65),Z5471,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1743,Z6848,Z1743,Z1743⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7850 u44 44),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4820 u76 76)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5587 u96 96),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z6997 u28 28) u44 44),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u57 Z3031 57),Z4926⟩,⟨⟨Z1041,Z5682,Z1041,Z1041⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7252 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3491,Z5035⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5301,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 Z1474 94),Z5840,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u121 Z2542 121),(R (R Z7728 u44 44) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4645⟩,⟨⟨(R u26 Z457 26),Z5496,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨Z1764,(R Z6874 u44 44),Z1764,Z1764⟩,Z2830,(R Z4841 u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5606 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),(R Z7064 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),Z4963⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5698,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u107 Z2239 107),(R (R Z7358 u28 28) u44 44),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3642,Z5052⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5431 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1579 u15 15),Z5861,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7760 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,(R Z4747 u76 76)⟩,⟨⟨(R u107 Z535 107),(R Z5515 u96 96),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1830,Z6894,Z1830,Z1830⟩,Z2885,(R Z4861 u76 76)⟩,⟨⟨(R u84 Z902 84),(R Z5632 u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2067,(R Z7103 u44 44),Z2067,Z2067⟩,(R Z3263 u125 125),(R Z4985 u96 96)⟩,⟨⟨(R u7 Z1148 7),Z5737,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2310,(R (R Z7430 u16 16) u44 44),Z2310,Z2310⟩,Z3824,Z5221⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5451,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u65 Z1698 65),Z6771,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2663 u116 116),(R Z7806 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4801 u76 76)⟩,⟨⟨(R u79 Z641 79),Z5544,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1874,(R Z6935 u16 16),Z1874,Z1874⟩,(R u57 Z2945 57),(R Z4888 u76 76)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5657,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u121 Z2119 121),Z7153,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3384,Z5009⟩,⟨⟨(R u57 Z1248 57),Z5773,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2424 u15 15) u43 43),(R (R Z7466 u16 16) u116 116),(R (R Z2424 u15 15) u43 43),(R (R Z2424 u15 15) u43 43)⟩,Z4223,Z5251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5286,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1391,Z5823,Z1391,Z1391⟩,⟨Z2498,Z7615,Z2498,Z2498⟩,Z4419⟩,⟨⟨(R u65 Z424 65),Z5483,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1750,Z6855,Z1750,Z1750⟩,Z2758,(R Z4825 u76 76)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5592 u96 96),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1951,Z7006,Z1951,Z1951⟩,(R u121 (R u107 Z3047 107) 121),Z4933⟩,⟨⟨Z1067,Z5686,Z1067,Z1067⟩,⟨(R u107 Z2222 107),(R Z7289 u44 44),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3501,Z5039⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5309,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1499 u125 125),Z5848,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2550 121),(R (R Z7737 u28 28) u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4705⟩,⟨⟨Z473,Z5500,Z473,Z473⟩,⟨(R Z1790 u43 43),(R (R Z6879 u44 44) u116 116),(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2850,(R Z4845 u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5612 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1997 7),(R Z7076 u16 16),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3120 u122 122) u128 128),Z4967⟩,⟨⟨(R u94 Z1110 94),Z5702,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u107 Z2270 107),(R Z7375 u116 116),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3651,Z5056⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5437 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u79 Z1598 79),Z5867,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2619,Z7769,Z2619,Z2619⟩,(R Z4769 u76 76)⟩,⟨⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R Z5520 u96 96),(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1845,Z6898,Z1845,Z1845⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z4865 u76 76)⟩,⟨⟨(R Z915 u90 90),(R Z5640 u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2077 u103 103),(R Z7114 u44 44),(R Z2077 u103 103),(R Z2077 u103 103)⟩,Z3322,Z4992⟩,⟨⟨Z1196,Z5748,Z1196,Z1196⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z7446 u16 16) u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3868,Z5233⟩⟩,⟨⟨⟨(R u7 Z310 7),Z5458,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u65 Z1704 65),(R Z6785 u16 16),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,(R Z7823 u44 44),Z2668,Z2668⟩,(R Z4806 u76 76)⟩,⟨⟨Z657,Z5564,Z657,Z657⟩,⟨Z1905,(R (R Z6944 u16 16) u116 116),Z1905,Z1905⟩,(R u121 Z2955 121),(R Z4892 u76 76)⟩,⟨⟨(R u84 Z1004 84),Z5661,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u121 Z2126 121),Z7164,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3390,Z5014⟩,⟨⟨(R u121 Z1279 121),Z5777,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u79 Z2431 79),(R (R (R Z7484 u16 16) u44 44) u116 116),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z4315,Z5256⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5290,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5829,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z7648 u28 28) u44 44),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,(R Z4459 u96 96)⟩,⟨⟨(R u65 Z431 65),Z5487,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1755,Z6860,Z1755,Z1755⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4831 u76 76) u96 96)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5596 u96 96),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7033 u44 44),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u121 Z3057 121),Z4954⟩,⟨⟨(R Z1074 u69 69),Z5690,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u107 Z2226 107),(R Z7300 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3521,Z5043⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5421,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u94 (R Z1547 u90 90) 94) u96 96),Z5852,(R (R u94 (R Z1547 u90 90) 94) u96 96),(R (R u94 (R Z1547 u90 90) 94) u96 96)⟩,⟨Z2576,(R Z7743 u28 28),Z2576,Z2576⟩,(R Z4737 u76 76)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5504,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6886 u16 16),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,Z2862,(R Z4849 u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5616 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2038,Z7083,Z2038,Z2038⟩,(R (R (R Z3232 u61 61) u64 64) u191 191),Z4974⟩,⟨⟨(R u7 Z1132 7),Z5706,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2276 107),(R Z7392 u44 44),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3754,Z5212⟩⟩,⟨⟨⟨Z262,(R Z5441 u96 96),Z262,Z262⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z5872,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2651,(R Z7780 u116 116),Z2651,Z2651⟩,(R Z4774 u76 76)⟩,⟨⟨(R Z620 u15 15),Z5525,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1853,Z6920,Z1853,Z1853⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z4880 u76 76)⟩,⟨⟨(R Z940 u20 20),(R Z5646 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z7128 u28 28),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z3351,Z4997⟩,⟨⟨(R Z1205 u20 20),Z5761,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R (R Z7451 u16 16) u28 28) u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z4063,(R Z5239 u96 96)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5462,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1723,(R (R Z6791 u16 16) u116 116),Z1723,Z1723⟩,⟨Z2674,(R Z7830 u116 116),Z2674,Z2674⟩,(R Z4810 u76 76)⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),Z5574,(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z6969 u116 116),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R u121 Z2962 121),(R Z4897 u76 76)⟩,⟨⟨(R u84 Z1013 84),Z5666,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R Z7169 u44 44),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,Z3427,Z5018⟩,⟨⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z5781,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2439 107),(R Z7510 u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z4329,Z5262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5269,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1358,Z5787,Z1358,Z1358⟩,⟨(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176),Z7531,(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176)⟩,(R Z4371 u96 96)⟩,⟨⟨(R u1 Z389 1),Z5468,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1731,(R Z6843 u28 28),Z1731,Z1731⟩,⟨(R Z2689 u20 20),(R (R Z7844 u44 44) u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R Z4816 u76 76)⟩,⟨⟨(R u94 Z690 94),Z5582,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1928,Z6989,Z1928,Z1928⟩,(R u57 Z3020 57),(R Z4903 u76 76)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5671,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z7200 u16 16) u116 116),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3445,Z5032⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5297,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5836,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2535 121),(R Z7696 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4503⟩,⟨⟨(R u26 Z452 26),Z5493,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1760,(R Z6867 u116 116),Z1760,Z1760⟩,Z2826,(R (R Z4837 u76 76) u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z5602 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1984 7),Z7048,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),Z4960⟩,⟨⟨Z1082,Z5695,Z1082,Z1082⟩,⟨(R u107 Z2236 107),Z7350,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3609,Z5048⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5428,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1560,Z5858,Z1560,Z1560⟩,⟨Z2596,(R Z7754 u28 28),Z2596,Z2596⟩,(R Z4744 u76 76)⟩,⟨⟨(R Z517 u43 43),(R Z5511 u96 96),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1824,(R Z6891 u28 28),Z1824,Z1824⟩,(R (R Z2877 u87 87) u103 103),(R Z4857 u76 76)⟩,⟨⟨(R Z887 u20 20),(R Z5629 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2047,Z7090,Z2047,Z2047⟩,(R (R Z3259 u125 125) u128 128),(R Z4981 u96 96)⟩,⟨⟨(R u7 Z1143 7),Z5716,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2294 u76 76),(R Z7416 u16 16),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3800,Z5218⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5448,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u65 Z1692 65),Z6759,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2660 u116 116),Z7798,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4783 u76 76)⟩,⟨⟨Z632,Z5530,Z632,Z632⟩,⟨(R Z1867 u116 116),(R Z6930 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u57 Z2939 57),(R Z4885 u76 76)⟩,⟨⟨(R u84 Z947 84),(R Z5652 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7141 u44 44),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3375,Z5006⟩,⟨⟨(R u57 (R u26 Z1242 26) 57),Z5770,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2404,(R Z7461 u16 16),Z2404,Z2404⟩,Z4195,Z5247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5273,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1388,Z5820,Z1388,Z1388⟩,⟨Z2485,(R (R Z7593 u28 28) u44 44),Z2485,Z2485⟩,Z4403⟩,⟨⟨(R u65 Z418 65),Z5472,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1744,Z6849,Z1744,Z1744⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7851 u44 44) u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4821 u76 76)⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5588 u96 96),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7003,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u57 Z3033 57),Z4927⟩,⟨⟨Z1046,Z5683,Z1046,Z1046⟩,⟨(R u107 Z2216 107),(R (R Z7253 u28 28) u44 44),(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3495,Z5036⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5305,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 Z1476 94),Z5841,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u121 Z2544 121),(R Z7729 u44 44),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4647⟩,⟨⟨(R u26 Z459 26),Z5497,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1771,Z6875,Z1771,Z1771⟩,Z2836,(R Z4842 u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z5609 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1992 7),(R (R Z7072 u16 16) u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3107,Z4964⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5699,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u107 Z2240 107),Z7364,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3644,Z5053⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5433 u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u79 Z1591 79),Z5862,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z7761 u28 28) u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R Z4748 u76 76)⟩,⟨⟨(R u107 (R u79 Z538 79) 107),(R Z5516 u96 96),(R u107 (R u79 Z538 79) 107),(R u107 (R u79 Z538 79) 107)⟩,⟨Z1831,Z6895,Z1831,Z1831⟩,Z2888,(R Z4862 u76 76)⟩,⟨⟨(R u84 Z903 84),(R Z5635 u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2068,(R Z7105 u116 116),Z2068,Z2068⟩,Z3318,(R Z4989 u96 96)⟩,⟨⟨(R u7 Z1149 7),Z5740,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7440 u16 16) u44 44),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3825,Z5223⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5452,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u65 Z1700 65),Z6774,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2664 u116 116),Z7809,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4802 u76 76)⟩,⟨⟨Z644,Z5549,Z644,Z644⟩,⟨Z1879,(R Z6938 u16 16),Z1879,Z1879⟩,(R u57 Z2946 57),(R Z4889 u76 76)⟩,⟨⟨(R u84 Z997 84),Z5658,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7158,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3385,Z5010⟩,⟨⟨(R u121 Z1274 121),Z5774,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2427 u15 15) u43 43),(R Z7469 u16 16),(R (R Z2427 u15 15) u43 43),(R (R Z2427 u15 15) u43 43)⟩,Z4231,Z5252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5287,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1392,Z5825,Z1392,Z1392⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z7630 u116 116),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,(R Z4427 u96 96)⟩,⟨⟨(R u65 Z427 65),Z5484,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1752,Z6856,Z1752,Z1752⟩,Z2761,(R (R Z4826 u76 76) u96 96)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5593 u96 96),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1954,(R Z7020 u116 116),Z1954,Z1954⟩,(R u121 Z3048 121),Z4935⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5687,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u107 Z2223 107),(R Z7295 u16 16),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3503,Z5040⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5310,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5849,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u121 Z2551 121),(R Z7738 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4727⟩,⟨⟨Z484,Z5501,Z484,Z484⟩,⟨(R Z1791 u43 43),(R Z6881 u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2852,(R Z4846 u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5613 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2030,(R Z7077 u16 16),Z2030,Z2030⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),Z4969⟩,⟨⟨Z1114,Z5703,Z1114,Z1114⟩,⟨(R u107 Z2271 107),Z7389,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3663,(R Z5209 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5438 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5868,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2620,(R Z7772 u44 44),Z2620,Z2620⟩,(R (R Z4771 u76 76) u96 96)⟩,⟨⟨Z599,Z5521,Z599,Z599⟩,⟨Z1846,(R Z6899 u116 116),Z1846,Z1846⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z4866 u76 76)⟩,⟨⟨Z917,(R Z5641 u96 96),Z917,Z917⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z7118 u28 28),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3323,Z4994⟩,⟨⟨Z1197,Z5750,Z1197,Z1197⟩,⟨Z2339,(R (R Z7447 u16 16) u28 28),Z2339,Z2339⟩,(R Z4043 u76 76),(R Z5235 u96 96)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5459,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1712,(R Z6786 u16 16),Z1712,Z1712⟩,⟨Z2669,Z7824,Z2669,Z2669⟩,(R Z4807 u76 76)⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z5566,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1914,(R Z6945 u16 16),Z1914,Z1914⟩,(R u121 Z2956 121),(R Z4893 u76 76)⟩,⟨⟨(R u84 Z1007 84),Z5662,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u121 Z2128 121),(R Z7165 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3417,Z5015⟩,⟨⟨(R u121 Z1280 121),Z5778,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2433 107),(R (R Z7488 u16 16) u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,(R Z4319 u96 96),Z5257⟩⟩⟩,⟨⟨⟨⟨Z35,Z5291,Z35,Z35⟩,⟨Z1447,Z5831,Z1447,Z1447⟩,⟨Z2507,(R Z7656 u44 44),Z2507,Z2507⟩,(R Z4467 u96 96)⟩,⟨⟨Z436,Z5488,Z436,Z436⟩,⟨Z1756,(R Z6861 u116 116),Z1756,Z1756⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4832 u76 76) u96 96)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5597 u96 96),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R Z1973 u118 118),(R Z7034 u116 116),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 (R u107 Z3058 107) 121),Z4955⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z5691,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u107 Z2232 107),(R Z7301 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3524,Z5044⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5423,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1553,Z5854,Z1553,Z1553⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z7746 u28 28) u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R (R Z4738 u76 76) u96 96)⟩,⟨⟨(R Z491 u90 90),Z5506,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1818,Z6887,Z1818,Z1818⟩,(R Z2872 u103 103),(R Z4852 u76 76)⟩,⟨⟨Z859,(R Z5625 u96 96),Z859,Z859⟩,⟨Z2041,Z7084,Z2041,Z2041⟩,(R (R (R Z3233 u61 61) u64 64) u191 191),Z4976⟩,⟨⟨(R u7 Z1135 7),Z5707,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2279,(R Z7394 u44 44),Z2279,Z2279⟩,Z3756,Z5214⟩⟩,⟨⟨⟨Z267,Z5443,Z267,Z267⟩,⟨Z1659,Z6713,Z1659,Z1659⟩,⟨Z2655,Z7781,Z2655,Z2655⟩,(R Z4776 u76 76)⟩,⟨⟨(R Z625 u15 15),Z5526,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1855,Z6921,Z1855,Z1855⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z4881 u76 76)⟩,⟨⟨(R Z941 u20 20),(R Z5647 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2083,(R Z7130 u28 28),Z2083,Z2083⟩,Z3353,Z4999⟩,⟨⟨(R u84 Z1221 84),Z5766,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7454 u16 16),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z4099,(R Z5240 u96 96)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5463,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1724,Z6813,Z1724,Z1724⟩,⟨Z2677,Z7831,Z2677,Z2677⟩,(R Z4811 u76 76)⟩,⟨⟨Z680,Z5575,Z680,Z680⟩,⟨(R Z1922 u69 69),(R Z6972 u28 28),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u121 Z2963 121),(R Z4899 u76 76)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5667,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7173 u16 16),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3428,Z5019⟩,⟨⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z5782,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 (R u79 Z2440 79) 107),(R Z7520 u116 116),(R u107 (R u79 Z2440 79) 107),(R u107 (R u79 Z2440 79) 107)⟩,Z4345,Z5263⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23348 ok23348)
