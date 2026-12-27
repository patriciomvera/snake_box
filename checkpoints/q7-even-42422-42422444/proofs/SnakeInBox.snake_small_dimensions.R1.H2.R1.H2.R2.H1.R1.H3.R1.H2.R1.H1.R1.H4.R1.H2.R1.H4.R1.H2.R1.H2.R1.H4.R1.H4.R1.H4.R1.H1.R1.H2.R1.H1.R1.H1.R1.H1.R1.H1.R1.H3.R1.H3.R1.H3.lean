import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s10303 : Store4 := (node (node (node (node (node (lf 1161964990027153412) (lf 1826911) (lf 119861129461846) (lf 1161964990027153412)) (node (lf 1318945) (lf 15168323762) (lf 1318945) (lf 1318945)) (node (lf 4094074931) (lf 3441009) (lf 4094074931) (lf 4094074931)) (node (lf 42336231399437) (lf 98967321215016) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 113261375897744) (lf 876643) (lf 136354877866086) (lf 113261375897744)) (node (lf 99517145063557) (lf 25502367804) (lf 99517145063557) (lf 99517145063557)) (node (lf 32439015923739) (lf 3473789) (lf 32439015923739) (lf 32439015923739)) (node (lf 5839167571) (lf 123156845821996) (lf 5839167571) (lf 5839167571))) (node (node (lf 117110136283283) (lf 66528037642343) (lf 8191264192615101841456) (lf 117110136283283)) (node (lf 11068316686594672508964) (lf 3408193) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 4094009373) (lf 119859653066816) (lf 4094009373) (lf 4094009373)) (node (lf 1761367) (lf 112162668904506) (lf 1761367) (lf 1761367))) (node (node (lf 10478020867438799912972) (lf 1974479) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 106114751783081) (lf 3408225) (lf 106114751783081) (lf 106114751783081)) (node (lf 1613893) (lf 128657893703776) (lf 1613893) (lf 1613893)) (node (lf 12765696389844703002698) (lf 136352327729216) (lf 12765696389844703002698) (lf 12765696389844703002698)))) (node (node (node (lf 106663500726404) (lf 15101321431) (lf 136353804124246) (lf 106663500726404)) (node (lf 123708011454609) (lf 7986798679) (lf 123708011454609) (lf 123708011454609)) (node (lf 99517749035156) (lf 3391859) (lf 99517749035156) (lf 99517749035156)) (node (lf 6376005711) (lf 117659019165736) (lf 6376005711) (lf 6376005711))) (node (node (lf 10805715081) (lf 1053968771877191842) (lf 9150666053121420951658) (lf 10805715081)) (node (lf 26940786663461) (lf 3416479) (lf 26940786663461) (lf 26940786663461)) (node (lf 104466155454618) (lf 1277980) (lf 104466155454618) (lf 104466155454618)) (node (lf 14430150867) (lf 136350985551916) (lf 14430150867) (lf 14430150867))) (node (node (lf 10604437650) (lf 136905372803303) (lf 8560226106682844512324) (lf 10604437650)) (node (lf 96768634470564) (lf 3342663) (lf 96768634470564) (lf 96768634470564)) (node (lf 12953575599) (lf 1785946) (lf 12953575599) (lf 12953575599)) (node (lf 972895731106496662) (lf 123157785346106) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 10537361549) (lf 202317723664464) (lf 10537361549) (lf 10537361549)) (node (lf 106114751766673) (lf 3424613) (lf 106114751766673) (lf 106114751766673)) (node (lf 116561924366530) (lf 102265050841116) (lf 116561924366530) (lf 116561924366530)) (node (lf 999919527894007962) (lf 123158993305676) (lf 999919527894007962) (lf 999919527894007962)))) (node (node (node (lf 9664798852) (lf 53332690018385) (lf 131956025983066) (lf 9664798852)) (node (lf 12013838499) (lf 1693419988264484952) (lf 12013838499) (lf 12013838499)) (node (lf 991285) (lf 3424633) (lf 991285) (lf 991285)) (node (lf 1695947) (lf 131952670539816) (lf 1695947) (lf 1695947))) (node (node (lf 10403094675) (lf 195720049623076) (lf 8560226081394077073430) (lf 10403094675)) (node (lf 1400875) (lf 3195157) (lf 1400875) (lf 1400875)) (node (lf 4094124085) (lf 1474612) (lf 4094124085) (lf 4094124085)) (node (lf 46734814781461) (lf 116560312827956) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 120409073885339) (lf 136355080093864) (lf 120409073885339) (lf 120409073885339)) (node (lf 1450159) (lf 3424597) (lf 1450159) (lf 1450159)) (node (lf 12953567408) (lf 1966192) (lf 12953567408) (lf 12953567408)) (node (lf 66526426882133) (lf 136351925076026) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 6375596055) (lf 974947) (lf 6375596055) (lf 6375596055)) (node (lf 132504104607889) (lf 3424615) (lf 132504104607889) (lf 132504104607889)) (node (lf 126457663250626) (lf 117658213859356) (lf 126457663250626) (lf 126457663250626)) (node (lf 1794205) (lf 136353133035596) (lf 1794205) (lf 1794205)))) (node (node (node (lf 1302673) (lf 123710025179345) (lf 131956428636256) (lf 1302673)) (node (lf 1351717) (lf 16712007896) (lf 1351717) (lf 1351717)) (node (lf 8120705077) (lf 3375485) (lf 8120705077) (lf 8120705077)) (node (lf 1080987069898670284) (lf 105564659515436) (lf 1080987069898670284) (lf 1080987069898670284))) (node (node (lf 1220629) (lf 1908841) (lf 8560226083593100328986) (lf 1220629)) (node (lf 1053937981860438178) (lf 3522861) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 4362575917) (lf 1523770) (lf 4362575917) (lf 4362575917)) (node (lf 1531272257522401300) (lf 128654940913716) (lf 1531272257522401300) (lf 1531272257522401300))) (node (node (lf 981886983952629915) (lf 15772246187) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1450033) (lf 3440987) (lf 1450033) (lf 1450033)) (node (lf 4765294659) (lf 117661971955796) (lf 4765294659) (lf 4765294659)) (node (lf 136904298930389) (lf 123158187999296) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 10671579287) (lf 679987) (lf 10671579287) (lf 10671579287)) (node (lf 12550840499) (lf 3457387) (lf 12550840499) (lf 12550840499)) (node (lf 981897982156300482) (lf 128653330300956) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1745101) (lf 126458065109076) (lf 1745101) (lf 1745101))))) (node (node (node (node (lf 1597573) (lf 53332690034775) (lf 123159664394326) (lf 1597573)) (node (lf 53330676293661) (lf 8121147495) (lf 53330676293661) (lf 53330676293661)) (node (lf 3557072917) (lf 3457393) (lf 3557072917) (lf 3557072917)) (node (lf 1495239061920104460) (lf 105564391079976) (lf 1495239061920104460) (lf 1495239061920104460))) (node (node (lf 2214731789) (lf 7181492323) (lf 131957099724906) (lf 2214731789)) (node (lf 99517413499013) (lf 1827007) (lf 99517413499013) (lf 99517413499013)) (node (lf 94905178124558541550665770) (lf 3506557) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6107603027) (lf 126455380754476) (lf 6107603027) (lf 6107603027))) (node (node (lf 99516339626117) (lf 8121098345) (lf 8560172060188781084734) (lf 99516339626117)) (node (lf 97318390292645) (lf 3522881) (lf 97318390292645) (lf 97318390292645)) (node (lf 1564735) (lf 1671244) (lf 1564735) (lf 1564735)) (node (lf 52232775721031) (lf 116560715481146) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 88521223397525) (lf 1974447) (lf 88521223397525) (lf 88521223397525)) (node (lf 132504104607919) (lf 3514795) (lf 132504104607919) (lf 132504104607919)) (node (lf 5167947843) (lf 92369446043676) (lf 5167947843) (lf 5167947843)) (node (lf 12765696389844703002650) (lf 116561923440716) (lf 12765696389844703002650) (lf 12765696389844703002650)))) (node (node (node (lf 2483134469) (lf 14967070935) (lf 123159932829786) (lf 2483134469)) (node (lf 1008894837821505680) (lf 974951) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12148048020) (lf 3424627) (lf 12148048020) (lf 12148048020)) (node (lf 6375989319) (lf 119858042454056) (lf 6375989319) (lf 6375989319))) (node (node (lf 11879456905) (lf 195720049868868) (lf 8560226075896518934540) (lf 11879456905)) (node (lf 1044931881915957412) (lf 3482023) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 104466155389082) (lf 1376296) (lf 104466155389082) (lf 104466155389082)) (node (lf 14698602707) (lf 102266661453876) (lf 14698602707) (lf 14698602707))) (node (node (lf 1269787) (lf 136905372803241) (lf 8560289157077627813956) (lf 1269787)) (node (lf 96768634470540) (lf 3490125) (lf 96768634470540) (lf 96768634470540)) (node (lf 12953575583) (lf 1835104) (lf 12953575583) (lf 12953575583)) (node (lf 999917328870719638) (lf 126456320278586) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 10805813389) (lf 1657386792259289136) (lf 10805813389) (lf 10805813389)) (node (lf 132504104607917) (lf 3457381) (lf 132504104607917) (lf 132504104607917)) (node (lf 116561924366468) (lf 105563585773596) (lf 116561924366468) (lf 116561924366468)) (node (lf 1843419) (lf 126457528238156) (lf 1843419) (lf 1843419)))) (node (node (node (lf 1155085) (lf 1585320401457315872) (lf 136354072559706) (lf 1155085)) (node (lf 15235063971) (lf 16712007896) (lf 15235063971) (lf 15235063971)) (node (lf 532521) (lf 3449251) (lf 532521) (lf 532521)) (node (lf 1695943) (lf 136350717116456) (lf 1695943) (lf 1695943))) (node (node (lf 10403111059) (lf 13208400238713586335814) (lf 8560172040397571784730) (lf 10403111059)) (node (lf 58827831877675) (lf 3326231) (lf 58827831877675) (lf 58827831877675)) (node (lf 4094124077) (lf 112162266251316) (lf 4094124077) (lf 4094124077)) (node (lf 1531272257522516036) (lf 119858847760436) (lf 1531272257522516036) (lf 1531272257522516036))) (node (node (lf 120409073901723) (lf 1630370142498865226) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819226795) (lf 3473749) (lf 12819226795) (lf 12819226795)) (node (lf 12953567392) (lf 2031736) (lf 12953567392) (lf 12953567392)) (node (lf 66526963769431) (lf 112163071557696) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 6375858207) (lf 974931) (lf 6375858207) (lf 6375858207)) (node (lf 1466419) (lf 3359083) (lf 1466419) (lf 1466419)) (node (lf 1663051) (lf 119857237147676) (lf 1663051) (lf 1663051)) (node (lf 1843413) (lf 117661971955796) (lf 1843413) (lf 1843413)))) (node (node (node (lf 1433745) (lf 15101272225) (lf 136354475212896) (lf 1433745)) (node (lf 3557138469) (lf 1007723) (lf 3557138469) (lf 3557138469)) (node (lf 33539064487963) (lf 3391869) (lf 33539064487963) (lf 33539064487963)) (node (lf 1008921229322190992) (lf 112161729380396) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 46732801187861) (lf 7584161895) (lf 8560226086891635212320) (lf 46732801187861)) (node (lf 1053944579064422562) (lf 3211569) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 4362575901) (lf 1572928) (lf 4362575901) (lf 4362575901)) (node (lf 119311307530389) (lf 131953475846196) (lf 119311307530389) (lf 119311307530389))) (node (node (lf 981886983818403986) (lf 129207784521898) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 62126769446957) (lf 3473755) (lf 62126769446957) (lf 62126769446957)) (node (lf 13624729795) (lf 131955623329876) (lf 13624729795) (lf 13624729795)) (node (lf 123159866687700) (lf 126456722931776) (lf 123159866687700) (lf 123159866687700))) (node (node (lf 12819095707) (lf 13651140118577370775602) (lf 12819095707) (lf 12819095707)) (node (lf 12148170915) (lf 3506539) (lf 12148170915) (lf 12148170915)) (node (lf 1053955576194228418) (lf 131951865233436) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1745053) (lf 128657088397396) (lf 1745053) (lf 1745053))))) (node (node (node (node (lf 1335443) (lf 12913153249393488019486) (lf 126458199326806) (lf 1335443)) (node (lf 10625612834976808796176) (lf 8121147479) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12148162724) (lf 3482023) (lf 12148162724) (lf 12148162724)) (node (lf 1495237412451287052) (lf 112161460944936) (lf 1495237412451287052) (lf 1495237412451287052))) (node (node (lf 3288473613) (lf 15772442819) (lf 136355146301546) (lf 3288473613)) (node (lf 6912548903) (lf 1818814) (lf 6912548903) (lf 6912548903)) (node (lf 94905178124558541550665754) (lf 3539325) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6107619411) (lf 128654404042796) (lf 6107619411) (lf 6107619411))) (node (node (lf 117110136283269) (lf 7584161833) (lf 8560199085085080240196) (lf 117110136283269)) (node (lf 95119232770189) (lf 3547567) (lf 95119232770189) (lf 95119232770189)) (node (lf 4362592315) (lf 1736788) (lf 4362592315) (lf 4362592315)) (node (lf 52232775720983) (lf 117660227125306) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 10805813403) (lf 1925351) (lf 10805813403) (lf 10805813403)) (node (lf 106114751766697) (lf 3375461) (lf 106114751766697) (lf 106114751766697)) (node (lf 5704884293) (lf 94568469331996) (lf 5704884293) (lf 5704884293)) (node (lf 12765696389844702937114) (lf 117661435084876) (lf 12765696389844702937114) (lf 12765696389844702937114)))) (node (node (node (lf 10000343173) (lf 14967038111) (lf 126458467762266) (lf 10000343173)) (node (lf 2617548835) (lf 974935) (lf 2617548835) (lf 2617548835)) (node (lf 532533) (lf 3506547) (lf 532533) (lf 532533)) (node (lf 1712335) (lf 126455112319016) (lf 1712335) (lf 1712335))) (node (node (lf 11879587985) (lf 195720049868836) (lf 8560226080294565445652) (lf 11879587985)) (node (lf 1044928033423917192) (lf 3383707) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102816283967642) (lf 1409068) (lf 102816283967642) (lf 102816283967642)) (node (lf 14430134467) (lf 105565196386356) (lf 14430134467) (lf 14430134467))) (node (node (lf 50031738724379) (lf 136355549880550) (lf 8560226109981379395658) (lf 50031738724379)) (node (lf 96768634421388) (lf 3375445) (lf 96768634421388) (lf 96768634421388)) (node (lf 1581121) (lf 1884262) (lf 1581121) (lf 1581121)) (node (lf 1777753) (lf 128655343566906) (lf 1777753) (lf 1777753))) (node (node (lf 10537312397) (lf 132506722107568) (lf 10537312397) (lf 10537312397)) (node (lf 106114751733905) (lf 3506533) (lf 106114751733905) (lf 106114751733905)) (node (lf 1468220762757849154) (lf 112160655638556) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1794261) (lf 128656551526476) (lf 1794261) (lf 1794261)))) (node (node (node (lf 9887652997286160605188) (lf 1585320401054597152) (lf 126458870415456) (lf 9887652997286160605188)) (node (lf 12013887651) (lf 2040040) (lf 12013887651) (lf 12013887651)) (node (lf 991297) (lf 3473785) (lf 991297) (lf 991297)) (node (lf 1827023) (lf 98967589650476) (lf 1827023) (lf 1827023))) (node (node (lf 12013756563) (lf 13208400238713586335782) (lf 8560181047596826542106) (lf 12013756563)) (node (lf 129205167038635) (lf 3522845) (lf 129205167038635) (lf 129205167038635)) (node (lf 4094124061) (lf 119858847760436) (lf 4094124061) (lf 4094124061)) (node (lf 1531272257522515988) (lf 123157382692916) (lf 1531272257522515988) (lf 1531272257522515988))) (node (node (lf 837756402579759250) (lf 1630370142498865194) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1433771) (lf 3490133) (lf 1433771) (lf 1433771)) (node (lf 106115624206496) (lf 119860458373196) (lf 106115624206496) (lf 106115624206496)) (node (lf 66526963769429) (lf 116561118134336) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 10805829787) (lf 1007715) (lf 10805829787) (lf 10805829787)) (node (lf 3959857203) (lf 3391851) (lf 3959857203) (lf 3959857203)) (node (lf 50033081294923) (lf 123155772080156) (lf 50033081294923) (lf 50033081294923)) (node (lf 1843405) (lf 119860995244116) (lf 1843405) (lf 1843405)))) (node (node (node (lf 1695889) (lf 1859683) (lf 128658296356966) (lf 1695889)) (node (lf 99517145063587) (lf 1007707) (lf 99517145063587) (lf 99517145063587)) (node (lf 33539064422427) (lf 3416479) (lf 33539064422427) (lf 33539064422427)) (node (lf 1080987069898653840) (lf 116559775957036) (lf 1080987069898653840) (lf 1080987069898653840))) (node (node (lf 10182836931262867980292) (lf 8121032807) (lf 8560172049193664806954) (lf 10182836931262867980292)) (node (lf 24741897609229) (lf 3359035) (lf 24741897609229) (lf 24741897609229)) (node (lf 4094074925) (lf 112163071557696) (lf 4094074925) (lf 4094074925)) (node (lf 14564368533) (lf 136351522422836) (lf 14564368533) (lf 14564368533))) (node (node (lf 981886983952621714) (lf 1974507) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 91880723694654925561987088) (lf 3277151) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14161633475) (lf 136353669906516) (lf 14161633475) (lf 14161633475)) (node (lf 136354476007636) (lf 128655746220096) (lf 136354476007636) (lf 136354476007636))) (node (node (lf 12819095703) (lf 1859763) (lf 12819095703) (lf 12819095703)) (node (lf 12148170899) (lf 3285391) (lf 12148170899) (lf 12148170899)) (node (lf 1053962173398221003) (lf 136349911810076) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1679517) (lf 131955623329876) (lf 1679517) (lf 1679517))))) (node (node (node (node (lf 1597587) (lf 15101321435) (lf 128657222615126) (lf 1597587)) (node (lf 106113677893777) (lf 991351) (lf 106113677893777) (lf 106113677893777)) (node (lf 12148162708) (lf 3359091) (lf 12148162708) (lf 12148162708)) (node (lf 5436465223) (lf 116559507521576) (lf 5436465223) (lf 5436465223))) (node (node (lf 14026940557) (lf 15772442787) (lf 136355548954736) (lf 14026940557)) (node (lf 126455515504802) (lf 3326211) (lf 126455515504802) (lf 126455515504802)) (node (lf 104466155454634) (lf 3383707) (lf 104466155454634) (lf 104466155454634)) (node (lf 6107586579) (lf 131952938975276) (lf 6107586579) (lf 6107586579))) (node (node (lf 1252047977422446610) (lf 8121032745) (lf 7969930296323065118788) (lf 1252047977422446610)) (node (lf 792728653582860428) (lf 3260743) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12953575611) (lf 1753174) (lf 12953575611) (lf 12953575611)) (node (lf 999917878962176198) (lf 119859250413626) (lf 999917878962176198) (lf 999917878962176198))) (node (node (lf 10537361557) (lf 1925327) (lf 10537361557) (lf 10537361557)) (node (lf 132503030833321) (lf 3391845) (lf 132503030833321) (lf 132503030833321)) (node (lf 5167947781) (lf 98966515908636) (lf 5167947781) (lf 5167947781)) (node (lf 12765696388194831515674) (lf 119860458373196) (lf 12765696388194831515674) (lf 12765696388194831515674)))) (node (node (node (lf 11074117765) (lf 1843297) (lf 128657491050586) (lf 11074117765)) (node (lf 11476967587) (lf 66528440295513) (lf 11476967587) (lf 11476967587)) (node (lf 434217) (lf 3408249) (lf 434217) (lf 434217)) (node (lf 13893198023) (lf 128654135607336) (lf 13893198023) (lf 13893198023))) (node (node (lf 1543675923) (lf 195719646969892) (lf 8560172038198548529174) (lf 1543675923)) (node (lf 1044931881915941000) (lf 3195149) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 4362575931) (lf 119858310889516) (lf 4362575931) (lf 4362575931)) (node (lf 14698569875) (lf 112162266251316) (lf 14698569875) (lf 14698569875))) (node (node (lf 102814874558611) (lf 131957033582760) (lf 102814874558611) (lf 102814874558611)) (node (lf 3288719399) (lf 3391829) (lf 3288719399) (lf 3288719399)) (node (lf 11806208975238779502624) (lf 1917034) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 53332287348821) (lf 131953878499386) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 2214846487) (lf 1007735) (lf 2214846487) (lf 2214846487)) (node (lf 132504104607913) (lf 3359079) (lf 132504104607913) (lf 132504104607913)) (node (lf 127008023044291) (lf 116558702215196) (lf 127008023044291) (lf 127008023044291)) (node (lf 1794253) (lf 131955086458956) (lf 1794253) (lf 1794253)))) (node (node (node (lf 918820095555379332) (lf 15101321433) (lf 128657893703776) (lf 918820095555379332)) (node (lf 15235113123) (lf 2040024) (lf 15235113123) (lf 15235113123)) (node (lf 991273) (lf 3219847) (lf 991273) (lf 991273)) (node (lf 62128917192781) (lf 102266124582956) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 14161240211) (lf 15503777959) (lf 8560199061995336056858) (lf 14161240211)) (node (lf 837765199746654370) (lf 3211553) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 4362575925) (lf 128654940913716) (lf 4362575925) (lf 4362575925)) (node (lf 1531270608053633044) (lf 126455917625396) (lf 1531270608053633044) (lf 1531270608053633044))) (node (node (lf 981871590655615122) (lf 13355992207350703931434) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1433767) (lf 3359067) (lf 1433767) (lf 1433767)) (node (lf 12953452704) (lf 131955086458956) (lf 12953452704) (lf 12953452704)) (node (lf 136903762043093) (lf 119859653066816) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 14966595743) (lf 811091) (lf 14966595743) (lf 14966595743)) (node (lf 483379) (lf 3441003) (lf 483379) (lf 483379)) (node (lf 58829979623499) (lf 126454307012636) (lf 58829979623499) (lf 58829979623499)) (node (lf 1843357) (lf 123159530176596) (lf 1843357) (lf 1843357)))) (node (node (node (lf 1695903) (lf 843875) (lf 131956831289446) (lf 1695903)) (node (lf 99517413531813) (lf 1007675) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638576115739) (lf 3441021) (lf 34638576115739) (lf 34638576115739)) (node (lf 1728595) (lf 119858310889516) (lf 1728595) (lf 1728595))) (node (node (lf 99516339626131) (lf 7047274537) (lf 8560226092389193351210) (lf 99516339626131)) (node (lf 26941055082509) (lf 3350935) (lf 26941055082509) (lf 26941055082509)) (node (lf 4094074909) (lf 116561118134336) (lf 4094074909) (lf 4094074909)) (node (lf 972894631594852500) (lf 105565599039546) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 10478020867438799962124) (lf 1974503) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 106114751783085) (lf 3342687) (lf 106114751783085) (lf 106114751783085)) (node (lf 8338874188302428700867) (lf 128657491050586) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 52232909840411) (lf 131954281152576) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 14966579351) (lf 1728691) (lf 14966579351) (lf 14966579351)) (node (lf 12550824099) (lf 3408241) (lf 12550824099) (lf 12550824099)) (node (lf 44535388921925) (lf 94569274638376) (lf 44535388921925) (lf 44535388921925)) (node (lf 1008926177527169180) (lf 136353669906516) (lf 1008926177527169180) (lf 1008926177527169180))))))
set_option maxRecDepth 524288 in
private def p10303 : Prog := (q (q (ReplayFast.packedGroup 6 0x5e60a482a502a603460a8802d81a200b20a4c14b0292008205bc08702ad001600280b680bb01ec02e4047805e011a0aec15d02f106360c6826c83a7074c1a5419b81f603f4004418d831a066a186c34503aa0d2a0e4c3e107aa07541ec402b839200ac0e342e78442094a16dc24704860e4213bc16507e109ae245831884af04141d8423182ca0f9a0c2c25305b607920aac29b089d053e19f811506b9038e13180e302aa008209ec1cd05aa0b8207fc16507d1036e11c827681ab073c0c740c181b6053c24682310181024e14d8093045d01460fe805081a7036c230826a817b09141bf40a5860e0884173409b814a08d2047c1950549014604d80ff08c6012c0288201011e07ec1a780bd07ea0ec41f1839d02ee061205ec29b066202f41a48177061a0cb205ec3e7073604f412b409b81a6026c05e83dc8137034c04d80d503f607c41fa40d5865e0cf406a833382ee0bca197c1fb07a9026e069809a825b08e414c40bd821a0ee204dc1f1017a0d041af829b06aa0cd41978137013604b401440bd866603541a78177067a02f4196433d826e04e41ca4333869e0eb419e8177061a0e62118c09908ad034e07c8105020e019c06940d5821a0cca067c16505c211bc11840b982ca1212047c147019e035405c808f08ad12360a180b1019d06b60d6828088a7114c12b448b8526078a244c19707f911c6100847084af068c0f141898912095c0c4448987ee106c0e88402890f06440be41d383a60d1a095c14702a503fe0a380ff01aa04aa227c3190526113a0aac08702a911fe14e847e80c7090c211405780c6015a242c22f062f0c5c1764483839a084209ec13d08a512060b283ec88ff068c108447d82ca0ada186c13d017b0a6c05e42c388fa0bb20c2c13d05e503be0778150817b0594186802901420b2c1628185017a08da125c24b052909de0e68298825b0b1411b4017843a0a02007c00f002d036611e827680bf0ad41618083027604b4093804b0286017c0a7801301b2032a23ec2d5037111ee0ee81c685f30be40dc418f82ca11420adc15b031e05ea23cc29b04420212179c29b04420bca23bc243077511d6121842488e711cc1d5812f075911ce09b8131077d0016002805c819b03940664103837206cc08181b088e3050c152446f85aa0bb21b0c1d506c111b6120827688d7075420c403380f200cc02b4469843e08ec18442f585ea0bfc1344467800e01240e54465839a0a5a10ac08304290d66187829084af07540e7840883130d740e9835881430a6c1108256802b028400a4077831201da182c23d0609035e11d82fc814f035c0534463828e0a92230c239052904a607c812886b706ac10581c6846f059411b435786ae05941ad411986760464198445f8476090c21042e1834606ca10ac2e10429117610f822a88a306840d9415982b205b2179c30705e6094a16dc2f305b5067614e80f7009a067213bc283052108be110822a836309dc0d8822e82d708840b58252808303f40208108864f093c14a4301858a0c02192c14300490c8e10f82ae8643076c14b431f82ca08aa18ec27b062f0b540d9431386320bbc059825584420952188c221045906d60d181b486170c1c155826886130c1c175822a85cf0bcc12a4025853e04cc0124227844e00a2108c2f90365025e148830f05ce0aa413a822c804b02cc0124095812a025c140407784220812016c02d00ee0082182c243083d08de110822e814f08dc05342fd843e08b20b5c22b058a0bda0b4c0990209000e0b4800302d509ae18382ab04d50be616a830c856f0adc173822b04ee06ca178c0f902110b6607c810684af0c1c1798256855b02d4096422785a206d20f0c2630041033e07c8126817f03940a8405f8106017a054c1a303cd0276113830880ff0ba416c81e0807f0824152402b80fe0122008c02b002100961568122802b00fc04e80088017033c0548025001602fc00a42578536095a12ac29b04a9094e14d825283cb0a740f241e1853a0782091c29f0245079e14e81e683c70a740f14125853e0492060c13901810ba6189830a85c70c4c17842c586260ba2161c2c505850ae616282b8856b0b1415a42d585c60b52165c2e305950bce18282f885d70c1417542a7864e0a9a177c32705e50b7e19382ee857f0afc16f42dd85fa0b72150c32505410c3619182a0860f0c84150427b861a09ea153c30704f5000615380008613089400442cf804e0332090c121055d0b2618e830904f50af615f82c885770c4c18842b7863a0b3a156c2ad05790ac619382bc855f09ec1508451060d037613d845d05c90216049822c80530c7c150400d801a00a200ac01501ba0abc18b82ba807b021401e82b7062e0ac222ec327060d0bd618e82f4860700cc02e42ab85560c0a22dc1d7052d0c6e14882a9061d0ab6156831986320a82109c21305c30b84154c2a906360a8222cc16f02bd0c2e185827a85a30c4c16842d784920a52149c32705ad08a61248292833b078c13d82d906260c2a07fc129025603fc05c419983320a02071c0f101c600820ccc005000e08a200ec199003a0672069c129025a023c06980b888ab056c22a445781f20412049c2a105d20c4c18f40918122024c14040298052004222ac18f02f1114e15082d708a30c9c18c42e7863a0b9a227c29d02ee079a060c0db0181) (q (ReplayFast.packedGroup 6 0x17403d8007006e01640b881cb03ee076a00fc26500d6012c03a80bb00460f9c1f883c107de0f8c1f581a30506087c06284530636089410081d107d20f940fb801e8047093405d806b00f2000c018803507fa0ffc1fc803f025e04c409a836f03ee019c0348065003a0fdc0cb8449086210b4215843b02ce00bc011806f007900fe0258075060e0c6417582b101ae026408a83d5007e0b6c092403f81e603d412b403580d6093405d80790096000c0b2842f00da011c2068421007e0c7c10e827100fa10540fb805b006a00dc140406d82ca104420f803f08b9011e0b2804b061a0d2401fc2ed05aa0b9414981a301520b840f181b702ea0714038804705660afc1028077041e00742244031817601d41e183c707a20f2c0b281a30506087c106827700fa03741e283c901e6040401f83ab00ba00c4083406b84ca0d0c1a2806b00da01cc133819f02ca021c20f8297039a0d740d940878112021c193408982ca022403a811d0236022409780cd04760f6a08ec40d05360f5a044c089078501b6132806b04fe067c03a806d07e20f041f783e307d60a0c10f80c5060e0c8c17580f501ae05a41d7406d849a02ec0358003023a047c1fe83ff07f204b4039806c825b0a0c13f819f00ea0c1c19182eb01ea035c0b483b0823f01ac05d824d033e000c0b2843300e60d94208811f053a077a08ec00307860f1c0b2820903be01ce133815c80d709941a1834500e60594035835f082101ae1a4807308c201cc035811b82ca0d0206fc075025901ae039808902ca000c066819100d6093c0e3843280d705940358087053d03360b2800305ea01ac127829903be073410c821705c21124169819705d60c3420a406b811204bc0d1816501be0a5c07281cd02ae033c10d809903fe01ac06640df80ea0f6c239821f065e03cc14580dc811305941e383cf06aa0f2a043c02d02f203b40ab8089010e07fa039c26500ea01cc1f383f107820fbc1f183eb03460a0c10f80c501ee0c8a062c283026a0db40fb83e903aa11b40f0830e80e7093405d800300ea046c1fa83c307fa0ffc1fc813d02e6115408e824108d20c6414982b1018a07fc1b7820f009a079c0f2843504f2062c06f8073024904761fe813506de07dc00e83f7032e10e408e8259087d04f61fe83ff07ea01d4036824108d203141b7804d086e05fc18540c583ee0c02036c3fd026604c409a839d07620dbc0fb801d07ee065c224844d0872060408e842b087e01b4062810a8237093405d800300ea0dec22a81650866046c1e383690821046e1bb81a302ca046c09e437b849a02ec001816508660d942088377879e109c20f804d05060dec03e81f708310d960b2807506ca0f1c1b4c413081a0a0c234807d026a102c0fb837286cb059421981a303be082408dc04d02360ddc0fb801d082a065c224411b80ea087c22e846905ca01d408d828b054d0d7e20f8297039a0b841aec2d305d6118422e4355861a0bb416a846505c1071e08e8259087904f60b283d107960824106830d078a0bb409e81c685eb01d40b282f5079e0e9c20f8133025b0c1c23f82eb039a04b422e42f580ea0a5c0e682e105a60b44175830d07960e8c0998028853f0a7c17a834188ca11fa17ac133025e0e6214fc397077e04e403a846907950a761518442841305941e883cb050601f410683c904120f1214dc12f08d1047e03a83cf084e107c08f8283043e037213bc2f5079509d60b2846883bf112c22281df086509a613b83fe82a7054c1ff407585360d3c1a08335053a07bc1a1829504ba099414e8341052e073408681ef03da07ac1a28239053e09d403a80f9020e00e40194075876e0eec13483b5032e01d21a0c34106750a7614e83488683023c14f433f84be0f2a14fc29f06710cf619d8335822a0d4a093c0f9024d061e0c3816c861b087c11d822a8607080c1814309872608fc2104305826604d41b242db828600b2031c06308ea10a2122c2db084e09141c94303834a09aa17ac29d0309086610c801c8587027c0854127828e049a0e9c1d5074107060e080c783a60d4a019c16505860c7a00fc05b00b200cc01b8007003e05c40e540138026031a0a2c14502210bc623b83bc83330bd40cc8054806b00d402d42dd81d6032203cc079060509061418240818304e4060420d843e08f40e8820c80fb05940ea807c859308f420e42ab8556070a106c20d08a109ae026826a858f04ec014420d88de08aa016c02d0549078614f80f7059105260a4820d03c109b6089833a84d30ebc0b283b0844b075418d41c3832e09a20dcc2d9052e00e40e681b8831f010c0c741ad81d609b20c7c0a305e1056611281ac80eb08ec10f815880af07440c7400580ea001416c803100ad02ee182845f084d025604a80ba81bf070c06f820505ba0b1a180c30d06a5014e0298128842b04ec10a42f5806a0152137c13b025e0da20cac09f0191037606e822a830b087c184415380760df2068c1770309026e145809a811f051c04782a501a204aa0a8c14702a101f615b8358809301f40038048805b054c0a881950059083610682a484a7090c049411181ee049204bc11106610216121809704e209bc042415984d20c0411540e985ea094a023c071038a011a06fc18b02b1008607480df00410cbe04f8104811302240a441e184c20782120c2410635) (ReplayFast.packedGroup 6 0x24000826103de00840d5820b04ba0a9412f802303d2056c0bd80490395008600081ef067200fc032800f0012092c16b825d006a000419c8009001e00fc03281eb03de092c16b825d004206840e78029007e003c0898075039e06841138039071e0e341b18221051200ec1578295070203cc11c8109013211e201ac3e5080e0e242028165007900a61e983dd07060f6c11f80b8804307bc20181a10041008e03d8055035e0662010c0ff00ea084406d8022801f00040f7834500120004007803f006a012c01081ab04160a9412f814b00b100860258035007e003c0048339031200841828028804303ac021802107e21024212806303420b4c05c82eb047208dc0d6818d01320b3a021c075026a0df41b6837106f2068402b828504420b3407b82a6805301d40108409084a018c0d0822105aa03dc146827a804301d4014805b05a208f402e400f80120ce4000803f009600d403280670356082c12f8263012a010c01080e70192032c007801900b3066423d815b03d1008612f807500520aec02c802106261092010c30101b20082021c07500520aec0218269084a0c240494043860203641f58415071a091c021406780ea019401482d10576062403180d900bb097c02e4065825e04d41b5406387e2102406a841a80bb0fac20a80d5080901661d4839b074a0e8c0b2823d012500fe0f88000806b0974004c00103de00d41fe804b07ee0f8c24480090672000403a829504720c2c09a81f106dd00d61a1800900960a5c14a81cd04720d2c0238350804703fc0498416801300040f7800907fa0f8c1ff804b07ee0c04121828705220aac18a40098006012c00e800907e2109c134841b032e077418084468013012c02c8339000201d400483ef06ae11ac011802905f2084416282d1007206c4081809902160eea011c2870045002603a8035039a07540c4835b01fe064c004825308d20d84132841480130754099813503a600241ba4035807e0d0a011c427026604c401183a7006a0eea02dc075050e0c6a01fc24302ca00fc0114059829e012c00f8059022a109a02cc00100ea04541f8841b032e07c41be83010429007e1e983e10392007c02183d8809707ac000404782ca0adc17f81c28087059403e803f84e209cc18b822a8063065c223402388fa0d62000c0010689002e03a80290576036412f841d0442002a010c07504be0e8c189841c8003000419c834903fa0ca409a81a300ea013418c826b056211c4088401f87be090c1f0400784ca1082000c007000200c412e802107da0f9c1e083e30346007c16b83ea803f03dc110824b070a08fc145801e80430d14000800704ba0084011840f0442092c1c5816505ae103411f845d05ca0b7c04d402382ca00bc0d1807500460b5c20e4037844600da018c343068a0004003825d004200c41a4403d847e024a018c16500ea068c01783dd025e00c420e8483045100c609780de8047087c07b828b063a036c06e4021878e00bc1e6400180020d0a00fc07505d20a9c17b82e504aa0c4405880b301320b741cd4001800e0084018825f0001002e07b828705d100061a4825d003e0ffc1fc823d05060fec1108177029a098401182e702fa058c0b382f705f60b1417182cb05fa08cc11a808d007a06940d383f30002052415e801901e205b40c3818b03060344026836f0016038c1518440807b01d401f401f8346007c2128421044205dc03a803785ce0bdc07b828b05d1007e00f823d0699007e0d1801f02ca01d420e821f050603dc06e40318042001c01883f5082608c41eb812f04ba103c049823d04be1032018c021000e00c40a7825f02ca00dc1f083dd07b608f40114037825e00f401b8333084900de03a8037059100f60978165004601d40c2841c806309740034021800e0f0c1e383d104ba0f3419f823d003d00360398280800f001c1a14009805a052c0bc8021016d001e003800d090e000c018803d07ea08c42078009006711840494009844204cc098839f07660a5c14a81cd047200cc2428039033e0684161810b020e10041278091014609f407e8459001100fe07b82e8807b003401e802f068900f6003800d0062000c1fd84230902068c01e807508ca084201ec3fb0902121c0988135066e0de414b8295039a08e406782e101320b4c085810505d6010c13f827d061a066c20e815f03ee05bc0ed4031879a0f0c1e3802f88c2007a006c343000e00341fa83c307f605dc17983f507f60ff41ff8243044204d41b7817707fa03a424481f707ed00360038075006200342088423084e00dc1ef803d003e08840bb81a302ca00bc108403d882204cc0988135074e0eec01a803c806f08840bb81a302ca04bc1088093005f0554050828f02410036003803102ca0034209840f0486094c09a8373050e01f40fb840a801b001c0188037005e003401f833300c500fe0b28093069d00360998131026a00f411c8243048a0bc400683a8807b0594011842506f20a1c03e81f7082d00de03a812f06320c1c17782eb006e018c0bb82e6806f0594117834e805f05941ee83e102ee00ba01ac239048a003604f80e5021602bc006815680630f341e383cf07a205dc0b2802f848605aa011c17702d5007e0bb816502d5001e1a1834506920594035801f04ca01e402581a3052e073417082cd0526078c10082a504ce))) (q (ReplayFast.packedGroup 5 0xcf4000825d00220ce400e800b068e03ac00681a9003602540ca80cb04a2009c0d6400b826a06940e0800a802307cc000400583da0d22001c0010006007400281ed026a0a5c0ec845b00ea0d1c1a4830306950016003808f0671000e1a88003012e0d4a001c353000e003c004800500060ce2002c00700ea001400482a1056a0c64158801d00260044016814301ee0cb40128265069d0046002807500020c1c004824305d6093414380f706360d3419181cd08d2035c0cf8161013206fc0f98041020a011406380fb0022029c015401381ca027c08280bf0586055c07981430072020409180610162004a004c1170655001600e813f0662007409a8141000e0ce4093832d08ae030c0a840038006002400240078676001c14b8334800f0cec00c800f000201d419a829504720ca409d8307000e0bac07c845705b202640dd80170459006619d8001067a07640eb81cd0002003c194801900ea0d2c041821306320ac40f6801f028a01341a4401f878a080c1e3401d801e0ca200cc26f00ca0efa00ac32b021e0cc2008c0ad002202aa007c1fb0001003613081488007051c00281510256014c076808a8003000404780028013081c2314005828e04a409380f902a204ac19780e10009000e19d8003067a092c089832a80070d1419d8003000f0434198400386a2000c0008075000e04ec15482a105820ae4004834b065a020c060400981f20cbc136832a800f001c194400386a2001c001800903ea0034007834302ca00cc1a7400f80ea0d0c13a800e801b04dc09d8366801307d41a18003000e0594000807506520b1c16881b8800f0d44003800303fa07c41a1800d0012003e132834c801b059403a8469026e0cc2003c003000207dc0fe80f9000e014419081f102b2003414b81cd0686059403a800f0272034c23f81970815003e1d080bd008d003622b801505b1001e0fe800703e20d0c004c34f005e0d22003c18f01f202d415681f1009e0274006825a80070cec001800f000e0004004842708360c0403a837d02760aa416082c705a20a8400c83bd02a606d40f7841280330ae4041813b00ea03e406083a900be02d405880a5084900261a880070002002418080850132115c08c4009801e04ec19440038006001e0fa833b03d6003c03a8115084e09a41be80070011003e0fe81f70007007c08a830103ba000a003c13b08d2001a001c01d0006109c1f882690062106a004c41307c20fc4212837d02ee04ec179400180020024007803f004200a413081ab041609740a482a504be006401181e903de056c233817a805307ac190402180420f5400780090496044c1c34021807e) (q (ReplayFast.packedGroup 2 0xd1a008c07507820f141e683c7003e05dc1468221034a01fa005c00b079100361258014801701d41f484150816100c20b8177034a00da004c21f0516080c0d2819c800b0d4c19e80050006051c0778008800b002c00280008017025c001833d0672002c19680f704ba00240778325069d002e001825f0006) (ReplayFast.packedGroup 1 0x3808f00060014006800103da000c002800103f20a5c12e800f03b20a54124845b065206f408380f3001600441a683490012))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10303 : (runProg 5 (evenMask 217) (s10303,get4 s10303 0) p10303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h64 h76 h91 h94 h100 h110 h114 h119 h123 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u63 := (R u127 Z3211 127)
  have u3 := (R (R (R (R Z4001 u12 12) u36 36) u76 76) u100 100)
  have u67 := (R (R (R (R Z4002 u12 12) u36 36) u76 76) u100 100)
  have u5 := (R (R (R (R Z4003 u12 12) u36 36) u76 76) u100 100)
  have u69 := (R (R (R (R Z4004 u12 12) u36 36) u76 76) u100 100)
  have u27 := (R (R (R (R (R Z4801 u12 12) u36 36) u76 76) u91 91) u100 100)
  have u50 := (R (R (R (R (R Z4843 u12 12) u36 36) u76 76) u100 100) u114 114)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have good : Claims4 f s10303 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z2401,(R (R Z5672 u36 36) u100 100),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z758,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z758,Z758⟩,⟨(R u28 Z1289 28),Z3828,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z1931,(R (R Z5076 u36 36) u100 100),Z1931,Z1931⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u57 (R u50 Z2512 50) 57),(R (R Z5700 u36 36) u100 100),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z904,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64),Z904,Z904⟩,⟨Z1464,Z3877,Z1464,Z1464⟩,⟨(R u57 Z2086 57),(R (R Z5251 u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩,⟨⟨Z476,Z2671,Z7720,Z476⟩,⟨(R Z1098 u54 54),Z3615,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u62 Z1520 62),(R (R Z4830 u12 12) u76 76),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2189,(R (R Z5521 u36 36) u100 100),Z2189,Z2189⟩⟩,⟨⟨(R Z678 u46 46),(R u127 (R u119 Z2859 119) 127),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1213,Z3759,Z1213,Z1213⟩,⟨Z1712,(R (R Z4885 u12 12) u76 76),Z1712,Z1712⟩,⟨(R Z2316 u46 46),(R (R Z5596 u36 36) u100 100),(R Z2316 u46 46),(R Z2316 u46 46)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u127 Z2433 127),(R (R Z5678 u36 36) u100 100),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z804,(R u57 Z3032 57),Z804,Z804⟩,⟨(R (R Z1339 u94 94) u122 122),Z3835,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u7 Z1986 7),(R (R Z5129 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩⟩,⟨⟨(R u71 Z365 71),(R Z2556 u114 114),Z5869,(R u71 Z365 71)⟩,⟨Z971,Z3331,Z971,Z971⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R (R Z4739 u12 12) u36 36) u76 76) u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2112 121),(R (R Z5256 u36 36) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z2697,Z7810,(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨(R (R Z1124 u94 94) u118 118),Z3651,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u127 Z1588 127),(R (R (R (R Z4841 u12 12) u36 36) u76 76) u100 100),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2239 u123 123),(R (R Z5525 u36 36) u100 100),(R Z2239 u123 123),(R Z2239 u123 123)⟩⟩,⟨⟨(R u110 Z687 110),(R (R (R Z2899 u54 54) u55 55) u64 64),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1222,Z3778,Z1222,Z1222⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z4967 u36 36) u100 100),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R Z2347 u125 125),(R (R Z5656 u36 36) u100 100),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),Z2459,(R (R Z5684 u36 36) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨(R u65 Z845 65),(R (R Z3092 u58 58) u64 64),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u28 (R u27 Z1398 27) 28),Z3860,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R (R Z5135 u36 36) u100 100),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R u50 Z2586 50) u54 54) u58 58),Z7285,(R u65 Z418 65)⟩,⟨Z1023,Z3413,Z1023,Z1023⟩,⟨(R u62 Z1507 62),(R (R (R (R Z4787 u12 12) u36 36) u76 76) u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2145,(R (R Z5353 u36 36) u100 100),Z2145,Z2145⟩⟩,⟨⟨Z635,(R (R Z2716 u100 100) u114 114),Z635,Z635⟩,⟨(R u119 (R u71 Z1165 71) 119),Z3710,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R (R Z4846 u12 12) u36 36) u76 76) u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2245,(R (R Z5530 u36 36) u100 100),Z2245,Z2245⟩⟩,⟨⟨(R u7 Z723 7),(R u57 Z2939 57),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1228,Z3787,Z1228,Z1228⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R Z4993 u36 36) u100 100),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R (R Z5661 u36 36) u100 100),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),Z2485,(R (R Z5690 u36 36) u100 100),(R u71 Z320 71)⟩,⟨Z864,(R (R (R Z3123 u92 92) u122 122) u128 128),Z864,Z864⟩,⟨(R u28 Z1407 28),Z3873,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2077 u100 100),(R (R Z5235 u36 36) u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩⟩,⟨⟨Z440,Z2666,Z7390,Z440⟩,⟨(R Z1072 u69 69),Z3534,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u62 Z1515 62),(R (R (R (R Z4814 u12 12) u36 36) u76 76) u100 100),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5359 u36 36) u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩⟩,⟨⟨(R Z649 u69 69),(R u119 Z2761 119),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1182,Z3737,Z1182,Z1182⟩,⟨(R u1 Z1663 1),(R (R Z4859 u12 12) u76 76),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2280,(R (R Z5591 u36 36) u100 100),Z2280,Z2280⟩⟩,⟨⟨(R u71 Z742 71),(R u57 Z2947 57),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u121 Z1268 121),Z3806,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z1919 u69 69),(R (R Z4998 u36 36) u100 100),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R (R Z5667 u36 36) u100 100),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2402,(R (R Z5673 u36 36) u100 100),(R u65 Z23 65)⟩,⟨Z774,(R u57 Z3020 57),Z774,Z774⟩,⟨(R u28 Z1302 28),Z3829,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5115 u36 36) u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩⟩,⟨⟨(R u7 Z336 7),(R u57 Z2518 57),(R (R Z5702 u36 36) u100 100),(R u7 Z336 7)⟩,⟨Z907,(R u127 (R u119 Z3257 119) 127),Z907,Z907⟩,⟨Z1469,Z3878,Z1469,Z1469⟩,⟨(R u57 Z2089 57),(R (R Z5253 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨Z483,(R u50 Z2677 50),Z7774,Z483⟩,⟨Z1103,Z3619,Z1103,Z1103⟩,⟨Z1553,(R (R (R (R Z4838 u12 12) u36 36) u76 76) u100 100),Z1553,Z1553⟩,⟨Z2194,(R (R Z5522 u36 36) u100 100),Z2194,Z2194⟩⟩,⟨⟨Z679,(R u127 (R u119 Z2860 119) 127),Z679,Z679⟩,⟨Z1217,Z3763,Z1217,Z1217⟩,⟨(R u50 Z1718 50),(R (R Z4909 u36 36) u100 100),(R u50 Z1718 50),(R u50 Z1718 50)⟩,⟨(R Z2318 u46 46),(R (R Z5653 u36 36) u100 100),(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z2439 127),(R (R Z5680 u36 36) u100 100),(R u1 Z41 1)⟩,⟨(R Z806 u76 76),(R u57 (R u27 Z3033 27) 57),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z3837,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u7 Z1995 7),(R (R Z5130 u36 36) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R u50 Z2581 50) u54 54) u58 58),Z7029,(R u71 Z366 71)⟩,⟨(R Z1018 u92 92),Z3335,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R (R Z4756 u12 12) u36 36) u76 76) u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2121 121),(R (R Z5328 u36 36) u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩⟩,⟨⟨Z599,Z2710,Z7815,Z599⟩,⟨(R (R Z1126 u94 94) u118 118),Z3677,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u127 Z1589 127),(R (R (R (R Z4842 u12 12) u36 36) u76 76) u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2241 u123 123),(R (R Z5527 u36 36) u100 100),(R Z2241 u123 123),(R Z2241 u123 123)⟩⟩,⟨⟨(R u110 Z693 110),(R (R Z2904 u54 54) u64 64),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1223,Z3780,Z1223,Z1223⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z4979 u36 36) u100 100),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R (R Z5658 u36 36) u100 100),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩⟩⟩,⟨⟨⟨Z247,(R (R Z2477 u46 46) u64 64),(R (R Z5685 u36 36) u100 100),Z247⟩,⟨(R u65 Z847 65),(R (R (R Z3118 u122 122) u123 123) u128 128),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u28 (R u27 Z1399 27) 28),Z3861,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R (R Z5136 u36 36) u100 100),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩⟩,⟨⟨(R u65 Z424 65),(R Z2634 u55 55),Z7375,(R u65 Z424 65)⟩,⟨Z1032,Z3430,Z1032,Z1032⟩,⟨(R u62 Z1509 62),(R (R Z4788 u12 12) u76 76),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5355 u36 36) u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩⟩,⟨⟨Z641,(R (R Z2740 u54 54) u55 55),Z641,Z641⟩,⟨(R u71 Z1169 71),Z3712,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R (R Z4847 u12 12) u36 36) u76 76) u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2248,(R (R Z5587 u36 36) u100 100),Z2248,Z2248⟩⟩,⟨⟨(R u7 Z725 7),(R u57 Z2940 57),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1235,Z3801,Z1235,Z1235⟩,⟨Z1871,(R (R Z4994 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u126 (R u110 Z2386 110) 126),(R (R Z5663 u36 36) u100 100),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),(R u110 Z2493 110),(R (R Z5691 u36 36) u100 100),(R u71 Z321 71)⟩,⟨(R u50 Z882 50),(R u62 (R u57 Z3129 57) 62),(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1453,Z3874,Z1453,Z1453⟩,⟨(R Z2078 u100 100),(R (R Z5247 u36 36) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩⟩,⟨⟨Z459,(R u50 Z2667 50),Z7481,Z459⟩,⟨(R Z1075 u69 69),Z3546,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u62 Z1516 62),(R (R (R (R Z4826 u12 12) u36 36) u76 76) u100 100),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2166,(R (R Z5360 u36 36) u100 100),Z2166,Z2166⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z2770 u118 118) u125 125),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1197,Z3738,Z1197,Z1197⟩,⟨(R u65 Z1698 65),(R (R Z4865 u12 12) u76 76),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5593 u36 36) u100 100),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩⟩,⟨⟨(R u71 Z745 71),(R (R u57 Z2948 57) u58 58),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u121 Z1270 121),Z3808,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z1920 u69 69),(R (R Z4999 u36 36) u100 100),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R (R Z5668 u36 36) u100 100),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2426 u63 63),(R (R Z5675 u36 36) u100 100),(R u65 Z31 65)⟩,⟨(R Z779 u12 12),(R u57 Z3021 57),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z3830,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5127 u36 36) u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩⟩,⟨⟨(R u7 Z337 7),(R u121 Z2550 121),(R (R Z5703 u36 36) u100 100),(R u7 Z337 7)⟩,⟨(R u27 Z926 27),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1470,Z3879,Z1470,Z1470⟩,⟨(R u57 Z2095 57),(R (R Z5254 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩,⟨⟨Z486,(R u50 Z2679 50),Z7806,Z486⟩,⟨Z1108,Z3620,Z1108,Z1108⟩,⟨(R u27 Z1554 27),(R (R (R (R Z4839 u12 12) u36 36) u76 76) u100 100),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2196,(R (R Z5523 u36 36) u100 100),Z2196,Z2196⟩⟩,⟨⟨(R u110 Z682 110),(R u127 (R u119 Z2862 119) 127),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1219,Z3775,Z1219,Z1219⟩,⟨(R u50 Z1729 50),(R (R Z4925 u36 36) u100 100),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R Z2319 u46 46),(R (R Z5654 u36 36) u100 100),(R Z2319 u46 46),(R Z2319 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z2446 127),(R (R Z5682 u36 36) u100 100),(R u65 Z63 65)⟩,⟨(R u1 Z814 1),(R u57 (R u27 Z3034 27) 57),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u28 (R u27 Z1395 27) 28),Z3840,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R u119 (R u71 Z2013 71) 119),(R (R Z5133 u36 36) u100 100),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R u50 Z2582 50) u54 54) u58 58),Z7165,(R u71 Z368 71)⟩,⟨(R Z1020 u92 92),Z3341,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R (R Z4772 u12 12) u36 36) u76 76) u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2123 121),(R (R Z5340 u36 36) u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩⟩,⟨⟨Z609,(R (R Z2713 u100 100) u114 114),Z7835,Z609⟩,⟨(R (R Z1128 u94 94) u118 118),Z3707,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1606,(R (R (R (R Z4844 u12 12) u36 36) u76 76) u100 100),Z1606,Z1606⟩,⟨Z2242,(R (R Z5528 u36 36) u100 100),Z2242,Z2242⟩⟩,⟨⟨(R u110 Z696 110),(R (R Z2930 u118 118) u128 128),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1225,Z3782,Z1225,Z1225⟩,⟨(R (R Z1787 u3 3) u36 36),(R (R Z4991 u36 36) u100 100),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R (R Z5659 u36 36) u100 100),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z2480 u46 46) u64 64),(R (R Z5688 u36 36) u100 100),(R Z268 u5 5)⟩,⟨(R u65 Z854 65),(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u28 (R u27 Z1401 27) 28),Z3862,(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R (R Z5196 u36 36) u100 100),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩⟩,⟨⟨(R u65 Z430 65),(R Z2635 u55 55),Z7381,(R u65 Z430 65)⟩,⟨Z1058,Z3458,Z1058,Z1058⟩,⟨(R u62 Z1510 62),(R (R Z4791 u12 12) u76 76),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5356 u36 36) u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z2741 u54 54) u55 55),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z3713,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z4851 u12 12) u76 76),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2254,(R (R Z5588 u36 36) u100 100),Z2254,Z2254⟩⟩,⟨⟨(R u71 Z733 71),(R u57 Z2942 57),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u57 Z1242 57),Z3803,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1873,(R (R Z4995 u36 36) u100 100),Z1873,Z1873⟩,⟨(R u126 (R u110 Z2388 110) 126),(R (R Z5664 u36 36) u100 100),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩⟩⟩,⟨⟨⟨(R u71 Z322 71),Z2507,(R (R Z5698 u36 36) u100 100),(R u71 Z322 71)⟩,⟨Z892,(R u62 (R u57 Z3130 57) 62),Z892,Z892⟩,⟨Z1455,Z3875,Z1455,Z1455⟩,⟨(R Z2082 u100 100),(R (R Z5248 u36 36) u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩⟩,⟨⟨(R Z461 u12 12),(R u50 Z2668 50),Z7665,(R Z461 u12 12)⟩,⟨Z1082,Z3589,Z1082,Z1082⟩,⟨(R u62 Z1518 62),(R (R Z4827 u12 12) u76 76),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u110 Z2175 110),(R (R Z5361 u36 36) u100 100),(R u110 Z2175 110),(R u110 Z2175 110)⟩⟩,⟨⟨(R Z651 u69 69),(R u127 (R u119 Z2853 119) 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1203,Z3754,Z1203,Z1203⟩,⟨(R u65 Z1703 65),(R (R Z4866 u12 12) u76 76),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5594 u36 36) u100 100),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩⟩,⟨⟨(R u71 Z748 71),(R u121 Z2962 121),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u121 Z1271 121),Z3823,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z1921 u69 69),(R (R Z5000 u36 36) u100 100),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R (R Z5669 u36 36) u100 100),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u127 Z2430 127),(R (R Z5676 u36 36) u100 100),(R u65 Z32 65)⟩,⟨Z798,(R u57 (R u27 Z3022 27) 57),Z798,Z798⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z3833,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u7 Z1984 7),(R (R Z5128 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩⟩,⟨⟨(R u71 Z364 71),(R u121 Z2551 121),(R (R Z5705 u36 36) u100 100),(R u71 Z364 71)⟩,⟨(R (R Z969 u67 67) u91 91),Z3327,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R (R Z1495 u94 94) u125 125),Z3881,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2102 57),(R (R Z5255 u36 36) u100 100),(R u57 Z2102 57),(R u57 Z2102 57)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R u50 Z2681 50),Z7808,(R (R Z515 u3 3) u12 12)⟩,⟨(R Z1123 u94 94),Z3647,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u127 Z1583 127),(R (R (R (R Z4840 u12 12) u36 36) u76 76) u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2236 u123 123),(R (R Z5524 u36 36) u100 100),(R Z2236 u123 123),(R Z2236 u123 123)⟩⟩,⟨⟨(R u110 Z685 110),(R u127 (R u119 Z2865 119) 127),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1221,Z3776,Z1221,Z1221⟩,⟨(R u50 Z1731 50),(R (R Z4940 u36 36) u100 100),(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R Z2320 u46 46),(R (R Z5655 u36 36) u100 100),(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2454,(R (R Z5683 u36 36) u100 100),(R u65 Z67 65)⟩,⟨(R u65 Z843 65),Z3079,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u28 (R u27 Z1396 27) 28),Z3859,(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R u71 Z2016 71),(R (R Z5134 u36 36) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R u50 Z2585 50) u54 54) u58 58),Z7270,(R u1 Z389 1)⟩,⟨(R Z1022 u92 92),Z3373,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u62 Z1504 62),(R (R Z4776 u12 12) u76 76),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u121 Z2128 121),(R (R Z5352 u36 36) u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩⟩,⟨⟨Z631,(R (R Z2715 u100 100) u114 114),Z631,Z631⟩,⟨(R u7 Z1135 7),Z3708,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1630 u64 64),(R (R (R (R Z4845 u12 12) u36 36) u76 76) u100 100),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2243,(R (R Z5529 u36 36) u100 100),Z2243,Z2243⟩⟩,⟨⟨(R u7 Z710 7),(R u57 Z2938 57),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1226,Z3784,Z1226,Z1226⟩,⟨Z1805,(R (R Z4992 u36 36) u100 100),Z1805,Z1805⟩,⟨(R u126 (R u110 Z2382 110) 126),(R (R Z5660 u36 36) u100 100),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),(R u110 Z2481 110),(R (R Z5689 u36 36) u100 100),(R Z295 u69 69)⟩,⟨(R u65 Z856 65),(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u28 (R u27 Z1403 27) 28),Z3868,(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨Z2044,(R (R Z5223 u36 36) u100 100),Z2044,Z2044⟩⟩,⟨⟨(R u65 Z431 65),(R u119 Z2658 119),Z7386,(R u65 Z431 65)⟩,⟨(R Z1070 u69 69),Z3470,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u62 Z1513 62),(R (R Z4795 u12 12) u76 76),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5358 u36 36) u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩⟩,⟨⟨(R Z647 u69 69),(R Z2744 u54 54),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z3733,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z4856 u12 12) u76 76),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2271,(R (R Z5590 u36 36) u100 100),Z2271,Z2271⟩⟩,⟨⟨(R u71 Z740 71),(R u57 Z2945 57),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3805,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z1879,(R (R Z4997 u36 36) u100 100),Z1879,Z1879⟩,⟨(R u126 (R u110 Z2390 110) 126),(R (R Z5665 u36 36) u100 100),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩⟩⟩,⟨⟨⟨(R u71 Z331 71),(R u57 (R u50 Z2509 50) 57),(R (R Z5699 u36 36) u100 100),(R u71 Z331 71)⟩,⟨Z901,(R u62 (R u57 Z3131 57) 62),Z901,Z901⟩,⟨Z1459,Z3876,Z1459,Z1459⟩,⟨Z2083,(R (R Z5250 u36 36) u100 100),Z2083,Z2083⟩⟩,⟨⟨Z472,(R u50 Z2670 50),Z7680,Z472⟩,⟨Z1088,Z3613,Z1088,Z1088⟩,⟨(R u62 Z1519 62),(R (R Z4828 u12 12) u76 76),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2186 u122 122),(R (R Z5509 u36 36) u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩⟩,⟨⟨(R Z676 u46 46),(R u127 (R u119 Z2856 119) 127),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1210,Z3757,Z1210,Z1210⟩,⟨Z1706,(R (R Z4879 u12 12) u76 76),Z1706,Z1706⟩,⟨Z2310,(R (R Z5595 u36 36) u100 100),Z2310,Z2310⟩⟩,⟨⟨(R u71 Z749 71),(R u121 Z2963 121),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u121 Z1279 121),Z3827,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1925,(R (R Z5061 u36 36) u100 100),Z1925,Z1925⟩,⟨(R u110 Z2396 110),(R (R Z5670 u36 36) u100 100),(R u110 Z2396 110),(R u110 Z2396 110)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10303 ok10303)
