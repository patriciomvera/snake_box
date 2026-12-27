import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s35686 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 7674593213570546450452) (lf 90117)) (node (lf 6912598055) (lf 426024) (lf 6912598055) (lf 6912598055)) (node (lf 99739700883462732043010058) (lf 109964048269376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 59930565173323) (lf 1103473177566429196) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1155085) (lf 954848888546885643) (lf 8191210142822503530532) (lf 1155085)) (node (lf 4228243495) (lf 1008900880973856812) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 119860189937736) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 999889285082234916) (lf 2007269) (lf 2007269))) (node (node (lf 10182836931262867980292) (lf 14228217940) (lf 936859785516154954) (lf 10182836931262867980292)) (node (lf 105015911276699) (lf 136350985551916) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675210) (lf 981901274113589332) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018049) (lf 1130522266477199422) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414155484147122316) (lf 864776895462899740) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55530505183301) (lf 136347495776308) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 9150612004428334268512) (lf 15504007363) (lf 15504007363)) (node (lf 3195179) (lf 936849886690279432) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597579) (lf 3359079) (lf 8560226080294565445652) (lf 1597579)) (node (lf 57727649128457) (lf 954873077803057192) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114947140) (lf 954868681233039424) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906668716) (lf 1130500273425743892) (lf 15906668716) (lf 15906668716))) (node (node (lf 81605370723245044590002182) (lf 11543863340) (lf 936849888703545382) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 900814488574951468) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406084) (lf 13422805064) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872496543863466164312) (lf 1103500667102363686) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10134659209) (lf 14630871130) (lf 7969930293024530235454) (lf 10134659209)) (node (lf 69823350956091) (lf 954873077803057204) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853205) (lf 1117009263874359380) (lf 14832853205) (lf 14832853205)) (node (lf 3383707) (lf 1103509466550960216) (lf 3383707) (lf 3383707))) (node (node (lf 14966579351) (lf 9150485866255372320796) (lf 14966579351) (lf 14966579351)) (node (lf 954873085387358340) (lf 7822320309438543102010) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 130307497435301) (lf 15301853284) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408183) (lf 8560226073697495678984) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 828753601236353050) (lf 9463472261)) (node (lf 26941055131685) (lf 116555346772008) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 123158187999296) (lf 14966972619) (lf 14966972619)) (node (lf 958547) (lf 1130507970141470742) (lf 958547) (lf 958547))) (node (node (lf 3288473609) (lf 102263910383674) (lf 972878685991010346) (lf 3288473609)) (node (lf 3557187603) (lf 954857684774584364) (lf 3557187603) (lf 3557187603)) (node (lf 66526426882121) (lf 1026940568519524428) (lf 66526426882121) (lf 66526426882121)) (node (lf 1040507) (lf 1103509463463952426) (lf 1040507) (lf 1040507))) (node (node (lf 50031738724379) (lf 16643981323) (lf 8560289160376162697290) (lf 50031738724379)) (node (lf 105015844126878) (lf 981901273039798324) (lf 105015844126878) (lf 105015844126878)) (node (lf 105785658223678075989245982) (lf 125351439925334) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293455) (lf 828743704423596040) (lf 3293455) (lf 3293455))) (node (node (lf 2885984291) (lf 10469687324) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 954865382698156090) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 1130480481410842632) (lf 16577798375) (lf 16577798375)) (node (lf 3178821) (lf 8191020978444014092300) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740061023700435124228) (lf 3416479) (lf 7010528450110397169700) (lf 9740061023700435124228)) (node (lf 103915728511117) (lf 15033172008) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912791167120) (lf 13422395464) (lf 114912791167120) (lf 114912791167120)) (node (lf 2056439) (lf 1130525562596212762) (lf 2056439) (lf 2056439))) (node (node (lf 5570207763) (lf 119856096297036) (lf 7969930285327948841008) (lf 5570207763)) (node (lf 7986274327) (lf 119858310889516) (lf 7986274327) (lf 7986274327)) (node (lf 16711885001) (lf 126452293746764) (lf 16711885001) (lf 16711885001)) (node (lf 2105565) (lf 1130534360165761072) (lf 2105565) (lf 2105565))) (node (node (lf 8043618171440365453450) (lf 774704904928591900) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5570601027) (lf 119853881704500) (lf 5570601027) (lf 5570601027)) (node (lf 15101321425) (lf 123159932829786) (lf 15101321425) (lf 15101321425)) (node (lf 3375389) (lf 828753600028393480) (lf 3375389) (lf 3375389))) (node (node (lf 55528894275619) (lf 10470015004) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027399305) (lf 1026922976736215098) (lf 14027399305) (lf 14027399305)) (node (lf 66527500738633) (lf 1130514566271811592) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260753) (lf 7969759128750899150860) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286727) (lf 3277151) (lf 7674638249566820237332) (lf 286727)) (node (lf 15436406946) (lf 981886979388424232) (lf 15436406946) (lf 15436406946)) (node (lf 120410416439491) (lf 981890277923455040) (lf 120410416439491) (lf 120410416439491)) (node (lf 109412288176133265261609034) (lf 1130500272888872972) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 81000834017446539126980612) (lf 10469212171) (lf 8560262117887677497380) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 94566456131628) (lf 11879702695) (lf 11879702695)) (node (lf 51133264076869) (lf 123158724870216) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147495) (lf 1103475378334548006) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295408787) (lf 123151745466379) (lf 999913478834339920) (lf 14295408787)) (node (lf 9224227824150620029082) (lf 102263037575220) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 8486511196778003169364) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 1103509465208782916) (lf 3195139) (lf 3195139))) (node (node (lf 6375596059) (lf 8265006121918684200988) (lf 6375596059) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 136347898544180) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930162520133) (lf 1035951068054077536) (lf 59930162520133) (lf 59930162520133)) (node (lf 3457325) (lf 7231979435594699227144) (lf 3457325) (lf 3457325)))) (node (node (node (lf 873787397950750852) (lf 3309929) (lf 828753600967917590) (lf 873787397950750852)) (node (lf 90067113590792198824411146) (lf 13422362664) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 1008911876090413120) (lf 1695823) (lf 1695823)) (node (lf 69826438324271) (lf 1130514567077117972) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1695889) (lf 109955995041803) (lf 1071957877524906022) (lf 1695889)) (node (lf 11215908654132681310224) (lf 8265042159511796252716) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9003002018649834291348) (lf 1035944469373550668) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303956299961) (lf 1130531060959739942) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1220745) (lf 123154631311456) (lf 7969903274725300846660) (lf 1220745)) (node (lf 69823350956063) (lf 13422362676) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832803997) (lf 1008926169741606998) (lf 14832803997) (lf 14832803997)) (node (lf 3260681) (lf 1130534363252768862) (lf 3260681) (lf 3260681))) (node (node (lf 1581215) (lf 1026906483658948636) (lf 1581215) (lf 1581215)) (node (lf 1026937276696404100) (lf 900822187169611834) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9003074083391570215076) (lf 16643981418) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391803) (lf 5534689831825006821388) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3506547) (lf 936849887898239002) (lf 10000375941)) (node (lf 26941055082509) (lf 119852807929896) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 125357211287616) (lf 16040845519) (lf 16040845519)) (node (lf 974899) (lf 1103509462121775126) (lf 974899) (lf 974899))) (node (node (lf 1187981) (lf 102263910547514) (lf 7969876238833885413418) (lf 1187981)) (node (lf 12550824099) (lf 954857686116761644) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769417) (lf 119855223881804) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056411) (lf 138001058758704) (lf 2056411) (lf 2056411))) (node (node (lf 85232590957989897477251082) (lf 837755296490520604) (lf 8560262142076933308496) (lf 85232590957989897477251082)) (node (lf 21475369022) (lf 14227767348) (lf 21475369022) (lf 21475369022)) (node (lf 123160269373598) (lf 126450951569494) (lf 123160269373598) (lf 123160269373598)) (node (lf 3227925) (lf 7231817306008113594376) (lf 3227925) (lf 3227925))) (node (node (lf 11208532131) (lf 119857237147676) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 1008908577555529786) (lf 57729259970569) (lf 57729259970569)) (node (lf 15504007335) (lf 1103472077786349576) (lf 15504007335) (lf 15504007335)) (node (lf 3342661) (lf 6051225687487578062860) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205152083120300038) (lf 3539325) (lf 7010555471708161441828) (lf 9740205152083120300038)) (node (lf 8707655931444491223180) (lf 125352782102568) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 8486457146985404858440) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 1130494776941264932) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 7114162183) (lf 8560262124484747264048) (lf 14161191059)) (node (lf 16711688377) (lf 1008900881645305900) (lf 16711688377) (lf 16711688377)) (node (lf 51133398278219) (lf 16643981388) (lf 51133398278219) (lf 51133398278219)) (node (lf 2007229) (lf 138002266783818) (lf 2007229) (lf 2007229))) (node (node (lf 1279038238836817932) (lf 85767007666204) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 1026943867054456884) (lf 13624713411) (lf 13624713411)) (node (lf 9445746397716005191888) (lf 125358956118106) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3490077) (lf 8191102041038283653128) (lf 3490077) (lf 3490077))) (node (node (lf 29140078338053) (lf 94563100622888) (lf 29140078338053) (lf 29140078338053)) (node (lf 128107132035269) (lf 12483117114) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282128667113555558440) (lf 1130525561388253192) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391829) (lf 882806691430170636) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548899) (lf 3490145) (lf 936849887495585812) (lf 548899)) (node (lf 22542605918217) (lf 102263037575208) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982089117834) (lf 105560230428736) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 1130517865075179532) (lf 1941613) (lf 1941613))) (node (node (lf 774698310208405636) (lf 126453166161960) (lf 7010555472807673069606) (lf 774698310208405636)) (node (lf 12819226795) (lf 8043618180232095678508) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632900) (lf 125357748158536) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800663) (lf 134702523793446) (lf 8523800663) (lf 8523800663))) (node (node (lf 14295408773) (lf 1138774) (lf 1044953873154637912) (lf 14295408773)) (node (lf 12953559227) (lf 981890277923356724) (lf 12953559227) (lf 12953559227)) (node (lf 6241869853) (lf 1008922873220038740) (lf 6241869853) (lf 6241869853)) (node (lf 3260675) (lf 1130525565817438282) (lf 3260675) (lf 3260675))) (node (node (lf 1302683) (lf 105563585773596) (lf 1302683) (lf 1302683)) (node (lf 117111478853827) (lf 8265006138411358617658) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731139018789) (lf 136354475212896) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309873) (lf 7453367386077380771848) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3457387) (lf 936849887629803542) (lf 2483101701)) (node (lf 102816082665643) (lf 125351037075496) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 105561572687936) (lf 6375989323) (lf 6375989323)) (node (lf 110621361574202983892762670) (lf 1130531059751780372) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433759) (lf 5771788299) (lf 7969930279830390702118) (lf 1433759)) (node (lf 105564995961004) (lf 954857684640301100) (lf 105564995961004) (lf 105564995961004)) (node (lf 65427317907479) (lf 119852807929932) (lf 65427317907479) (lf 65427317907479)) (node (lf 141303956054201) (lf 1130500274902138922) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14563844233) (lf 125353654567012) (lf 8781587035567761784900) (lf 14563844233)) (node (lf 8523341855) (lf 119852807847988) (lf 8523341855) (lf 8523341855)) (node (lf 53332690001999) (lf 14630469718) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195149) (lf 6051162634893771505672) (lf 3195149) (lf 3195149))) (node (node (lf 1843357) (lf 8265096193911231774748) (lf 1843357) (lf 1843357)) (node (lf 15503843523) (lf 981886979388571706) (lf 15503843523) (lf 15503843523)) (node (lf 61029808365607) (lf 134699302215688) (lf 61029808365607) (lf 61029808365607)) (node (lf 3350935) (lf 6272559594774731063308) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 7969876230037792391194) (lf 13221666949)) (node (lf 11068532859376786243596) (lf 704552) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 101553310987325458780586000) (lf 12885770304) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 1130496975293464602) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 1116998270033264704) (lf 999900284157935664) (lf 11879456905)) (node (lf 1387172460461703188) (lf 1008900880974135340) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136904298930389) (lf 15033172044) (lf 136904298930389) (lf 136904298930389)) (node (lf 893021) (lf 1130514568956166192) (lf 893021) (lf 893021))) (node (node (lf 120407060603027) (lf 1008892084880736284) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575601) (lf 123151745466420) (lf 12953575601) (lf 12953575601)) (node (lf 1843297) (lf 136347495776342) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 6493992579054663139336) (lf 3227927) (lf 3227927))) (node (node (lf 11476983971) (lf 123155772080156) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745161) (lf 102263037804602) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266394278) (lf 1130496974085505032) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244363) (lf 7010501415318493364236) (lf 3244363) (lf 3244363)))) (node (node (node (lf 106507) (lf 3441023) (lf 8560081973902582349860) (lf 106507)) (node (lf 1433647) (lf 16643981352) (lf 1433647) (lf 1433647)) (node (lf 5839151171) (lf 981894675970048072) (lf 5839151171) (lf 5839151171)) (node (lf 1859763) (lf 134702523777060) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 1138764) (lf 972881985465417790) (lf 12013756563)) (node (lf 34638576050203) (lf 1026915280154820652) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 1008922871206690900) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445858999802391134396) (lf 118759604838488) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1279072873654419468) (lf 1008892084880834588) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1728707) (lf 123153758814260) (lf 1728707) (lf 1728707)) (node (lf 6778806339) (lf 1035947769519194202) (lf 6778806339) (lf 6778806339)) (node (lf 3162407) (lf 7010555456314998652936) (lf 3162407) (lf 3162407))) (node (node (lf 125905692565637) (lf 11543085096) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668971721) (lf 12483280954) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835899593) (lf 666609718516678668) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359063) (lf 1071957875780075532) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 7969876226739257507860) (lf 1335429)) (node (lf 57727112241161) (lf 105560230330408) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921869) (lf 954868679890862144) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 1130485979774369812) (lf 7315693645) (lf 7315693645))) (node (node (lf 647185) (lf 94565113888775) (lf 8560081975002093977638) (lf 647185)) (node (lf 16040583343) (lf 8412580083304722071596) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 1035937873914544200) (lf 119311307530437) (lf 119311307530437)) (node (lf 974935) (lf 1103489671985922086) (lf 974935) (lf 974935))) (node (node (lf 5838725143) (lf 1026940568519524363) (lf 1071984267011932264) (lf 5838725143)) (node (lf 12953559197) (lf 12885426228) (lf 12953559197) (lf 12953559197)) (node (lf 6241820749) (lf 9150611997831264501844) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 972891876573773904) (lf 3416479) (lf 3416479))) (node (node (lf 10671579287) (lf 900805693153017884) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853765) (lf 105565599039546) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678076771388835266596) (lf 15301689444) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473717) (lf 8560172030501967134728) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630618117) (lf 3244399) (lf 7969930271034297679894) (lf 4630618117)) (node (lf 837765199746654346) (lf 116554004594728) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1712335) (lf 119859653066816) (lf 1712335) (lf 1712335)) (node (lf 16040706222) (lf 1130494776001740822) (lf 16040706222) (lf 16040706222))) (node (node (lf 1187857) (lf 136348770959412) (lf 828759099868315690) (lf 1187857)) (node (lf 105564995944592) (lf 94565114150956) (lf 105564995944592) (lf 105564995944592)) (node (lf 48934106603593) (lf 704588) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445854497302812229816) (lf 1130514568553513002) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14564139145) (lf 15436177510) (lf 8560289157077627813956) (lf 14564139145)) (node (lf 105565935583406) (lf 622644) (lf 105565935583406) (lf 105565935583406)) (node (lf 69825364451407) (lf 123152416637014) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162383) (lf 7453115184498247565320) (lf 3162383) (lf 3162383))) (node (node (lf 1843393) (lf 981870486714236956) (lf 1843393) (lf 1843393)) (node (lf 15436726472) (lf 1116994970222952506) (lf 15436726472) (lf 15436726472)) (node (lf 13208400238713586335782) (lf 138001460928574) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3473729) (lf 7231790286609372577804) (lf 3473729) (lf 3473729)))) (node (node (node (lf 319495) (lf 3187075) (lf 828753601907441700) (lf 319495)) (node (lf 95119232770189) (lf 14630469672) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573321) (lf 1116998269160849472) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023669) (lf 1130507970409906202) (lf 2023669) (lf 2023669))) (node (node (lf 14027202705) (lf 116553870311435) (lf 8191210149419573297200) (lf 14027202705)) (node (lf 4228276247) (lf 1116987273641639980) (lf 4228276247) (lf 4228276247)) (node (lf 16711885013) (lf 15301640268) (lf 16711885013) (lf 16711885013)) (node (lf 2056413) (lf 1130525564072607792) (lf 2056413) (lf 2056413))) (node (node (lf 120409073868947) (lf 7379472334386467536924) (lf 120409073868947) (lf 120409073868947)) (node (lf 17248559281) (lf 136347495612468) (lf 17248559281) (lf 17248559281)) (node (lf 1585320401457348696) (lf 136347898544214) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195163) (lf 7969732104954111623176) (lf 3195163) (lf 3195163))) (node (node (lf 15235113123) (lf 1035913684658733084) (lf 15235113123) (lf 15235113123)) (node (lf 15638012101) (lf 981886981804605498) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498665) (lf 101164197568520) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490125) (lf 828753600296828940) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1155211) (lf 85771235426332) (lf 972878685588357156) (lf 1155211)) (node (lf 7449485359) (lf 900814488306352172) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 1117002666804428872) (lf 14295916739) (lf 14295916739)) (node (lf 958565) (lf 1103492970386636836) (lf 958565) (lf 958565))) (node (node (lf 29139004465171) (lf 981901276328181844) (lf 909834889216999492) (lf 29139004465171)) (node (lf 11585104751532957843482) (lf 126455380754476) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357895706) (lf 14227783764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093884496544902529118) (lf 138004682702958) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10537312397) (lf 837755299711893532) (lf 10537312397) (lf 10537312397)) (node (lf 1613893) (lf 125352782102580) (lf 1613893) (lf 1613893)) (node (lf 7181459491) (lf 136354072559706) (lf 7181459491) (lf 7181459491)) (node (lf 3326247) (lf 8191147077034557440008) (lf 3326247) (lf 3326247))) (node (node (lf 1026915284114751620) (lf 109955995041832) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50032947060803) (lf 8043681241621995257920) (lf 50032947060803) (lf 50032947060803)) (node (lf 136355080093896) (lf 1130485979237498892) (lf 136355080093896) (lf 136355080093896)) (node (lf 3277145) (lf 828752501322055700) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 8560036929110215540756) (lf 155653)) (node (lf 88859811084653856798556166) (lf 136347495333928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 900825487046672448) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076801099) (lf 1130494775330652172) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 42334217805837) (lf 85767678558219) (lf 8560145024297365651492) (lf 42334217805837)) (node (lf 7449468967) (lf 94565113954348) (lf 7449468967) (lf 7449468967)) (node (lf 51132995625029) (lf 981894678385999944) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007253) (lf 1130525563267301412) (lf 2007253) (lf 2007253))) (node (node (lf 10182981046450943836164) (lf 1117009265149542484) (lf 972888582535184458) (lf 10182981046450943836164)) (node (lf 105015911211163) (lf 11543756844) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675162) (lf 119860995244116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17248821441) (lf 1130525565012131902) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302559) (lf 7822284264148849655836) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 8456585268) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 1026943868799320160) (lf 15504007331) (lf 15504007331)) (node (lf 3244331) (lf 972878683709308936) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335443) (lf 3408231) (lf 8781587009179482718228) (lf 1335443)) (node (lf 10920940892388331929636) (lf 109956934729768) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 100344827939109294114947084) (lf 116561118134336) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 134702523645972) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 102258474123275) (lf 972878685722574886) (lf 1187979)) (node (lf 91880723694654925561987088) (lf 7822320301741961707564) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002018649834406036) (lf 116554004594764) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693419988264583272) (lf 1130522264866586662) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1237129) (lf 1117012563684425818) (lf 8560289153779092930622) (lf 1237129)) (node (lf 4362592303) (lf 109956934729780) (lf 4362592303) (lf 4362592303)) (node (lf 14832853149) (lf 116556689129556) (lf 14832853149) (lf 14832853149)) (node (lf 3178761) (lf 1130534362850115672) (lf 3178761) (lf 3178761))) (node (node (lf 14966841503) (lf 954848888547278876) (lf 14966841503) (lf 14966841503)) (node (lf 1026930679425286276) (lf 8043681238323460374586) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229124) (lf 15435907174) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424567) (lf 8191327221019652587528) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3359091) (lf 7010528444612839030810) (lf 10000343173)) (node (lf 26941055131661) (lf 14227767336) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 9150593972437638709312) (lf 16040714443) (lf 16040714443)) (node (lf 1007735) (lf 1130514567211335702) (lf 1007735) (lf 1007735))) (node (node (lf 5435957257) (lf 12482723851) (lf 1044936280029069354) (lf 5435957257)) (node (lf 483379) (lf 8043735273822407524396) (lf 483379) (lf 483379)) (node (lf 53332287332425) (lf 119853881704524) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007723) (lf 1130531061228175402) (lf 1007723) (lf 1007723))) (node (node (lf 50031738740763) (lf 16644137080) (lf 8781650089261079969866) (lf 50031738740763)) (node (lf 1581121) (lf 1008922871206674484) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 15301640278) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326223) (lf 7674512142180183867400) (lf 3326223) (lf 3326223))) (node (node (lf 2886000675) (lf 8265123215508996046876) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 116560715481146) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805324288167) (lf 1130484879457419272) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195205) (lf 8559955859918876213260) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205138888510980100) (lf 3441021) (lf 7674611236765148987428) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 1117015860944044072) (lf 130304007577741) (lf 130304007577741)) (node (lf 123159329751184) (lf 109959619117128) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023651) (lf 1130531060154433562) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 123151745384459) (lf 8191291214212866113584) (lf 1812127763)) (node (lf 1396180759832051750) (lf 9150566939844758159404) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 1117015867454554312) (lf 868428) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2105533) (lf 134702926594110) (lf 2105533) (lf 2105533))) (node (node (lf 8043618172539877081226) (lf 94568469331996) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5570650179) (lf 14630469684) (lf 5570650179) (lf 5570650179)) (node (lf 17248821471) (lf 9150593986731289870426) (lf 17248821471) (lf 17248821471)) (node (lf 3391773) (lf 7010510420318724866056) (lf 3391773) (lf 3391773))) (node (node (lf 29140078370853) (lf 837764092583575592) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638143177) (lf 125356808634426) (lf 15638143177) (lf 15638143177)) (node (lf 66527500738601) (lf 1103496267042521096) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342673) (lf 7453277316283856453644) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286731) (lf 3318163) (lf 7969786154746709934100) (lf 286731)) (node (lf 15436464295) (lf 1008908577555300392) (lf 15436464295) (lf 15436464295)) (node (lf 113263322349706) (lf 1008911876090331200) (lf 113263322349706) (lf 113263322349706)) (node (lf 109412288176133265261609002) (lf 134702523580428) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 95118293049477) (lf 10470121500) (lf 8560289139485441769508) (lf 95118293049477)) (node (lf 12819243183) (lf 7084387488397454164012) (lf 12819243183) (lf 12819243183)) (node (lf 51133264076821) (lf 9150593976835685220424) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147479) (lf 1130496976098770982) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670547) (lf 7114244107) (lf 1044949475108126800) (lf 117108525670547)) (node (lf 9224227824150619963546) (lf 900825483422728244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321755) (lf 1008922871877861460) (lf 6510321755) (lf 6510321755)) (node (lf 3219847) (lf 1130534361507938372) (lf 3219847) (lf 3219847))) (node (node (lf 4228112407) (lf 8412580074508629049372) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 864793388137316410) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930162520101) (lf 15033253984) (lf 59930162520101) (lf 59930162520101)) (node (lf 3178801) (lf 7969849198544423469064) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3359083) (lf 7674638250666331865110) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 116553870311464) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 1026926274868330560) (lf 5436465227) (lf 5436465227)) (node (lf 13503516619794991923246) (lf 1130517865612050452) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302667) (lf 5100699659) (lf 8560145025396877279270) (lf 1302667)) (node (lf 106114751783085) (lf 900814490588217388) (lf 106114751783085) (lf 106114751783085)) (node (lf 65427317923927) (lf 116555346772044) (lf 65427317923927) (lf 65427317923927)) (node (lf 136905775456441) (lf 1103512761730449446) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1515669) (lf 15033171979) (lf 7969930296323065118788) (lf 1515669)) (node (lf 4228341791) (lf 109959619084340) (lf 4228341791) (lf 4228341791)) (node (lf 1826911) (lf 1026940568519524438) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 1103512766159634536) (lf 3293449) (lf 3293449))) (node (node (lf 1843359) (lf 85769021128732) (lf 1843359) (lf 1843359)) (node (lf 13893181635) (lf 109963645616186) (lf 13893181635) (lf 13893181635)) (node (lf 9003074085041038983332) (lf 1032298) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440955) (lf 5682263784414951669772) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 1044936278955327514) (lf 11074117765)) (node (lf 59926672416805) (lf 123151745466408) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 1026926276613275712) (lf 1712209) (lf 1712209)) (node (lf 1007715) (lf 1130534358420930582) (lf 1007715) (lf 1007715))) (node (node (lf 11879456909) (lf 12885426187) (lf 855785096081817648) (lf 11879456909)) (node (lf 12550824083) (lf 116559775957036) (lf 12550824083) (lf 12550824083)) (node (lf 12691792317210438565960) (lf 1026943867054456908) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056379) (lf 1103486374122078256) (lf 2056379) (lf 2056379))) (node (node (lf 85232590957989897410068490) (lf 864776894657396764) (lf 8781695128555888640080) (lf 85232590957989897410068490)) (node (lf 21475369008) (lf 1117009263874179124) (lf 21475369008) (lf 21475369008)) (node (lf 1008928926708908190) (lf 15435874390) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277077) (lf 7674539163777948139528) (lf 3277077) (lf 3277077))) (node (node (lf 11476967587) (lf 8412724189696705167388) (lf 11476967587) (lf 11476967587)) (node (lf 57730333810761) (lf 102261695627322) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577847527) (lf 1130493675550572552) (lf 16577847527) (lf 16577847527)) (node (lf 3424585) (lf 6272586616372495335436) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13490004101) (lf 3359103) (lf 7674638258362913259556) (lf 13490004101)) (node (lf 8707709976289488486540) (lf 15435874344) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 954873079279550536) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 1130496975964553252) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 7114162187) (lf 882809992917844030) (lf 10403111059)) (node (lf 16644571321) (lf 123156845821996) (lf 16644571321) (lf 16644571321)) (node (lf 51133398278171) (lf 1032268) (lf 51133398278171) (lf 51133398278171)) (node (lf 1941725) (lf 114361558327376) (lf 1941725) (lf 1941725))) (node (node (lf 1279072873654468628) (lf 954848888547082268) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 14161584323) (lf 123152416636980) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 1026940570264436826) (lf 1859683) (lf 1859683)) (node (lf 3522845) (lf 8560036922513145774088) (lf 3522845) (lf 3522845))) (node (node (lf 55528894341157) (lf 981879282806915112) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455598217) (lf 1116994970223198266) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835916005) (lf 1103509461182251016) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424597) (lf 909828289194442764) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 999900282278887444) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 981890277923356712) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921925) (lf 12885524544) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742821) (lf 1130525561656688652) (lf 7315742821) (lf 7315742821))) (node (node (lf 774704907479523466) (lf 9329000488) (lf 7674638259462424887334) (lf 774704907479523466)) (node (lf 16040452267) (lf 837764095804915756) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632852) (lf 9150611991234194735176) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1040503) (lf 101166210834470) (lf 1040503) (lf 1040503))) (node (node (lf 117108525670533) (lf 136348770959446) (lf 1071975470918910040) (lf 117108525670533)) (node (lf 12685107373) (lf 1026926274868150324) (lf 12685107373) (lf 12685107373)) (node (lf 6510321749) (lf 8486529211176512684116) (lf 6510321749) (lf 6510321749)) (node (lf 3293443) (lf 1103509465611436106) (lf 3293443) (lf 3293443))) (node (node (lf 1302679) (lf 864776898818342940) (lf 1302679) (lf 1302679)) (node (lf 125907571876035) (lf 8412580091001303466042) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678076773038304280644) (lf 15033417824) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375413) (lf 7674728314962298044424) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630585349) (lf 3506539) (lf 999900282413105174) (lf 4630585349)) (node (lf 102815948431523) (lf 622632) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 8412697187890150195264) (lf 7449731147) (lf 7449731147)) (node (lf 16040902862) (lf 1130534358286712852) (lf 16040902862) (lf 16040902862))) (node (node (lf 1695903) (lf 9329000500) (lf 8560262118987189125158) (lf 1695903)) (node (lf 97318457409680) (lf 94563771973676) (lf 97318457409680) (lf 97318457409680)) (node (lf 12618104422856315822162) (lf 123151745466444) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 136904835801273) (lf 138001058709546) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1515657) (lf 15301640203) (lf 8191327254005001420868) (lf 1515657)) (node (lf 106115691405487) (lf 123151745384500) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701911) (lf 119855223881814) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244301) (lf 6272523563778688778248) (lf 3244301) (lf 3244301))) (node (node (lf 12953297041) (lf 8412670146501176623132) (lf 12953297041) (lf 12953297041)) (node (lf 13826064578) (lf 1008908577555447866) (lf 13826064578) (lf 13826064578)) (node (lf 65428391780391) (lf 137999045009434) (lf 65428391780391) (lf 65428391780391)) (node (lf 3375425) (lf 6493920523659648335884) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 8560262112390119358490) (lf 13221798021)) (node (lf 97318390292645) (lf 8456421416) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396576851988690042896) (lf 105561572851776) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811059) (lf 1130500273828397082) (lf 811059) (lf 811059))) (node (node (lf 14026940553) (lf 981894675969933323) (lf 1044936280431722544) (lf 14026940553)) (node (lf 11363716796102272647188) (lf 1026915279752052780) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101272277) (lf 1117015860944044108) (lf 15101272277) (lf 15101272277)) (node (lf 1711434936395595868) (lf 1103496269726875696) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 120409073885339) (lf 85769020833820) (lf 120409073885339) (lf 120409073885339)) (node (lf 17248559295) (lf 125351037157428) (lf 17248559295) (lf 17248559295)) (node (lf 53332690051161) (lf 8456585302) (lf 53332690051161) (lf 53332690051161)) (node (lf 3277079) (lf 828752500516749320) (lf 3277079) (lf 3277079))) (node (node (lf 12013854883) (lf 1026906484061798428) (lf 12013854883) (lf 12013854883)) (node (lf 12101532535098593320968) (lf 8265123232001670463546) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1908841) (lf 1103478674856214536) (lf 1908841) (lf 1908841)) (node (lf 3375437) (lf 7674584201973245181964) (lf 3375437) (lf 3375437)))) (node (node (node (lf 221195) (lf 3473791) (lf 8781442902787499622436) (lf 221195)) (node (lf 3288719403) (lf 1032232) (lf 3288719403) (lf 3288719403)) (node (lf 5839151123) (lf 1008916274136924232) (lf 5839151123) (lf 5839151123)) (node (lf 1728691) (lf 101166076616740) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 136348770959436) (lf 999903583229689918) (lf 14161240211)) (node (lf 32439015923739) (lf 125355869110316) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 1026937269984608340) (lf 50033349713947) (lf 50033349713947)) (node (lf 69826975227999) (lf 138003608961118) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10537361557) (lf 1026906483658752028) (lf 10537361557) (lf 10537361557)) (node (lf 1859779) (lf 125351439925300) (lf 1859779) (lf 1859779)) (node (lf 6778806307) (lf 14630600794) (lf 6778806307) (lf 6778806307)) (node (lf 3211559) (lf 7231916385199915925512) (lf 3211559) (lf 3211559))) (node (node (lf 94569074278532) (lf 1116987273641295912) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668906121) (lf 1116994970625966138) (lf 128107668906121) (lf 128107668906121)) (node (lf 136355080093924) (lf 1103463281961631756) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424599) (lf 7969876222341210996748) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 7674755343157132083220) (lf 1597573)) (node (lf 26940786647049) (lf 12885426216) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132458688581) (lf 8043735284817523802176) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315693613) (lf 1130488178797658132) (lf 7315693613) (lf 7315693613))) (node (node (lf 385055) (lf 94565113888779) (lf 855785095410728998) (lf 385055)) (node (lf 8781505959783715651750) (lf 864785693569187884) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510330785989) (lf 13422641224) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130791) (lf 1130514568285077542) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256777031044682629126) (lf 119853881704459) (lf 7674728344649111994430) (lf 10256777031044682629126)) (node (lf 12684992669) (lf 1116998268757737524) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 126458065109076) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 1130525566220091472) (lf 3449251) (lf 3449251))) (node (node (lf 12819095707) (lf 8265042150715703230492) (lf 12819095707) (lf 12819095707)) (node (lf 125907571875973) (lf 9150449853951027707962) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076773038304034852) (lf 1117018059967381604) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3506485) (lf 7674755336560062316552) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 6272631660065350516762) (lf 2483200005)) (node (lf 837764100167843978) (lf 981901273039798312) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14966989007) (lf 981890280339488832) (lf 14966989007) (lf 14966989007)) (node (lf 131407076245678) (lf 1130496975025029142) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1140957193) (lf 8456142859) (lf 7453277332776530870314) (lf 1140957193)) (node (lf 1466419) (lf 11543347244) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 136347495612492) (lf 66526426882133) (lf 66526426882133)) (node (lf 9187586568371679461560) (lf 1130517867088445482) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 972878684649324680) (lf 868363) (lf 8781695121958818873412) (lf 972878684649324680)) (node (lf 105565935583390) (lf 136347495530548) (lf 105565935583390) (lf 105565935583390)) (node (lf 69825364451359) (lf 15033172054) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211535) (lf 7674476113383164837896) (lf 3211535) (lf 3211535))) (node (node (lf 1008911880251736208) (lf 1008892084881113116) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15436726466) (lf 102263037722682) (lf 15436726466) (lf 15436726466)) (node (lf 15638257891) (lf 138002266234954) (lf 15638257891) (lf 15638257891)) (node (lf 3506497) (lf 7453151215494289850380) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 3219847) (lf 7969741127546529169444) (lf 1122313)) (node (lf 130303739125901) (lf 119855223881768) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085524113) (lf 954873077803089992) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056437) (lf 1130511268944838682) (lf 2056437) (lf 2056437))) (node (node (lf 1204243) (lf 116557561364556) (lf 8560145030894435418160) (lf 1204243)) (node (lf 3422871575) (lf 94566456410156) (lf 3422871575) (lf 3422871575)) (node (lf 136904298930377) (lf 1117018059967332428) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056381) (lf 1103509463866605616) (lf 2056381) (lf 2056381))) (node (node (lf 6862900449933387776138) (lf 774704902915325980) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9445602264933595545776) (lf 8456421428) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1585320401457348688) (lf 8412724223781565628506) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244315) (lf 8191093033839028895752) (lf 3244315) (lf 3244315))) (node (node (lf 8338730055520019054755) (lf 10469851164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490495625) (lf 1008908578226700346) (lf 13490495625) (lf 13490495625)) (node (lf 66527500755017) (lf 138001058430984) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178833) (lf 828755799320117260) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1269899) (lf 85771235524636) (lf 999900283352629284) (lf 1269899)) (node (lf 3154468903) (lf 94563100688428) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 109959619199048) (lf 14295916691) (lf 14295916691)) (node (lf 958549) (lf 1130514568150859812) (lf 958549) (lf 958549))) (node (node (lf 46732801122323) (lf 116555346771979) (lf 936856486981271620) (lf 46732801122323)) (node (lf 11585104749883086422042) (lf 11543593004) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584816600607743361050) (lf 1117009263874195540) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544902529086) (lf 1130511271360757822) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14832345237) (lf 102265050841116) (lf 14832345237) (lf 14832345237)) (node (lf 55530505150531) (lf 15435874356) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504023779) (lf 14630764634) (lf 15504023779) (lf 15504023779)) (node (lf 3457321) (lf 8560081958509419560968) (lf 3457321) (lf 3457321))) (node (node (lf 125355869642884) (lf 5771788328) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979623499) (lf 8265042170506912530496) (lf 58829979623499) (lf 58829979623499)) (node (lf 136355080077512) (lf 1130488178260787212) (lf 136355080077512) (lf 136355080077512)) (node (lf 3342681) (lf 7674584206371291693076) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 7674611227969055965204) (lf 286725)) (node (lf 11678310562) (lf 8456142888) (lf 11678310562) (lf 11678310562)) (node (lf 99740291233317385855918090) (lf 954868679756578880) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076801067) (lf 1130496974353940492) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 80999653353768227677749252) (lf 1008892084880637963) (lf 8191291207615796346916) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 11543150636) (lf 7449600047) (lf 7449600047)) (node (lf 51132995624981) (lf 8412724213885960978504) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 1103509463061299236) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645083369476) (lf 116556688949259) (lf 1044946176573243466) (lf 10182981059645083369476)) (node (lf 102816351084699) (lf 102261695397940) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 981901275455766612) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303889002688) (lf 1130531062570352702) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 2080595991) (lf 864776896133988380) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 16643981364) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 1035951066711900256) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 999900281473581064) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597587) (lf 3424615) (lf 6272586621870053474326) (lf 1597587)) (node (lf 1400875) (lf 1008916274136809512) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 954868682575216704) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826438324327) (lf 138001058529300) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302673) (lf 105557411659787) (lf 999900283486847014) (lf 1302673)) (node (lf 11215841098488869093392) (lf 900814489246040108) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9002984002601856041108) (lf 981901273039798348) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693419988264583256) (lf 1130525563401519142) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1515671) (lf 119855223881739) (lf 8781695118660283990078) (lf 1515671)) (node (lf 4362592287) (lf 1008916274136809524) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 136353669906516) (lf 15101305045) (lf 15101305045)) (node (lf 3211529) (lf 1103509466953613406) (lf 3211529) (lf 3211529))) (node (node (lf 1302685) (lf 981870486714155036) (lf 1302685) (lf 1302685)) (node (lf 8412670170696942895236) (lf 8265042167208377647162) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041039229092) (lf 136354877866086) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522871) (lf 8560262102494514708488) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074084997) (lf 3391859) (lf 7010555466210603302938) (lf 11074084997)) (node (lf 24741897609229) (lf 1117009263874179112) (lf 24741897609229) (lf 24741897609229)) (node (lf 1827023) (lf 1008911878103760960) (lf 1827023) (lf 1827023)) (node (lf 974947) (lf 1130517865746268182) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 12483387450) (lf 1071957877793341482) (lf 5436219409)) (node (lf 417827) (lf 8265096202707324796972) (lf 417827) (lf 417827)) (node (lf 66526963769429) (lf 14630469708) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007707) (lf 1130534359763107882) (lf 1007707) (lf 1007707))) (node (node (lf 85231410240267290920763402) (lf 1032203) (lf 8781695125257353756746) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 1026937269984591924) (lf 175926223028272) (lf 175926223028272)) (node (lf 123160269373646) (lf 1117018059967332438) (lf 123160269373646) (lf 123160269373646)) (node (lf 3178773) (lf 8559955857719852957704) (lf 3178773) (lf 3178773))) (node (node (lf 3422904355) (lf 8412697168098940895260) (lf 3422904355) (lf 3422904355)) (node (lf 57730333745221) (lf 954865384040333370) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 1130485978969063432) (lf 15638257831) (lf 15638257831)) (node (lf 3227973) (lf 8781316788803793485836) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79791760605864921497911300) (lf 3473789) (lf 7969759141945038684196) (lf 79791760605864921497911300)) (node (lf 6936768500368374268044) (lf 15301640232) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229322158224) (lf 954873077937373256) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023635) (lf 1130534358689366042) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 123154631229516) (lf 8560226095687728234544) (lf 10403094675)) (node (lf 1396180759832051734) (lf 981879285223211052) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 1794139) (lf 136347495776332) (lf 1794139) (lf 1794139)) (node (lf 2007277) (lf 138001461477438) (lf 2007277) (lf 2007277))) (node (node (lf 1286173) (lf 864776894657495068) (lf 1286173) (lf 1286173)) (node (lf 6644392003) (lf 1117012562409111604) (lf 6644392003) (lf 6644392003)) (node (lf 15101305041) (lf 1008926171754922074) (lf 15101305041) (lf 15101305041)) (node (lf 3440925) (lf 7231871349203642138632) (lf 3440925) (lf 3440925))) (node (node (lf 55528357437477) (lf 864785690750451752) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564270217) (lf 1026922978078392378) (lf 14564270217) (lf 14564270217)) (node (lf 57731139051561) (lf 1130517864806744072) (lf 57731139051561) (lf 57731139051561)) (node (lf 3277139) (lf 7969786150348663422988) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 286739) (lf 3408225) (lf 8191147083631627206676) (lf 286739)) (node (lf 126455515504802) (lf 102261695397928) (lf 126455515504802) (lf 126455515504802)) (node (lf 119860593516682) (lf 1026926274868248640) (lf 119860593516682) (lf 119860593516682)) (node (lf 109412288167125515646877738) (lf 1130507969470382092) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 6346382602072256233604) (lf 85770362912779) (lf 828755801064947750) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 837764093791649836) (lf 16040468655) (lf 16040468655)) (node (lf 48933972254741) (lf 1008916276150272072) (lf 48933972254741) (lf 48933972254741)) (node (lf 991351) (lf 1103478676869480486) (lf 991351) (lf 991351))) (node (node (lf 10537312389) (lf 9329000534) (lf 1071971072872398928) (lf 10537312389)) (node (lf 9224218816401005428890) (lf 105558217064500) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241869909) (lf 123159530176596) (lf 6241869909) (lf 6241869909)) (node (lf 3227907) (lf 1130517869235929162) (lf 3227907) (lf 3227907))) (node (node (lf 6375596055) (lf 8486367050803601473564) (lf 6375596055) (lf 6375596055)) (node (lf 97926681115941660810297348) (lf 7822284280641524072506) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 55531981545509) (lf 1117015860944126048) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211569) (lf 8191210127429340741640) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3391851) (lf 7969786155846221561878) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 119852807847976) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6376005711) (lf 105560230510656) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538449985582) (lf 1130525562193559572) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1433739) (lf 9328754740) (lf 7674728331454972461094) (lf 1433739)) (node (lf 106114751766673) (lf 109962706092076) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775720983) (lf 14227767372) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303956185305) (lf 1130534359494672422) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1777813) (lf 1117015860944044039) (lf 8191291225207982391364) (lf 1777813)) (node (lf 8523341883) (lf 116553870311476) (lf 8523341883) (lf 8523341883)) (node (lf 53332690034775) (lf 1035947767908483158) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326217) (lf 1130534363923857512) (lf 3326217) (lf 3326217))) (node (node (lf 1286289) (lf 10469605404) (lf 1286289) (lf 1286289)) (node (lf 15503794371) (lf 9150485882748046737466) (lf 15503794371) (lf 15503794371)) (node (lf 1892455) (lf 136347898544234) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 6051198665889813790732) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 8560145018799807512602) (lf 13221601413)) (node (lf 11068262641749675245580) (lf 125351037157416) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53331750395977) (lf 126456722931776) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007699) (lf 1130493676758532122) (lf 1007699) (lf 1007699))) (node (node (lf 14026940557) (lf 12886040640) (lf 936849889374634032) (lf 14026940557)) (node (lf 102266595197074) (lf 954857687458938924) (lf 102266595197074) (lf 102266595197074)) (node (lf 12691900407449987481672) (lf 1035951066443415628) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1007725) (lf 1130507971886301232) (lf 1007725) (lf 1007725))) (node (node (lf 120407194837147) (lf 85767007567900) (lf 8560289168072744091736) (lf 120407194837147)) (node (lf 106115691389105) (lf 116556688949300) (lf 106115691389105) (lf 106115691389105)) (node (lf 123160269275294) (lf 126452293746774) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162391) (lf 6125057697579801018376) (lf 3162391) (lf 3162391))) (node (node (lf 12013838499) (lf 8486511165991677591580) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852041) (lf 12482953274) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 1103473177297993736) (lf 16040911015) (lf 16040911015)) (node (lf 3162443) (lf 7010456379322219577356) (lf 3162443) (lf 3162443)))) (node (node (node (lf 109960827576452) (lf 3383707) (lf 7969786163542802956324) (lf 109960827576452)) (node (lf 8707709974640019669132) (lf 868392) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 116561655005256) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 792723702222815268) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 9329000524) (lf 909831590682116158) (lf 12013723795)) (node (lf 1531963) (lf 9150593961442522431532) (lf 1531963) (lf 1531963)) (node (lf 51133398212635) (lf 136347898544204) (lf 51133398212635) (lf 51133398212635)) (node (lf 1941693) (lf 138002669437008) (lf 1941693) (lf 1941693))) (node (node (lf 1279072873654468620) (lf 85767678754844) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 15235326147) (lf 15033172020) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 1035947768177016922) (lf 6913040483) (lf 6913040483)) (node (lf 3260709) (lf 6494019600652427411464) (lf 3260709) (lf 3260709))) (node (node (lf 88255274378863047984037892) (lf 1008900880973791272) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668906181) (lf 102263037968442) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608659657) (lf 1103512759717183496) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490133) (lf 936849886958714892) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 1044936278552674324) (lf 1138821)) (node (lf 26940786663433) (lf 1008911876090232872) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132727140427) (lf 1116998268757835840) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315742797) (lf 1103509461450686476) (lf 7315742797) (lf 7315742797))) (node (node (lf 774704907278172292) (lf 327691) (lf 7969786164642314584102) (lf 774704907278172292)) (node (lf 12819226791) (lf 837764097147093036) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726246480931749908) (lf 1026930674659786824) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986798679) (lf 138001058676774) (lf 7986798679) (lf 7986798679))) (node (node (lf 954848892909928580) (lf 8456421387) (lf 1044957171689521246) (lf 954848892909928580)) (node (lf 12685107357) (lf 1035933474257109044) (lf 12685107357) (lf 12685107357)) (node (lf 6510321741) (lf 1026937270387376212) (lf 6510321741) (lf 6510321741)) (node (lf 3318163) (lf 1130531063375659082) (lf 3318163) (lf 3318163))) (node (node (lf 1564831) (lf 900805692481929244) (lf 1564831) (lf 1564831)) (node (lf 125908377182403) (lf 8486367067296275890234) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076773038304280612) (lf 1117015861346893920) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391797) (lf 7969876220142187741192) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3539307) (lf 1044936278686892054) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 136347495530536) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 8486484164185122619456) (lf 7449862223) (lf 7449862223)) (node (lf 16040902830) (lf 1130488178931875862) (lf 16040902830) (lf 16040902830))) (node (node (lf 1695919) (lf 425995) (lf 8781623047872106397734) (lf 1695919)) (node (lf 864788446912544912) (lf 981879282807177260) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1777753) (lf 125351037157452) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 1130507971483648042) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1777801) (lf 15301959780) (lf 8560262135479863541828) (lf 1777801)) (node (lf 106115691405471) (lf 125351037075508) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825498701855) (lf 1026943867054456918) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260685) (lf 6493884492663606050824) (lf 3260685) (lf 3260685))) (node (node (lf 15101075613) (lf 954848890023739420) (lf 15101075613) (lf 15101075613)) (node (lf 126457663258818) (lf 102261695545402) (lf 126457663258818) (lf 126457663258818)) (node (lf 13208400242012188368994) (lf 138000118751274) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3408193) (lf 828743704692031500) (lf 3408193) (lf 3408193)))) (node (node (node (lf 73735) (lf 3506553) (lf 6272640672762163413028) (lf 73735)) (node (lf 97318390292621) (lf 1008926169741606952) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502292496) (lf 136352327729216) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 679987) (lf 134702523695130) (lf 679987) (lf 679987))) (node (node (lf 1450129) (lf 1008916274136809483) (lf 1071957878195994672) (lf 1450129)) (node (lf 1387172460461588500) (lf 94565114232876) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 136903762026697) (lf 123153758814284) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105595) (lf 1130517867491098672) (lf 2105595) (lf 2105595))) (node (node (lf 102815008776339) (lf 10469310492) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953559217) (lf 7114244148) (lf 12953559217) (lf 12953559217)) (node (lf 53332690018385) (lf 16643981398) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326231) (lf 7010501413119470108680) (lf 3326231) (lf 3326231))) (node (node (lf 15235080355) (lf 125354795368476) (lf 15235080355) (lf 15235080355)) (node (lf 14027399365) (lf 981886980462428218) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 1130500272620437512) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391821) (lf 7969732107153134878732) (lf 3391821) (lf 3391821)))) (node (node (node (lf 352267) (lf 3506559) (lf 855785095276511268) (lf 352267)) (node (lf 3288719399) (lf 136347898544168) (lf 3288719399) (lf 3288719399)) (node (lf 102157552558725185994768402) (lf 109958277021768) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9224480056518695862450) (lf 138001058660388) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7748434236364146507923) (lf 116554004594699) (lf 1044939579503476798) (lf 7748434236364146507923)) (node (lf 11585104751532957909034) (lf 9150611975841031946284) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357961290) (lf 1035944469373567060) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 69826975227967) (lf 134705745166440) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10537361549) (lf 10469408796) (lf 10537361549) (lf 10537361549)) (node (lf 14161633475) (lf 15301640244) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 1117012562409242714) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 7674638242969750470664) (lf 3227943) (lf 3227943))) (node (node (lf 125355869642914) (lf 94566456066088) (lf 125355869642914) (lf 125355869642914)) (node (lf 8560262142083443753096) (lf 900825483691229248) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108541542600) (lf 666609718919331852) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490135) (lf 8191264172823892541452) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204363) (lf 3506533) (lf 7969930269934786052116) (lf 1204363)) (node (lf 57727649128485) (lf 105561572507688) (lf 57727649128485) (lf 57727649128485)) (node (lf 42336231399437) (lf 8265096213702441074752) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 1130494775867523092) (lf 7315497005) (lf 7315497005))) (node (node (lf 647199) (lf 11543085063) (lf 882806693175001126) (lf 647199)) (node (lf 1450033) (lf 105564659515436) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 109959619362888) (lf 119311307415701) (lf 119311307415701)) (node (lf 16645021926) (lf 1103496269055787046) (lf 16645021926) (lf 16645021926))) (node (node (lf 10604437650) (lf 119856096428122) (lf 7969876249829001691198) (lf 10604437650)) (node (lf 1564735) (lf 105561572507700) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 1035944470984310868) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 1103509466014089296) (lf 3514795) (lf 3514795))) (node (node (lf 14966579355) (lf 8412616103305648078876) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 864793391492759610) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474425541) (lf 125352782151780) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522869) (lf 7969930263337716285448) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 6493992588950267789338) (lf 4630683653)) (node (lf 837765199679471754) (lf 1008922871206674472) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040730831) (lf 8412724209487914467392) (lf 16040730831) (lf 16040730831)) (node (lf 131407076245678) (lf 1130500273559961622) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3288473613) (lf 102263910137914) (lf 7969786166841337839658) (lf 3288473613)) (node (lf 434227) (lf 1116987273641558060) (lf 434227) (lf 434227)) (node (lf 53332287348809) (lf 8456421452) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445854496202495295672) (lf 1130522265135022122) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1269787) (lf 1138794) (lf 8191291228506517274698) (lf 1269787)) (node (lf 864796144299262110) (lf 8456339508) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 105784551419033653416149022) (lf 1117015860944044118) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244303) (lf 6124985639985762959368) (lf 3244303) (lf 3244303))) (node (node (lf 1335331) (lf 1026906483659030556) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 954865381355978810) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 138003608412254) (lf 16040927463) (lf 16040927463)) (node (lf 3522881) (lf 7674512144379207122956) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40134925950981) (lf 3375485) (lf 8560036937906308562980) (lf 40134925950981)) (node (lf 103915728511141) (lf 1026943867054456872) (lf 103915728511141) (lf 103915728511141)) (node (lf 123159329751240) (lf 109956934762568) (lf 123159329751240) (lf 123159329751240)) (node (lf 2007267) (lf 1130514567479771162) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 5771984907) (lf 7674728336952530599984) (lf 1543675923)) (node (lf 4228177943) (lf 8265123224305089069100) (lf 4228177943) (lf 4228177943)) (node (lf 15101272265) (lf 125352782102604) (lf 15101272265) (lf 15101272265)) (node (lf 2105589) (lf 1130531061630828592) (lf 2105589) (lf 2105589))) (node (node (lf 8043492070650799079562) (lf 7822194192156302082076) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1597507) (lf 1008926169741606964) (lf 1597507) (lf 1597507)) (node (lf 1585320401323098192) (lf 8486511200076538052698) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3277083) (lf 8560027915313891016712) (lf 3277083) (lf 3277083))) (node (node (lf 1351717) (lf 85770363551772) (lf 1351717) (lf 1351717)) (node (lf 14564335817) (lf 123157785346106) (lf 14564335817) (lf 14564335817)) (node (lf 66527500754985) (lf 1130507969201946632) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211601) (lf 7010528436916257636364) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1400971) (lf 900805692213133323) (lf 1044936279626416164) (lf 1400971)) (node (lf 4228243499) (lf 94563771777068) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 8265123239698251857992) (lf 14698569923) (lf 14698569923)) (node (lf 958517) (lf 1103496268921569316) (lf 958517) (lf 958517))) (node (node (lf 46732801187861) (lf 116557561544788) (lf 972885284000301124) (lf 46732801187861)) (node (lf 105016045559979) (lf 1116987273641803820) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825607806998102042) (lf 8265123246295321624660) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902398014) (lf 1130514569895690302) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12684861581) (lf 837755301054070812) (lf 12684861581) (lf 12684861581)) (node (lf 55531042021443) (lf 126452293746740) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789635) (lf 1026943867457142880) (lf 15369789635) (lf 15369789635)) (node (lf 3522857) (lf 855785093397463048) (lf 3522857) (lf 3522857))) (node (node (lf 1368103) (lf 123151745187880) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 8412616123096857378880) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030211084363) (lf 1103472078054785036) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359067) (lf 6494001592850987663380) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548869) (lf 3162463) (lf 828759098391920660) (lf 548869)) (node (lf 126455515504802) (lf 864793387331960872) (lf 126455515504802) (lf 126455515504802)) (node (lf 99740291233317385788735498) (lf 105558888251456) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 1103478675124649996) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 85771235967004) (lf 8191327236412815376420) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 1116987273641361452) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 1008916274808094792) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523817079) (lf 1130534359360454692) (lf 8523817079) (lf 8523817079))) (node (node (lf 10537312403) (lf 119852807929867) (lf 972891881070067792) (lf 10537312403)) (node (lf 9224227824150620029098) (lf 12482723892) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224362949183415074970) (lf 8412724220483030745172) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3187075) (lf 1130534361105285182) (lf 3187075) (lf 3187075))) (node (node (lf 4228112411) (lf 8043645193033766928412) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021381) (lf 1032244) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731139264581) (lf 126458870415456) (lf 57731139264581) (lf 57731139264581)) (node (lf 3326251) (lf 1044936277747367944) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597603) (lf 3457383) (lf 6272631657866327261206) (lf 1597603)) (node (lf 58827831877675) (lf 1026930672914726952) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939109294114897932) (lf 981890277923536960) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826438324303) (lf 1130507970007253012) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433745) (lf 105562444922932) (lf 1044936279760633894) (lf 1433745)) (node (lf 11215908654132681342992) (lf 8043681230626878980140) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002017000365523092) (lf 1008922871206674508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693419988130267224) (lf 1103509463195516966) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1777815) (lf 119856096591962) (lf 7674755369545411149892) (lf 1777815)) (node (lf 8523358271) (lf 1026930672914726964) (lf 8523358271) (lf 8523358271)) (node (lf 15101304989) (lf 14228111444) (lf 15101304989) (lf 15101304989)) (node (lf 3227913) (lf 1071978764957499486) (lf 3227913) (lf 3227913))) (node (node (lf 12953313437) (lf 1008892084881031196) (lf 12953313437) (lf 12953313437)) (node (lf 1026937276495052932) (lf 8486403096093294919738) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9003056068993060733092) (lf 15436071014) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359035) (lf 8781623031379431981064) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3424627) (lf 855785094605422618) (lf 13221568645)) (node (lf 59926403964965) (lf 116556688949288) (lf 59926403964965) (lf 59926403964965)) (node (lf 1958095) (lf 1026926275271098432) (lf 1958095) (lf 1958095)) (node (lf 974931) (lf 1130525562327777302) (lf 974931) (lf 974931))) (node (node (lf 9731940489) (lf 1116994971498381370) (lf 7674728333653995716650) (lf 9731940489)) (node (lf 417811) (lf 8486457131592242069548) (lf 417811) (lf 417811)) (node (lf 66526426865737) (lf 1117012562409111628) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007675) (lf 134702523875376) (lf 1007675) (lf 1007675))) (node (node (lf 85232590831888008332066826) (lf 1138814) (lf 8191327260602071187536) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 116555346772020) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708908190) (lf 125352782102614) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195157) (lf 7231799291609604079624) (lf 3195157) (lf 3195157))) (node (node (lf 6644129827) (lf 981870487788011548) (lf 6644129827) (lf 6644129827)) (node (lf 48933166948361) (lf 981886979388653626) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911075) (lf 1130488177992351752) (lf 16040911075) (lf 16040911075)) (node (lf 3260741) (lf 6272568601973985820684) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740205152082650513412) (lf 3506557) (lf 828759099465662500) (lf 9740205152082650513412)) (node (lf 8707709976289488486564) (lf 1117018059967332392) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123159329702032) (lf 8265096218100487585864) (lf 123159329702032) (lf 123159329702032)) (node (lf 2023603) (lf 1103473179177041956) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 125351037075467) (lf 8191327243009885143088) (lf 12013707411)) (node (lf 1396180759026647062) (lf 8412724198492798189612) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 52233044189211) (lf 8456585292) (lf 52233044189211) (lf 52233044189211)) (node (lf 2007261) (lf 134703329247300) (lf 2007261) (lf 2007261))) (node (node (lf 15944730714125) (lf 900805692213329948) (lf 15944730714125) (lf 15944730714125)) (node (lf 1614019) (lf 119855223881780) (lf 1614019) (lf 1614019)) (node (lf 15101272273) (lf 1026940568922259546) (lf 15101272273) (lf 15101272273)) (node (lf 3473693) (lf 7969741112153366380552) (lf 3473693) (lf 3473693))) (node (node (lf 55528894308389) (lf 900814488306286632) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638012041) (lf 1035930177333149754) (lf 15638012041) (lf 15638012041)) (node (lf 66527500509225) (lf 1103500665089097736) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375445) (lf 855785093665898508) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548883) (lf 3440993) (lf 8560081965106489327636) (lf 548883)) (node (lf 26940786663461) (lf 12482723880) (lf 26940786663461) (lf 26940786663461)) (node (lf 119860392116362) (lf 1035933474257207360) (lf 119860392116362) (lf 119860392116362)) (node (lf 109412288176132714901618730) (lf 1130514566540247052) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 702640716170477700) (lf 9328754728) (lf 828759099599880230) (lf 702640716170477700)) (node (lf 11745452199) (lf 7822257251347178405932) (lf 11745452199) (lf 11745452199)) (node (lf 51132995510293) (lf 8486529204579442917448) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523800679) (lf 1130500274633703462) (lf 8523800679) (lf 8523800679))) (node (node (lf 14295474325) (lf 704523) (lf 999917876880851032) (lf 14295474325)) (node (lf 9224227823600260169882) (lf 105558888153140) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241869901) (lf 9150593983432754987092) (lf 6241869901) (lf 6241869901)) (node (lf 3252619) (lf 1130522267282505802) (lf 3252619) (lf 3252619))) (node (node (lf 6375858207) (lf 864776897476165660) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115943859833552900) (lf 8043645209526441345082) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 59930430971941) (lf 123153758896224) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244337) (lf 8560145008904202862600) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3441003) (lf 8191147084731138834454) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 123151745384488) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 12885606464) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538181550126) (lf 1103509461987557396) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695883) (lf 116553870114827) (lf 7969876236634862157862) (lf 1695883)) (node (lf 864788446912544912) (lf 900814491930394668) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641470487) (lf 1117009263874179148) (lf 52232641470487) (lf 52232641470487)) (node (lf 141303956185273) (lf 1103478677137915946) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416360585) (lf 1117015860944044043) (lf 8560226106682844512324) (lf 12416360585)) (node (lf 69823216705567) (lf 5771984948) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701915) (lf 119853881704534) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178765) (lf 5460866824533992112136) (lf 3178765) (lf 3178765))) (node (node (lf 1581213) (lf 954848888681562140) (lf 1581213) (lf 1581213)) (node (lf 15503843529) (lf 102260353368122) (lf 15503843529) (lf 15503843529)) (node (lf 61029942616103) (lf 16644030584) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522875) (lf 6124985642184786214924) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 7674728324857902694426) (lf 11074183301)) (node (lf 11068532857727317475340) (lf 126450683002920) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750395921) (lf 1035933475868033088) (lf 53331750395921) (lf 53331750395921)) (node (lf 1007667) (lf 1130494776270176282) (lf 1007667) (lf 1007667))) (node (node (lf 1187977) (lf 1116998268757737479) (lf 972878686393663536) (lf 1187977)) (node (lf 1387172460461703204) (lf 981879282807259180) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123709622493385) (lf 123152416637004) (lf 123709622493385) (lf 123709622493385)) (node (lf 1007709) (lf 1103489672657010736) (lf 1007709) (lf 1007709))) (node (node (lf 102814874558611) (lf 954848888546983964) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575609) (lf 119852807929908) (lf 12953575609) (lf 12953575609)) (node (lf 122610177917086) (lf 868438) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211543) (lf 6272631650169745866760) (lf 3211543) (lf 3211543))) (node (node (lf 15235063971) (lf 1008892085552283676) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874249) (lf 1116994970223034426) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 1130494775062216712) (lf 16577781927) (lf 16577781927)) (node (lf 3195211) (lf 7453178237092054122508) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1138699) (lf 3408255) (lf 8191147092427720228900) (lf 1138699)) (node (lf 8707709976289488437388) (lf 8456585256) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 9150539933640156676168) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 1103478676735262756) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 622603) (lf 936853188446388286) (lf 14161207443)) (node (lf 34638576115739) (lf 1008900882987483180) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909905947) (lf 981901273039814740) (lf 52232909905947) (lf 52232909905947)) (node (lf 1810621) (lf 134704671424600) (lf 1810621) (lf 1810621))) (node (node (lf 10478164980977407000588) (lf 981870486713958428) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663171) (lf 1117015860944044084) (lf 1663171) (lf 1663171)) (node (lf 7181475939) (lf 126458467762266) (lf 7181475939) (lf 7181475939)) (node (lf 3309861) (lf 828759097586614280) (lf 3309861) (lf 3309861))) (node (node (lf 125905692565667) (lf 94565113888808) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595131529) (lf 136351925076026) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 1130534357481406472) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539285) (lf 1044936278015803404) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 7674728321559367811092) (lf 1204357)) (node (lf 57727649128487) (lf 1026926274868150312) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162635) (lf 105561572606016) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742765) (lf 1130534357749841932) (lf 7315742765) (lf 7315742765))) (node (node (lf 253969) (lf 1138728) (lf 8191147093527231856678) (lf 253969)) (node (lf 16040452263) (lf 864785691555921964) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400518164) (lf 126457259802696) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974951) (lf 1130507971215212582) (lf 974951) (lf 974951))) (node (node (lf 1237015) (lf 1008926172627337306) (lf 1071978769453793374) (lf 1237015)) (node (lf 12953559213) (lf 105560230330420) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 125358553464916) (lf 6510321693) (lf 6510321693)) (node (lf 3326211) (lf 1130534361910591562) (lf 3326211) (lf 3326211))) (node (node (lf 1826975) (lf 7822320292945868685340) (lf 1826975) (lf 1826975)) (node (lf 125908377215173) (lf 864793390150582330) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678058756990325784612) (lf 126459138850916) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3424565) (lf 8191237149027105013768) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 1071957876451164182) (lf 2483134469)) (node (lf 783720904639398026) (lf 8456339496) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448523) (lf 981890278997311552) (lf 14027448523) (lf 14027448523)) (node (lf 131407076245678) (lf 1130493676490096662) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 927837191354318986) (lf 1138740) (lf 8781695105466144456742) (lf 927837191354318986)) (node (lf 105564995960976) (lf 1026915279751970860) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332287348821) (lf 7114244172) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854497302812360888) (lf 1130511270018580522) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1777849) (lf 15435874315) (lf 8781623064364780814404) (lf 1777849)) (node (lf 864796144299262110) (lf 7114162228) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825364451415) (lf 1035951066443415638) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326221) (lf 7231754255613330292744) (lf 3326221) (lf 3326221))) (node (node (lf 1843345) (lf 116558702215196) (lf 1843345) (lf 1843345)) (node (lf 15436677314) (lf 12482871354) (lf 15436677314) (lf 15436677314)) (node (lf 108203214782563847118798886) (lf 138000521404464) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440961) (lf 7010429357724455305228) (lf 3440961) (lf 3440961)))) (node (node (node (lf 188423) (lf 3539321) (lf 6494001601647080685604) (lf 188423)) (node (lf 103915460059301) (lf 119853881704488) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396644407632502259728) (lf 12885934144) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 111830139851395718072385586) (lf 138001058578458) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1712273) (lf 13422911560) (lf 7453340386469849055280) (lf 1712273)) (node (lf 4228276263) (lf 11543429164) (lf 4228276263) (lf 4228276263)) (node (lf 14564368585) (lf 125351439925324) (lf 14564368585) (lf 14564368585)) (node (lf 2056429) (lf 1103500667773452336) (lf 2056429) (lf 2056429))) (node (node (lf 120409073901723) (lf 85770363011100) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526449) (lf 704564) (lf 12953526449) (lf 12953526449)) (node (lf 12986944728738600517712) (lf 1032278) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162395) (lf 7231862342004387381256) (lf 3162395) (lf 3162395))) (node (node (lf 12013887651) (lf 126454307012636) (lf 12013887651) (lf 12013887651)) (node (lf 14564270277) (lf 119859250413626) (lf 14564270277) (lf 14564270277)) (node (lf 57731273498697) (lf 134702523547656) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457357) (lf 6272640659568023879692) (lf 3457357) (lf 3457357)))) (node (node (node (lf 614411) (lf 3539327) (lf 936849888569327652) (lf 614411)) (node (lf 4228259887) (lf 864785690750517292) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 13422477384) (lf 14698586323) (lf 14698586323)) (node (lf 991349) (lf 1130507971080994852) (lf 991349) (lf 991349))) (node (node (lf 1220629) (lf 981901273039798283) (lf 1071961177267748926) (lf 1220629)) (node (lf 11585104751532957909018) (lf 1026915281496997932) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357961242) (lf 116555346788436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69826438225983) (lf 138004280049768) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 86322065875085) (lf 7084387479601361141788) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 1117018059967332404) (lf 15235375299) (lf 15235375299)) (node (lf 7181459523) (lf 119855224012890) (lf 7181459523) (lf 7181459523)) (node (lf 3309863) (lf 7969786148149640167432) (lf 3309863) (lf 3309863))) (node (node (lf 125355399856260) (lf 105557411659816) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663051) (lf 900825484362317888) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 1130484879725854732) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178841) (lf 8191327223218675843084) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335435) (lf 3539301) (lf 8191291198819703324692) (lf 1335435)) (node (lf 57727112224777) (lf 109956263641128) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 8412670166292385923136) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 1130496974890811412) (lf 15906676909) (lf 15906676909))) (node (node (lf 647215) (lf 11543085067) (lf 909828290939273254) (lf 647215)) (node (lf 26941189365801) (lf 864785694911365164) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510330671253) (lf 136352864600136) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 1130517866820010022) (lf 2039929) (lf 2039929))) (node (node (lf 1237141) (lf 14630469643) (lf 8560199081786545356862) (lf 1237141)) (node (lf 4362592315) (lf 109956263641140) (lf 4362592315) (lf 4362592315)) (node (lf 15101305051) (lf 14227947604) (lf 15101305051) (lf 15101305051)) (node (lf 3547567) (lf 1130534362313244752) (lf 3547567) (lf 3547567))) (node (node (lf 12819095703) (lf 109961632350236) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276696404162) (lf 900822185156345914) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108474179749) (lf 136354743648356) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359031) (lf 8191291192222633558024) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3342703) (lf 6272640667264605274138) (lf 4630814725)) (node (lf 1417261) (lf 1026937269984591912) (lf 1417261) (lf 1417261)) (node (lf 1695947) (lf 1008911876761583680) (lf 1695947) (lf 1695947)) (node (lf 958563) (lf 138001058545686) (lf 958563) (lf 958563))) (node (node (lf 5435957261) (lf 981886982677020730) (lf 936849888971980842) (lf 5435957261)) (node (lf 3959857203) (lf 94566456328236) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 1008926169741606988) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 1130525563669954602) (lf 2056315) (lf 2056315))) (node (node (lf 50029725442067) (lf 9329164394) (lf 8560262138778398425162) (lf 50029725442067)) (node (lf 105565935485086) (lf 116554004594740) (lf 105565935485086) (lf 105565935485086)) (node (lf 105785658228184424664121374) (lf 123153758814294) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260687) (lf 6493920521460625080328) (lf 3260687) (lf 3260687))) (node (node (lf 2617548835) (lf 85769021210652) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 8265096210403906191418) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407277777063) (lf 1103458883646619656) (lf 131407277777063) (lf 131407277777063)) (node (lf 3547567) (lf 7969660049559096819724) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 828755800930730020) (lf 40134926016521)) (node (lf 97318390243469) (lf 123152416636968) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322158224) (lf 1008916274136842312) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007219) (lf 1130517866014703642) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 119852807847947) (lf 7969876242132420296752) (lf 1812111379)) (node (lf 7986470935) (lf 981879283881033772) (lf 7986470935) (lf 7986470935)) (node (lf 16711950553) (lf 15435874380) (lf 16711950553) (lf 16711950553)) (node (lf 2105581) (lf 1103512762401538096) (lf 2105581) (lf 2105581))) (node (node (lf 8043618172539944263818) (lf 8043555121041219354652) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5033730115) (lf 1026940568519524404) (lf 5033730115) (lf 5033730115)) (node (lf 15101321433) (lf 1008926170412744794) (lf 15101321433) (lf 15101321433)) (node (lf 3293467) (lf 6494001586253917896712) (lf 3293467) (lf 3293467))) (node (node (lf 29140078338083) (lf 136349911810076) (lf 29140078338083) (lf 29140078338083)) (node (lf 15638077641) (lf 1008908579568877626) (lf 15638077641) (lf 15638077641)) (node (lf 57731273269289) (lf 1103489669972656136) (lf 57731273269289) (lf 57731273269289)) (node (lf 3244369) (lf 7453250294686092181516) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1663115) (lf 85767007469579) (lf 1071957877390688292) (lf 1663115)) (node (lf 7449468971) (lf 981879282806980652) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 981894677043822664) (lf 14698569875) (lf 14698569875)) (node (lf 2040053) (lf 1130517866685792292) (lf 2040053) (lf 2040053))) (node (node (lf 46732801122309) (lf 14227767307) (lf 1044942878038360132) (lf 46732801122309)) (node (lf 105015911276715) (lf 94566456573996) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245001371) (lf 8486484175180238897236) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249018081) (lf 1130517868430622782) (lf 17249018081) (lf 17249018081))) (node (node (lf 14832345229) (lf 7379562406379015110684) (lf 14832345229) (lf 14832345229)) (node (lf 46734412161093) (lf 868404) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789603) (lf 125359358771296) (lf 15369789603) (lf 15369789603)) (node (lf 3162411) (lf 882806691161735176) (lf 3162411) (lf 3162411))) (node (node (lf 6912548903) (lf 7113965608) (lf 6912548903) (lf 6912548903)) (node (lf 58829979607107) (lf 900825485704495168) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030211084331) (lf 1130493675819008012) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391835) (lf 828753600833699860) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p35686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x216c3924ef79dee27c295dce510c0e397277bd24d24323a541078215042e39d46ed8ef7019e011495cc3e700d946168c28dc68a77050c29d8e60a56f112431c52b5887a02da959c431252d4ac610d8e68a55f0a6431c52a78cfa4a9a956c6cb05d20ce2955c0b30c714aa62148638a54f0afc94951ada35e46b2952c22b014248f43c0477f90b21dfa735c8570d4537fe7358dff1c094a6e36491af1d711c1e02c827901421ce4383878b0d964a6a951c84b0ee94a8606080bd1b814a7e10782151b9539ae12482431cd51c9e4258726a50b016410a9284a53b181c74d529b86720d0c15452998d9210cc94bd1af1d354a5606280a0a5270b3c8ec82f6a52321b43d3528f81660d02946c6c9251701fc2065289a3da1a8a3c6c7810f1a0a92943c4ad1a5d37fe1208dfea50b00bc030528390b61cc2940d211054945d632b86d322ea210a93fc7210df949f633b872123dd49ee9398f1aa44f165432b9227102949e6066924980960232902c077240a01640cf92731d7e1b2c0c49249033e49cc75f84f1031201dc02c870b01424816060870f82463742385c23f00ee0164365873b0e7a1c2c38787590f9e1dd4101800d002248141a08147080202b40b280830126381293bc07500b2070c934822b0ee6216c3c0527580b249a2939c44524c946b674d8de124d203048d652718e722164397526f80f20104046526d8db61b6402080430301499e21b9266a4d71cf405052698386080a933c0790d921032932c6c90a9d498e011823ca4c30a4411e525f8d9210cc92ed1af1da1485603d9214801301d412180bd0011496e8d78e5c854f0a9c2178de48f1b216c3c6525980fe10dc05b524d832a49323a8c84b0ea11e463a8884b0e790a9e13c925501421d0415387158e2a1e42004c2790d920a8c909878b0012015c3838e3b0efe46bc11586071c85495e03980751ca1495606280c11bc9494e72881851c75483603c817924191d3642c874ca4a3079c542520f80c202849078722a49f0a54102475d90761d72926c2952461492e1488340a493484c1a18338a45701e40474771a4561dc2923c175246d49162f681f6a48721643b8524190b61d6291fc6db0dae1b2c135826f00fa0a440e5823ca47b216c39d523b832a48e6365828b06a20cf291bc6cb0d9248d603d815ea4671c1c3918060a4631b2c1a0522f833647d2916c74d24572164391522990b61d1a913c86d1085489638a8776a44704cc6f7522190de20b6430882ca43f1ddc05087150e8148763658338a42b1b2c3649214a437460c79441fba4323be20fac1f5003207ea90cc6cb069e0ce290bc54f1e5148560758162a4270a8c908c0a10f16483e42c8738a41b0124046520b8d9210c4904d1af1e2d481e3658195068148163659203814a029c1a05201852a47fe0e48204a3fb0d9c1db51fb8036009c0f943eb808e0faa8fcc68f23ef1bec390c86b0e42217642e86d2a3eb1b2c36491f380f6058a3d2c4450a9d0cee222856886730cec05883388e3f1c7c3d2471985ee1e9c3d487210e321e4c42687a1059e1a8c10982e2a3b347643d341d583a6075433a51f18cfe13542f786b48e3b1c7442a51ef8d0e47728e5d1cb0f4d47b642791eb90c21e5238dc8510e361edc1a351e98d2a12ca8efc0b50a99156e369855b23be217a8f3c1cf0051479639087b2a3c71a4c37e51e18f661e7e436879ea3bf218440651dd8d821bf23cbc79706921c6c3db51db90d647664368792a3af0b448d2c6d3234a1e5a8eac6770d49474e15e81ff05c5211e4238656a3a31d943f5c8530fd51ff63fe886d0ec1473e3f391cd90da1ff28e5c86d1099472625987e70fe321b43f851c78d960c2418582c9046d47163b291c390a61e5a8e0c291046946fe1478236a37b1a842ab846790a2214c407445d88ba02a423351bb8d02168c37584a0a3731a4c19382e2a36f19ec25c846b092146d600b8025074146ce0e681cb0a8d46c6184854700fa072c148823684af072c12b8234a35f01fc21f836f08211af637f86bca35b0a943b888590f150c3636583130619151e365830c834311140d085468ea720ec3a945c1876a16ee2dd85c10ce946ae0578028a35319e42cd91a78da620648d2c85310c5073e0e681cf0ce9468e21f83b2a3431ad434d83baa33f112405b519d8e021af28cdc69b0d7511562158454900f216440351998cfe1af28cbc561087611928cac2b7232702c40dd51918d962fb28c7c5fb0bea1a6c35c86d50ce94636068806ca3170fbc036518981aa0d5c15b5187851a18ea8c2cde109e237a22a4c43907aa0d9c1da45458a9202cc2a243eb81a60fac0365183832e46062b0843b0a9545fe21c83e1076945f621c83e1076545ee369834710be21843da515790c61c6c3cb885f0e32213c8ab51798a1e1b141fd861509ea45de36987fd22eb21b442e51738cee1a8c2ca9171909e205e4308816a2df1b4c3c4884110c945b6362850f07f613ea8b5c5cd041945a628584f6a2cf116422d80b6a2cb21b4435516381e605728b0c2970409457e8af8d0d097634ea8afc4bf098a33e28aec6770bce1324353515b8cee1a34352515988f211ec01451578d4a192416751558d8e0b0c18f82f4841b0744147820ca2a7142c362852d08de13d28a8d151097e13045fd515197ee1324614514f83fe088a350c6770d41) (ReplayFast.packedGroup 6 0x15435f87410e261d7c05081470182059498d834500261ed41b18365108b21844228656a62b0a0c98a5325a40e3c0a991c2dd17394a5e2b383dd08c92e760c880b10d92393c90381971d2e3a945ce8e1d09e24a5a70ec6c90d960c7c1938bd8973b02c40598b9d1c394c3636486cb18760cb45c74b9d832e3a9405892071d2e064472786cb0dee4c3474582f103522e72986c1971d4a02c49038e970dee0a1495981911c9e01cc0c180b30156015436486cb047a08e401381cb047e10447348e9b09e230ec74a83571d1e0304986532180aa08440188060a63f02cc0588638a63b1c9c3c7531b814a02ac98cc02b005a023c70652df816202ac36581bd03864b7a743cec525d63a1a98bc27d04e63b3298ac6391e0d4c4e05980b108663ca4988c5cd0c794c3e3038f10a61b086c9094e1d8c723ab20bbc02d005e380c0bb8e1ca617015401983c900c54ace36492b2a6130a1476253078b7e18f2905c43524154c1612a8df8a6071b2421891af1c854c0676682dd1c791d463a8875a972f4b645cb523d8026028491e87088f0b202c3c252fda5fa3992975c1cb25d54bfe3ed8456a5fb0bc476247c590961f1297dc1cb04d54be61438e8a84ab01e4365825504714bde1468638a5eb49c405052f3809609640e581f2a5e31cec05052ed80fa1eaa975c6cb00fa094c11d52e980aa02ec042806325bb1c9c39952db85e208a2962c50b08de14b427b52c18a5a360a949c28b067939d60588e74a45f01d41144d498cee35228fac2a106951eae36587aaa3cb21bc3d4c8610f5139d605282b69cd7035415b4e218fc61ec439b4e1b887238661b383b29b67032c12f82ae9adb0f7c1dc4beb85120ada582c0790196097c924493f90a21eda3d5c1d1051e08f23bdc28904091bf635186a58da6213c430885e8cb71e64420877a82bf1a9437e92d925ba1b6c36b815f1c3648540c891f5248e38640118df705ba389470e8357040a0a3c7108b051c3d057e0af86fd065a24fc96c92dd0d921b2c3d5865a960b09ac12192da8cb7057c37e832d0d4a4b6496e8e570db2196c33581af13ba04dc5c184a301fa348a3cac4450a951a9636486cb0d4a01ec96246a58dfa4b6496e831d0db61b54352812b06b51a9637e92d925ba04a46e3811f1c6a03dc72b82e91b66057c37e8a6d05860cb416f82dd170636b472782d117521e7472687bf043e39aa0afc15f0dfa4b6496e86c90d4a39840dc85448d4b1b243658bd523ca46420afc6a50d9623048c886fd0d9248543ca815f016202cc0ce8e470dee1ffe31c8e4a8f2b1bf496c81af25b91a9636591910d2623043648bd50dfa4b6496e86bf0f2a39d41748b0517d619f49178bc108da14346b686a5109e21843ff91e509ed48be8c886c90d962f5436c865b0d7e19ac25184b509a62f2c3528bdb08de14dc427871922d139d636486cb0f56395a3cac6cb0dfa230496c92dd0d921e545f582e9258a395a3cac6fd0d960b648c8869311821b243ca8d6d1782043c08481610256395a6b6c6cb09762f2a3cac6770d4a213c430879501ee1b2c1688b048e3b1c743f64ba9851247fa435c4670ab11bf653686fd1ada396436486cb118248bc73a815f0db2196c335886b1e02128c5e08ba903622f6a5d4c6cb096e2f2a435c6c90d963b945ea919110d62f6c29785451e0521ae3658b050cfa137c26e82eb17d62ea42f3886a9ceb1b243658bd51cea4642917c6c90d962f548c880e523ea39d60ce91e51e0535b63658a6d067248bc0cd8341052a0a2c90c8d6d1d2a3b241078e7490d71b243658bd523220ba44358beaa45f0d3c72b486b9a922134436886b23de479629b8bca9a931a1c35146fda3ca1afc36582c30dfa07746a483391b724a4c58b4d498dfa35247728d6d9cae065491d922f248e008c00b923f03e535261a78e5900f61b2436587ab832206bc0af47a790de1c6643087fe8dfb4bac34982c314da1afc38c92c10cfa0bdc3d387ab0f5e21b442987bf0f261e8c43b82cf05c6079c0ff8d4925d21bf26a4c6bf23c6196c33486d725e24bb43648d6d0a6e3522978c6c91ace14dc6a052ed8bd61692960d2eb0d7e4bb48f192c110dd4bb63648b610a6e2d5238cc69314da1afc33b871925da1a8c42792c190c21ea496052ef87be1182976c65b0cd21b5c2e985e30b4a2dca38cc67705861c62975c2c314da1afc9758dad0cee1a3438c8b82a5d70b0c5c1867d23ca314c53686bf0d960bdc3d3886d0f260ba47728e5703360d0414a828b17063a54764820f059d47963658343067236ac35f82c305ee1eac42987a30f4e21b43c98db914da47948dc820f059e2dfa974cdad0d9235d429b8d50a5cf1a3435182e3042e0d1a428c85310a14b963a080a0a5c7396490a8e408fd321843f452e18cfa0afc16852df847a3ad296cc34325b20c9c8c852dd8d964b645cb52db8d962a4c1968afea5b30c7c1968c52a3cb4b041a391e50f4d4b5e117878310961dd496ad26925a716b431952d18d2214cc37e52cf857e0b3a966cefd08663c1a964c07b0d964b22965c19b06814b2611d8239004602c48fa52c7837a08ea962c19101ca058a8abd1570da548560cc921482ef01ec36486cb02ed4b0e03d86c90d9600b40178e0d1c4e05de072817702c14b06161832d05ed4836064920ca57f10f431c52bd90da21ac8f747478e8e)) (q (ReplayFast.packedGroup 6 0x3c34061814300121b2c2068eb925ae0d0498452d789e24a5e78b82f10dee1b2c5f8440d815e050c2788f172416062403980550d961eac11e8e9b03960a0c73d80a1042200c4919873882871b248d7814287fb1c9c3c14143881a050c03980551e224c0c21e930504e20a3414b829905263b647528f031d7e03040e18215030e4a5c1fe92d6a52f10f402a9296a60b4afc981c40d1e2201cc02a8f1b018610ac31e80b504e20a3414b829905263b647528f031d7e08540e18187252d4c061a68ef28a73002491843ff80aa1b2c3d5823d1d4a072c14083ff1d05103631e80b5015a13c40c4814300e61b2420685389c13030405d8e088a730a4c14b828d04e202d402a8eb91da23a6c060821503861b2c31985ad05c214e45f8422d845a028294bd2d305c14a1e1a08efca4af48ec7684f018db61b5c365807d047208f405b81cb24ad18f622386388bfb000c0314143828617f478082990c7a3c0a780c0090d9618f41a08f028bfb1b242fe8f0109e200243658efd1e1f0a641a0463d80e61b2c1788ebf00fa1eac1498f0f047a3a9478881bd03960a0474182110c7a4afc78d463d80aa030c21582e10b5a111c31e4f0189e2050c03986cb05e24c1403e87ab052608f40de81cb1e1e4afc7805257819a09ba787c6cb00fa0a4c11e80270d92110c2084f0180aa3c3474d8e7b088e030c2168281042218f42d682e09d6f09c431c4e41887a2f4614986388bfb01fc221840c87ff02841088031045b1cf43938064801302c40598191045a02ec06180091bf6397c93386390bf9002605980b10d921b2c0ca8197251a0ffc31c800917a23c0c7888f2905e2045a5e8c00907fe02cc94681950d921b2c5e88bd517b2390437b93029c830ffc36586c917a22f6405880b3045a030c31c81931c963c7c5e384ad0a663c8c2b38bd297a3002405880b30c720ffc946819503261b241788e411e0e3bf43038bd1250e3c025e8c195016608b4061800905e2495c77f4009816202cc004822d018618e41ff8197032a064c97686c91d6a38ec75f8ec51d761bdc69984ad1d7a0f7464183b307720d9c2e28eb707923b0a1ffc22d0176030c059928d032e06540c9800925da02c43659309260a0ffc1788639264a4a5c78886f726023c3c2568bd0a60302cc11680c3251a4a5c92b8f0ca52f065c05880b3001218e499292ed260a065498482f10d96181c0d48b96a4af029494b51918ace11921ffd3271bf2499c722422d801202cc05886c9045a46bc98885fc845b064400492ed24ae060c05980b100aa08b40c98195032e4c8c98980a10e761cfc42d883b0eb21e043e7880926220ffc0a3932926010ffe36491af0d7e4cb4995919101c6052c17882f31b723c0c77e8607080e10146bb801106c60d9428e86f307fe08aa995ce4b26563c1a996c6c90d7e36d475a929b1c763afc76286f7095e35da995c0e305e2052a994c1470292038c1788e40a493001c03151919c82390c16f84068e871bdc98746f58e860282116c19100124bb492b8183016602c402a86c9032606540cb930926464c1498982f101421cec42d87590f021f3c98f91af264a4c9c11680e3028908b617886bf0a2207147888dbb09de1bdc9249190838b144417886bf0d96181c27884f305be2fb4116822f080636f437a81c4a64f391c2788e42a64b3ca42789208a6474c8c13e827f26223c1a991d2ed1d6a4c442585319877a0eca98ad29b08663b1296fc4b125bd4c4e05980b10d9218e49059313068948263649208a6131b2478191af09e23bf2982d29b09e23afa981c6071df94c060718e3aa5bf3ad413f8f06a49317fc30282d8a43f029405882b28bfb002497681910a83057c95d8e64880f181c20344b184fa4c220e3c7270fbd07160e381c507ff18748ba42df84fa0bc4007801102960ffc11742d985be0b648ba44af8dee038c27886030bfa052c0a3853f0a820bbc28b84b1095e45d2903c739014138e698b82771d6938de364843124b52e762de8edc8fff1b242188777a35e3bf23afc75f05060a1474b475f9d5a0a047834345a35e3c4216dc7230689045e3038bd48013064c0cb80090322060c05880ab00aa1b2c71a8e391c8e01cc08b930305b638ec11e8027039638dc108931f1c960a0c3af82e1018202ec9828e3c8ebf02cc2d683ba85c3487c10142db801202cc05887ff0012065c72381911c6a02c4364931b1c8613c43038d770dee481c7204117816202ac36581bd038608f471d4009973a0b745ce875f001208547728ecd06ae0b82004c75f173a045c0588197264a0b6c772800903221ddc72c521d8c0e3ad23bbc6c9235e3bf42788a128013064472c80730306029405880ab00aa1b2c0d383572602030413a931f1e0e10d4909823f04723ad400482411c1a492473b475f8162481a16dc19101624c8c0cb82db240e396216dd32306862e7405882db042a481c170c0a501620adc76642db81624c8c9928343173a02cc90e931525be038c03981830166015436482db1dfe030c21680a10e721cec39e885910b6212c39187090eb21dd410185ad235e3bf4278814702ca0b841ae8007068b0ed41de806485c3029405580552632004a16dc2e105b64b7c07180550ebe080c3bb880b26363bf421884f106894c6e36491ae8ebf02cc05885ad0c7a3c1c2d78d6d1e090d166dc80730306) (q (ReplayFast.packedGroup 6 0x1cec42d87590f021f3c8d78efd243a02dc1438eb50386181c2038bd51aee08ac202800f06c60d9417986f30c3a051c28e9174a43b1b2403e921d12391d0e00382df0a7710e477f42df80121b2416f84290a9e1b2429d920b1e5210cc1a2453b88524bda16fc5b1000e04fc00486c90d96492497b82df1d4a3a7c75686f701b22f6449380b705e24be216fc18700e60154003924925ee1d7c050873f1076202409f86c90d9646bc16f853b05e22f543a18bd88a77002429d93299e363afc06c8e768a77061c09f80090d921bdc493853f01aa02dc1438ebb0aa2118a16fc18700e60154050873b10b61f3c3c08759027e1b243658f1f0a76482406c82f103860b7c20088bf029208a40418165047e024c70b5249830e001c09f807300aa1b2436584470ebe028439c88590e4610e478d8e9f1e3e1bdc5ec82f11d764bac9908e7e8bfb216c3e74007800e002436485fd0a9d39de03e8287016d17f62228007827e01cc02a86c9000e3c8c2fe8f031d2e06248d78efd25ee1d7c17780a10e721cec42c885b0e461f3c998835d263239da791c6c9085a10ac1a245fd800e4bdc3af86c9235e01cc0c3805501421cec42d87cf027e1b2c2fe83cd24924ca41788bd9265e061c039813f0e76216c3ac932b024e3c8a994c73f1076202439d885b0f9e061c09f8073265a14ea924c3bd06ba0eca2fec73b10b61d6439c88590e46061c09f807300aa492499482f10bfa052a997c407265d4ca636491af0e76216c3e7813f00e614ec98d932887ff0154050873910b21c8c032800505c1001e09f807300aa1b2435f80af016a10a41ff8f031b7206248d784471dfa1d7c17780a10e721cec42c885b0e5e1d643c087cf2662001c007801106c60d940a593331d6a0bcc3038d7704561014379861d082a45d2999c6cb04aa08e4706823f08320222998c40708023ad420c82551c1939de36491af1dfa01541ae800706be019477d821904223c1473b83d90b3e4c9602983a287ff10a409f807300aa1b243658187088e1d7c050873b0e7e216c41d87cf101246bc1ff9313264a4cb4178840717b24cbe37b8f10a65b1b2499486f70a7e113466453299e223afc20082550832384a992c055027e111c2148073030e1d7c05093130e76216c3ac83ff077a1d04405883d06ba003c0a583b70b5a0cb431753138e76216c3c08759030e01cc904853b05be4c4a1ffc6c9235e1cec42d87cf027e492498983ff26371bdc6bd43ff830e10a405a80af027e01cc1ff53138e76216c3e78759030e10a405480af027e01cc904853b08020bc4209841902923c2c70b8165009a023a1ffc3ff1e22101c75f52498e7221643919248a6233a2c12a8e02a493015492453059c1a095475a5303a55e0bba3c8c0a10f22046a980c6c923063bfa94bc0cb1e0d104603f8410a50f29ac932ca6d0c4a29ca90cc27905063a3a783c289016d3a1e36491831da93a0e36491831cf7384412a8eba9b7b3b1412a8e169b770bc43038be89adb0f0c2284b9d851218e2464c0550b5a0b8410a821917391c1e05480b50565181622485ff852e18e22d9c00924c904fe09f85b1801249ca29dc73910b21c8c762807d0f563ab49908e8685b309dc1408e8e82871b24004814285af1b240a1c4490a9d04fe36491af02860b647948f11027e030405d8ed91c2648ec78182551d7e181c17886cb17d109561438254827f050c16c8f291e2210cc09f8f03038a3afc30382d7249a3a9216bc14305b23ca4039813d0d960b5c76c821514de1c1c29d8a0c85af0024365828b26020cf20e2c0090d96492a09fc14305b23ca4219807300aa061c14280a10e76216c3ac87810f9e04fc9768ebf0c0e0bc40e2822f001a051209fc14305b23ca42198073030e015414280a10e76216c3c08ea5027e3afc30382f1038608ba09fc2d91d4a050c794843300e6061c02a8285014213b4279813f1db2085416b43f98d3245d216bc07d050a36f435f86cb250208fc11d81bd03960b8474185b30b620b5c1259174827f01f439d885b0e121ce442c872f05b201cc02a86cb050e095411c823d1c2608fc0de802d05b602141fc813f002513be90c8e9489cf01fc27342d9a6360b62273c43701b202da177c1fb1e0d0b6e016808885b313c40a1920b031201cc78b82db05b23bf414a828b24ae4a5a16cc4f105de3ae40a18f171b76139c27786bf0d960bc437b8bed0bfe181477482d9024a4c9a177c143241601cc0c482db04e2015427882871da2030405687ab1d363c5c1488efd0dee02d417788c90b5a16bc6b68f14919302843a0880b107a18ba16dc2ef028613c478b80090d960b6c73d88c9250d495e060925691933ae436582f10dee232496bc0d7016d39ee21c82ee9c1f0494774440d81520ada16dc14309e23c5c905818900e6383c20682da9c1f030405d8ed104aa383a177c14309e23c5c27384ef241606240398f0d018639ec1778eb925ae3bf414a828b252f3a6c76882150e0d0bbe905807303123c34061805504e202843a0880b107a02b478b8dbb0d7e1b2c14887ab050e3bf474d8ed10dee08543168bf10c5e4a0417785b30b62185c8ba4e7b89e23c3406181431e2e482c0c4807300121b2c98182db1d724a5c94342db80aa1b2c03e87ab047a3a6c01381bd03960a0c73d80a1042200c439c82e110b216b416d530389e2) (ReplayFast.packedGroup 6 0x25621e85fe800712bc6db82f3027e01cc02a86c906c61d7c05087390e761cf442c885b10961c8c3ac87cf0eea02540018eff1d2e0bbc8d782151dfa49a420385ad06be152477d4003827e12bc1128db50d921b2c1788bd5251a000c94e8eac800712bc6db8073027e0bc40a5800300aa08540304095895e36dc039805506c61d7c050873910b21c8c17980070012025477f853b1d2e3ad47808215014e0a6c2a48efb00663a7a14dc6690cc24bbc2e8409586c604fc04a8ead0b624cc204ac4af1b6e01cc02a83630ebe028439c88590f160bcc09f86c9042a39a414d807d0b66390405a85ad012a296c36486cb0c4a2f5419082a8812b0bcc10a807300aa028439c88590e46025474fc065077a0ee214dc363095e001c09f80090d920a6c7628db50b62045c37b892725ad39a675d8f1f1c8216b49184e4180fa028439c88590f161b2c17081bd1c3a08ec11f82a28b6701f417986cb0b6608e21b1c4af06c636de0c3930123010d8e6db8363000e4c5c179813f00e6015436486cb01421cec42d87590f02390474b82f1117e052c0a4800d02ca08a411f82430482380c93c8e689c831cf44258775087a015410a92d486c70bcc257813f0d921b2c74f83631dfd36de1798db7087a390475b8eb5030e4b4c1de8639014e11826dbc2f3095e1b2c74f8ebb1dfe0a0403e82930472061c2d9c23f24250bce2578007027e002436486cb1daa36dc2d98f0b1dc249347478b9d08723c8c758860717aa35dc52b82f30432084476492ad16c235d4167868725113c8e1488f009e1716cc18e84af000e3b54311843d260516ce25780071daa4cb421c8ecd1dc204fc2d9931b1db112be257842f08563c8c0a1920886c708541b14b9d8d924972257c13f0d9212bc9268b9d14b213be10a84ee973b001c98984af173a07ea70bd2731db12e7600486cb173a492c7584b9d8d9246bc768813f259912be989813f00121b242578b9d25da4be470b8417a636105a70bd313173a4bb409f92f9027a49225cec4af00121b245ce93130ebe4cbc09f807300aa1b2c70b82ef1d2e4be4918821500fa16b494082e1047e4b1a70bd3130ebe01cc02a80a10e7221643c5932f027e1b243658e17263635ec5eb8321055208542d88ea49c2f4b7c03e93130ebe01cc02a80a10e722164391932f095e3ab410a809500ca0ef41e18e191e150256039805501421cec42d8759027e00ac001802d028e484c70b8165047e025296fc6c9095e00242a792fc895f4c4c09f933325da4b7c97c8187095d4be636482ef1d6a46bc97c44af80e60154050873f1076202439d885b0eb24bb4989813f027a111408b84af24914cce22291810d9204fc989932f235e1d7c05a80af00e60154365933305de3a5c77e82151ae64a04303823f04723ad2999c13f2626111405a80af0d964bf411c823f24263ab4998d31b1d49484e0398055027e085470e9212a5fb4c4c09f813d022e4c6c924d2fd24914c6e364931aa65f001c989813f0d923b3477093310b664cba3a0c0a10e82202c41e86f70c5d4cc6003813f0d921114997d31b1db14c4e00486cb1e1e4c4c995c4470bfd4c4e00486c9088e2e749968447000e01cc9898e9717a209d49958eb4a6274cb413b9313265a111c319863905264b4c2de83cf1d854cb600380731d9a061c2238bd10bfe3ac474782d92657070c991c8c90c654c4e1789248a5a701cc745821525a60ffa97ccefd259b181c6b95249827e48e636486cb17ad48c63648d7b1ae618946b752199d9a3af4770453f8ebe48640fd436385e22822003c13f00121b2400392ed05120d8c214853f0c7248c41778433178e036405b89270c4e2472918d20b027e00249398116978f4a34786453f885210bc21585ff24110d8e003828900121b2c1a08363000e0a24976813f001236d431c86f30a7e2f1c6dc46f39dfe0bbc06c84e70de602da5e3c6c90d962f1a6dcc6c91d8a3ad475d86f701b2249c05b4db5888a111c6da8db90a76045c75ec6c90d960bc437b8bd89b73111c21c8f1e9b6b10e475d4bc785e22f6445f86f7016e036478f4365889210f478d436380121b241b2836324762e762a7918086c70d8c0038009051248c21b1c365000e00241b185ff0a7e49cc78146f3a43a3bf229fd2ed027e002436484178a9e045e36486cb1d7e3ca48d782f1022e3c421b1c07300aa0d9400382892646028439d885b0f9e4bb409f86c90d7e1b2c20b853f1b723ad417791af06c63bf229fc365000e0a24976813f027a002436486cb01aa02dc45f89270dee4bf220bc365173a001a20ac41911c10d96003828900121b2c1a08364880b1b243658bd917a614cc5e3436586ca11148c04365800e4bb422392df027e01cc02a86c90d7e1b2c050873b10b61f3c29f8db91d6a0bbc8d784451dfa3c0c1b1c60726622f546bb840506c60d9417986f3082a105c8ba453f800e4bb422392df00e60154050873f1076202439d885b0eb204fc36486cb262612bc29f82f117ad14fe2228ebe895f4bb403986c90d7e1b2c37b8bd91aee14fc1788555253636d42578ebd024e38ea8c0c18703123c0a003c00705bf002491c40078d920b7c003842925ee1d0e8d792cc800f001c16f8eff00121b243a191811e051d0e00382df1dfe03646dc8e97027e01cc00480550d921afc36581890e864bdc3af82ef0142)))) (q (q (ReplayFast.packedGroup 6 0x96495844af80ee12ba385ce3d05ba3a3a29fc70b0a7d18f600180091cca10147298e5d1c9e01dc219863d24e6001a31ec0c100aa028439c88590e461e2c10a80c100fa1b2c31e8023047608fc152463d80fa000c02a932100c239340158033039600a41b38e5a85370a6c72545ff9da23ac43038ee0895f08fc10a805525010d9622385ff088e0d9422380090d92153c04a84470c7a01ec00481fb0d921b2c0b186390526009416c8055095e3a3c74581771d4a01d41dd92b30b7a02847548739044248ca257c095088e18f403d9215001207ec36486cb02c618e4149802505b212bc1dd85b1038601d4464843105ba391a31ec2d9000600243648e5d1c9e153c0018bd11ca2070c03b8e530182001c7308e3726450d9600180090d92153c00341fb8012491c70440958006057c36481c503f60bbc04a86070eed02560fd8095050e3ad20fdc1c500121b241b2863d25da0a240fd928b080918f636491af038a0d94004863d03f60a1c90a853f0b661c2e90a800302be181c29c453fa42a14fa31ec00300123994727840525d649cc7268e6104221bdc5394405800615021b2c4050c7a02d40e292ed06ca000c0af80091cbe399427392ba8c7b000c20280b5015e071400486c90d9618f4379c4391cbd101605781c50006002436486cb088a001c37992ed0962050c20246f38006111400381c50ebe02d405780090d921b2c202863da42a058c011823d235e000c0af85390a7e181c2d9ce9b0b630b74721453f9c9614ee16e8eac8a733a2c257c2dd1c7510160618429016a02bc001815f00aa1b243658e65235e4aec72e92eb04aa08e403b8e4d1bf608fc0508031083249c404443658d921b2c057800902850bce0c58e4b1c860a6e3038e3a83f701ec06a80b6838b0a3431e414382c604fe011877a813f10f497b40958006002436486cb1cb23ad403d926302c5001e0c5818f1c8e4854730400380121b2409f8003017203040618007012a382476a807924ce495c0a181fb249a3a3c21c8f231d62181c52b805f0432027c63f414385324ad204ad23b000f000c06180c1027e001c0a180951d0e486476c4095827e000c0038095018600240e282890a761bca04ac009027e000c06080bb0186001c04a81c50512139c0a180b90d921b2c1788bd5117e3c1c21d829b1d7a4c3a14dc009027e000c06080bb0186001c04a80b9038a1b2c36488bf1e0e10ec7948a09000604fc36486cb00be2e8c22c8404838b050c09f8003018202ec0618007012a1b240e28e0d05de3a5c9338efd0c0e295c0a1800705de04fc00180c10176030c04a8e0d24ce3bf430386c900be086463f83df1e0907160a18225027e000c06080bb0186001c04a86c9038a3af48c18116838b1b24365813f02860bc40038ead141204fc00180c10176030c00380950d921b2c02f821917460f7c7964143827e000c06080bb0186001c04a86c9028638247438ecd1dc23ac403c8ed90f561bdc7478a5b0006030409f86c900be086404f8c828287002409f80030176030c0038e83260a050c97682891d7e36d46dc4143800602ec98880c31d06001c6de8009027e030404a80b90d92050c99486f7124e02dc1438a5b000604fc364805f0432320c1ef8ec2828704fc00180c10176030c0038439012b1b243658ed51dfe3c7c73d82f11d7a2f5478d86071e1a11045e340078006030c06080b9027e002436486cb000e10f497b80951c123b3403c82f1016e0a5c7478a090006030409f86c90d96017c10c8ba3013f0f7c76e40078006030c05d80c1017204fc00486c90d963b5477f8e111cf60a341788079016e11241b28a09000604fc36c86c90daa1b2c02f8ba3080a13742b44003827e002400380030852027c0a184af03f649340e282f325323c8c98a8215053512be0a1800308524aba0a1c003027e1b243658143095e482c179853905e22f545ec8627243514e600184af0d921d0a257c003095e0a5c95444af800610a400486c9095e1ffc277c54f1e0512be25786c9230614e436586c9027e050c17884ef1d4a08545044539800613bc959821502860bc4365813f0d922822257c003095e002436491af1e1a10c493d44ef800e000c0048b9d0862385a20bce1d2619050e00180090286482c1798363086649cc1a2c6c906890d8e364921a85e7000c25786c91e3e10cc8d78f0c838b497c77041438006071494d843102863afa0e2c42917a1025676a8eb105263c02001c007027e0bcc001809503f6493429f81c509de0a6e02a805b0d921b2c5048a5b14ae18941138607235907160038003012a493429f81fb05e612bc09f8073027a002402a86c9038a0a6c7918e8b042a296c52b86252536481492980a10e164a0214dc00900061b2c05a8340838b071475d40958006003e14c853880070bcc2578007027e01cc02a86c91b6e000c9768e3901421cec42d87590f021f3c04a829b06c63bfc17791af1dfa48743038407001e00440a3822b02ca08fc1218e0d019a024a1b1c2f124710a6e04a84af00064bb409f80090d923b1475a8db5082d05261ef85c5077102562578db700e60154179800700064bb471c80a10e76216c3c087590536052404a8efe82930a5c257813f00e61b2436582f1117e052c0a4800d01be0594114823f0486090495f8e2b1c2239fc2ff804f0152023214dd2ed1d76) (ReplayFast.packedGroup 6 0x8a60018de106ca37ba0d3d2ed0452032403c80031baa1b6c36486d70d960a5c8b081c91b96099c120808d1522069c8cf91848453000c6ea8de10db61b2436b86cb04d637041218a9304522a42047c00f0536071411c81331df2023c08bc1171dd1023e00792ed04721b6c5d486d7054e09b402080d500f206bc04742a781aa0a24159423981aa0a2411c82b685374cac007423980060d5c6ed41c5801e000c9768dd102663aca007c00f0307395c00181331b8d003e007818282ef000c0998ddc813f0114036400f800605dc04f800f0d9207148c1819705b2061c0398239054e105414d84b125b23a5477683fb00b2031412a873910b21f6c22a85510f2912c6365840597320cb462b42a7880a3b2208bc6cb05e2045a11cc6d50d92460c16c818700e61b6c1a1835b047210cc2588405026601f400186cb1b9e495402c80a1054e1ce411f885904761e2c0e5929f055113b627984ed22e912c636a86db06b608e4099836580061b2c6dd8dd0838b07140018176838b12c400181c506ca37a2258c6d5001e1b6c1ad8415826604941a24405800604cc6ea42398006488a04fc239013e0a4c95542398dae1b6c007809f00fa0a4c3658239047a072c13780c905df111c05b409fa63e000c04f81779bc204cc774409f801e027c0bb82ef0d92460c278836582663bca1b1c6db0daa04cc1ad41778d92460c007800302ee4614092829a85af1cfc05041c589e2105a04fc00f013e12c4007809f05ae071212ac42b252908a61fd8a8c838b016416c8187038a095417881c306c63c6c21580cf00e63b6406280a10e76216c3ac8781045208fc937920d02ca38b406f814484ab0d8c75f41c58db61b2436b86cb04d60714178836504aa3b5478d824309e22a421b2ce1306c713c4177c13305371b6c36a835b082d095636486cb08322a345d8824309e23b620e2c6c90d96381475f8ebb09e20d9204fc2d9030e01cc0018dcf1bca37446ea8059018a10ac17881c301421cec42d87590f0208a411f8243048237046e58079009648340648dc3011a037c0b28144801f003c04f8e591c9e064c0e2409f813e060e00182f2813f027c74d85b11c1e027e0078197013d045e3038b96813f198414d82ef001e060c05880ab0cd21b2c08b92eb04aa08e411e823f004e027c1a285b30ba245fa1a2c0031b9e0b746e2409f80e619a4330809f0b6617441b14117822e14e2177d31f001d0a6e0c9800f80061b2c007807d04aa0a1c11e8019082a0a6c72c8e5d1b8e393c7328dfb01a202dc93985b30a821bcc7308e6308321bdc2d78ce085371054365800f00fa0a1c11e801900060a6c6ee82ef01a202dc9398541261248c214dc073082a1b2c007807d050e08f400c8239047e0954975818724e613bc29f80d1053602dc2a085b306c63c5474d8f17068a16bc37b8da686c7101429d8363246116ce06880192571150606883af00d914fe001809f1bc113be06c8439016d027e0018def0866373c02c809e896304cc74a44af81b210ec05b429b8d96003c03e8287053608f220ac00f088e0a1c31c44058d921b2c9938e451bf20d9620c8bb1065a332214dc0230239027e0018dcf1bca372c6e08281006e106405f8095a5ea0222007c003001e027c2a0809505e616cc17886c90d960d942028bd50536181c29d44058d92153c1b14365888a045e1b18117082e3af41ab8ef886c713c499382dd1d490bce6ee81331dc90b7e1938976812b003c04a409f801e027c72c8e4f038b0b7471a409f801e02542239273013e0a34364817701a202dc03c81c51dfa4c2477f84151c19071636486cb05e222fc46088bd264e0fec16e8e9a82ef000c6e78dc505ba377204ac5391d69003e00781c50a82048c00186c90d9637746f08def05e2181c5ea92732309003e001870e80133ba42788ef2800f0a3415b40038d9246bc00380090d921b2c0bb807b02c6008c93086c90d9605dc03d800902c6005c0118095000e000c0af800f0bfe491c91f8ef703e637fa0fdc83b0e95003e007800682ef001c00486cb2496001c00486cb1e1e101204ac2df000f000c00486c90d96001c72c807b02c6009404a840f1df9025600180071cb21b24365807b0012058c011815f012a3a5c9768eb50c0e4584177409580ee000c00392e31cb21b24365807b0012058c0728e27246e059404a81fb25863b34942872510b61cc40bb818d1e064c049238e0d0832021a0bbc095000e3b340018e590d921b2c03d800902c6039471381fb250a1c8c42c873904ea01dc02a80a1085210c427740078d9246bc001815f06ca001c9768405242a0bcc1b2800725da101436486cb00f600240b180e5004a008c04a81fb096201540bb8e291d7200bc03a8363014210a4905854f1e210d8e02a873910b21c8c1b1417786ca001c97684050d921b2c03d800902c603940128023012a07ec001815f0bfe12c402a807702ee028421484310866485a0bbc00302be4bb402a873910b21c8c0bb86071c3e00bc1b1c063077a081412cc0b5076505de39c88590e460154719802f00c2018c11083bd1e5a17141db40078006002436481770f4a001a0bbc09506ca1d7c31e92150b660d943af80950c7a14fc0bb8431086610ac1b18f1e82ef4b2411f8077001248dc0b281fb242a0154050873910b21cbc391870b095e05dc0428e0300c2)) (q (ReplayFast.packedGroup 6 0x11b427d4ddb85220c0c9654dd580ee10cc3c54dd180f2032405b4dcf802e07ca6e5c36707ae0eca6e3c04d2455371602781f6951b035c5464dc38d0207da6e0c033018208841e480649b7b011c8c54dbb81ca06440b9815a8b9702fc01c841f0111171e01280e701d20eec2e385cb0ce936e629486f086e70dcc1b886748ee31dc410147ff80921ffa1acc28b069a2f1a1aac35906aa1bc26dbc439076936d63de880109e935b68d981f6904b032c4124bc781b20ada047c0d5011d2e8e1ec83b4973b00b41e1841f1733018c96e8086972f1c3c22b482584be20925c7d1e1068d20f613d81c300ea0164972878510792a461a8828b1cd52a362b081ba811f0d4415b400d85e209f4047877f151a00341174a8d85e2061c0a24a09869a0a2c15b4977866a02da257c28b034612ba45ec1a31179249e28c86ba919311141dd48bf84ea16bc31548bd8532467a436c445077121a61b38867888a0eca432c02d00c1218e20f808690c3009c0fb485f88720eca42dc2cf23d61ed41a3445f8872117a42cc3670741214e01383a290970a6431d4849891a040a423c1650229210e081884183f616ca41fc367077520f611782ed066d20ee38a82a8906f0bb40a241f9839e07e2418c72700c91ffe0bc87fe905718143c9482988720eea177c041245509a614c82ee84cb09a43768264904f0d9c1ec83a4811b05f4046482580960242410d1a70b31206e06480909033012c066c0cd2455204e1768343066d20461b383a490171aec404c77d06910db61b6836b0ce920160c4878a8fff032491547fb885e114a3fcc299067d1fd6171879f0f251e36139824103821e3411547f38d721da42ab409580e20252170c05905c11fb6360927e8fcb01d496d47e3818635b2203c077080d1f66360927c8faf01c497447d58cfe46823e7c6cb23611f3606a919485b701c416d47cb84f649da3e4c6c7254d1f0e36091e280cb0154032406180aa0182033c05500cd018e02a806280d30154034460f8d86183a306c6c30c19182e361860a8c131b0c30444fd8d8a13f227cc6c509f113d636284f48b2f19e42cb45998cf216620a2c073028902260388088845701d4115414780e6051a0a5c073029502160388084880701dc201420380b2080a08dc0570235100603b8400810f01c404342d38cfa0b4a168c67d05a10b5633e82d4892f19ec24b44958cf61252249c67b09250b3e33e82ce845f01d411746a38cee1a8a37cc6c10df10bd636382f489f71b1427d44f78d8a13da3dfc6c522d10bee36382fa85f31b1c17c42f78d8e0bda353c6770d4d124633d84908df71b0437d459b8cf2166a2c9c6790b25165633c85948f7b214c42347b190a620923d7c8530fe51eae42987ca8f47214c3d1479d90a6206235bc8610d6d1e5643087d48ec721843b145b1909616c23a4c84b0e911e2e42c92068f13216441b478190b21f323bec7bf0f791dde3df87ae8eeb1efc3ce476f8f7e1df23b5c7bf0ed51da640988108ebf204c402475990261fd23abc8130fd91d2e40987d88e87204c3b4473f908220c239ec841104d1cee42087d68e73210440d460590da1812398c86d10551c5e43688208e271ec441f47118f621fea387c7b10fc51c363d887c88e17202c41e4709901620a2379c80b0edd11d641d84748daf20ec40446d390761fe22d5c85b0b551af642d87c28d7721a436946b990ce1b4a35bc85f0da51ad643286d28caf218c369463d9092195a302c8430cad11d63f2847480271c5c00945ff8e26004a2d9c711002516c638680128b571c240094149887205222d4c67d259d169e36292c48b4b1b0496845a38d3647c22afc07d237d150603e91c08a7f19fc35e453b8cfe466a12bc07d04ad14e633f919c8a0f035c8cb409180f20242282c6810b49102e03f840a881f01fc207423d80fa08f211ac07d046908de03e8236847701f411d43098d960c22281c67f0d69128e34184a28a031b2428144f38d921412258c6c90a0d12a63648500811b01e4046409380f2024a253c6810b45129634085aa89431a042d344558d0216a220bc6830951105634184a486cb1a0c25043638d06129a1a2c67f0d6d0c3e33f86ba861719fc35c43078d960c3a179c6cb06150b663658306854f01ec8b1415d80f605720adc07b02b5058603d816085370dbc8d14255808a4632001c0031bc908e60018dce82ef21043c44163841e0a920afc1970a9d050e2af8117832e1532050c6e10dde0d6a047c8590ead00260508ee9001202847724009801202840c8813d02be023c97686c90d9601ec0b18023040a0a5c08b408f8012485404780a18286002400181331bc2377403b8191246e05cc0b29247242a000c3648dd51b8a4a846e08dc304ee015c0c5803502ee0214398885b0e7609540508de50862460c6f44177800608fc12192c91ba1050e0bb800900f61b243658191028508a613680cb056d071601283a682ef002400182f3242a05dc04741a7851a0bba0c1c0031bb505de0998344822f3acc3038ef8811f38fc16e8e94801f079c8b940098306002477281770013071400781a7011e04cc00481171df1002614b8417256e0022047c1a7011e0d8a0d3c1c505e2023c00792ed00061b6c36486d70d96375411481a7047228245c782a11522099c0e491608473000c3029184834f003c8b08019034d) (q (ReplayFast.packedGroup 6 0xb5449a859aa4eb09ec93a4f0f9e1e352296bd2a304054a6e107929a9e773e6c20e8f3aa5ab084483b52d3909e47ac45952d18ade184c2ca529f8af614127b5d29f1ed54b3e2fd85f90af61152966d1eb05a94b2e254815ca30b06148c252c7909e4b168f582cea587079c2d452bf8a26156295ec03300c64aee1c592b98d7a1c92830c61b20c14ade30f86f084034c8439182010f154ace235849090b70af442d482b90560b3a958c20f04223dda956c935059d4aae35e8388a5530c9c3e192a7868e4a863be8876a53f083c7bd500f8a461bc279fd00f1e7e08647fe529d842a0844833520b8dd2482a94dc27505c14a66337867303b54a561898308a51b26f425f89caa51306fc1418202a50b14a41b2527f88a220c641887dea4fb10ac209840107121f163e287d0a4f746ac1da5279888e0ed293bc369082149ce06f8167028d49c60ea8204a4df015c0c692e4a4d313fc8d740ef81de0472933c0c700d9498e70e86a6a4c30fdc279525f8e7e200a2c3c6790f261dd430288570b0e1a8292ec207003e02da3fec7fd02d9495e36583110de1494e30c9252905320a41fa52558ade164a90bc6470c92485a929c3810bc2164a926c1951de5492e32884870b313aa62898ea8a37715ec8dd4e698a0a129c0298e68a493187404186b50e76109a923c50b0a5e13d291fc393073600a20e2c017038948ee1938348a473134c72d523788d245d2919c67d115948c6846909f0c0e42a2913c69b24471c041a2521d8cae470c167521b8e02136418547718ee20192906c4df061546ee2f684a69fb71a5c2ba917486ab09247ed417b82f60d52830c1e50b35410e13d878aa07f3be42ac463d8c7a409e3ab8490a04b14646fc4fd787f6454a43cc8791fae22827eec2d10eea215c8ea4fd786ae0c5c7e8c07900fa09ac132861f23f13f2626783649f8f165449ac7390f3122ce15e82d090f321e4462488f81ee0602443c8970bc624d243cd20d05d2250c1a78879110e089c49e4887815a007c102807d00f6409481f82dd208521e60d781b9069e0d5c056801f040a21e4443888e915b46942d4488f847e005400f81f300f201f4813888f01063f5c7e382dd1fb9221e1138893110e078c4594887910e1a3490a91bb23aa22cc43dc84f23d616a243cc23f002a007c0f980ad040a01e403e887910f6078c7e4902705e23f441219068911f223c0f188ac923b15bc2ca4341815a02ac03f83410011221e48e8886a0ab0fec3045027a0c2409c16e9054a4330fec27a521580fe01ec2909214a42f124c81ec2d120771dd43f74fc980f201f403d8fc92076090c81e521588ee12c2909c015003e07ca906c0ab003a0472905cdc304d9482635a87390b25481e1359205815a028c15b51f9802a007c0fb491d828224728f8c93d0c2e22828cfc775233d478e15f91d6a38314bc27b51bf805a018c96e82daa37723f42628928a3631ef443851ad815a028c15951a39cc212428d0c8170d6e192c2ca519f90ae1a8a8cbc289232d02460268090944328fc51583811441467636086170c4a47e20ecc1d703b219d28cdc07504e64b928cbc1c9040d46562a680a508c5462e06c846297470d9c5d1518581c61e428c1c221214d4606140818f24d545a60cd830302b5458e34786faa2c30354864c195016d3cb606a8197016d3ca622383b89e4710e42304f1b850e3c6a78fd0c9050e437a78dc2531e2f072c11a4f158bc2325a788c5db0baa3242787d2bd10993c368b886a29e1715bc2cc4f058832104c7dc4f038cee3c06352915a9dff035c0648fbc9dfb181c3c64efb838e114a77cc7690d71212601e88489def181c3164ef380fa0a4405b4ee5878e123477280629dd303740718faa9dcb1d1c081479180ae1e423a8c185028a1d4408d4ee180a6167c0fb4edd80a600a276cc1c1048a48ba76ac0b50152081c00c806c9da30664075811c9cf710fc73d4ecd83360c0c19e4ec98606150215cc60b063a089416c42b18572029c1584ec5a3861eda761cb851d7f28042f18b749d7b104c2ab4ebb89be14fa75cc80d0ab13ade2b685949d6b11ac25b84929d5311ac7544eb38ada489a758c5591d5b1da443a4ea9896e169424987eb10e13a9638086f09d3f14941b24e9b81ca056a74bc3651d1f19bc2534e8b85220cfa743c47706c93a0e224863a9cff0ba41854e7b86de0ed21d4c67d0d690e7e1cf801b075139a61b483a09ccb140c33185049cc70af43ba82ce9cc31d5c35c4e5f8a5e397628585589cb7148423b84a29cb3184c6fd4e578fd2205c2c98651092113f629b84fc9ca711dc1b14e5186420be2727c153030139361cb84168e071c0c2b44e4b8a561be2723c6b50e7e18321b5c66f0a0a129c029836b0741391625d8e350925390e18e83089c83148c71c4e3f8fd214cc71ec80d0aad38ee1bc83649c73054c2804e37872e46ea27cc52f09f138d63ab885523a938ce34391d4867b0a4419e4e2d909e4752715c57f0afa00a26f7c5171bdd38a623b84a89c4f198c22a4e1f86261bc26eec50d1bb9387649f83489c2f043c251416f81fa05ba709c4bb1bf1384639f86b49c1f1aec32191d49c1b217415f929105f5382635286a09c0b1cec4014e03857e0bea6ffc1cb046d37ee03b80751bc137e635291d49bdf01cc038816c9bd320046f2c85123a937862b7860c9bbb) (ReplayFast.packedGroup 6 0x16d2679ccf31a0d507e49a82d4a83b1b043438e60a837178c52347598eb21a44a0cc46b282f14cc25954158ce21f3a9bbd3771d69504e2359411a75222ca95fc533257d468e33d91a2a81f07ac9e9d3d322b54b1e0f582bd258e4752a06d1d5109e205c8f58f0b091e0b52a05c6c10d752b1e3618ab1158e1854a01540983d6501e15e82cea80b123478553338a460c5499952e9a5d21aeaa01c6b50e7e4ff2752c3111d49500625d84c51a694ffe0f582d4956f184c55b53fd8aea18943044a7b8c2e185453d423b80fe08ec18a8153016a02cc8e381af067d398e73186ba95e32bc430d861915712bc6578861d19ad2ade30b8615156d4fee8b7824ea7f313149fbc0fd242d268e9fb93f9134614544d853f98a2e147465353f78a32144c28d89a6a7eb012c9154983980a14744c149af897e26ba9f9c2bd27d1328e25f8ca2a7e30c9c4055355853a099a90bd21726a94fbe26286c30cf637e29d2c32727494fb632a8494a7d718543098cdaa3db47b435053e983ba0b3a4dec4bb13794f9e3cd87750eae1aec3268494a7cb03f49a9d3530929398633e8df896e7398424b49ff96e6178c4ff53e38a6640fa9f0c36f27bf10fc20553dd857a11bc8ba53db864e34124ddc4bb13754f663b187b4a7af1b0c2b7861327ab469c2ca53d3857a4b1a9afc8b526be24ca70fc6cb1c3d4f463458d52a79f357c9e6c4bf1a5d4f2e0858028a79314dc27a53c78d2214dc3f653c59d5a155a9e1c0b3067d4f062998d2a9bcb1a1c6f24e3b896a38ea9dfc6770cf22dda9dec4c9098234e270ec31f1c394eee1938e1ca59f4b3c25253438d164d0a71ec7191c794ee607b82d0a76f0c7417153b58cfe1bfc37853b3853a0d2a679c4bf19e537863098de094df178c53753b18d260c9c37d5337834a02da8f1c6c30aea1a2442293a29c8f1b1c33e91e28c83391c31f86410c1a497c27d4e4790ba391c8e69336a75f0ddc1b484a69bd31a1c2628de927054eb626284c7190d4eae25d84c718ed06662638c8881d70664075815ca6ab475442791eb0fd24d529d4d03b09254e9e0ee837908a94e963cb88b2a6d31b049b453a3909e1a8a9cbcdad1aea1b049cb53a1909e1a9a9cfc6511c8d4e768a98d56a73703f44eb52ed8bd64bb29ccce6109294e5e8bb9382a72b04f418e87bd05764a529c9c793059d4e463128c96a71f18946c3538d8c4a346a9c5c52f0a6633ba9c4c62516f54e1e25f84c918c94e16966884ea70711b492351cf88da37748e78490a70314dc69b4f0f8a5e3c3a007c5e3001d24fe1a5893f0d4539162358e44a6ff006c0fb51d98cb21bc2752c67f1d49380e70191d90b51183e2ba86250c1d4df61908bcca6f71ebc25952bf8b4a3ab495f53798ba217bc1d952fd896e03f497e8eb49c8b03f43458e44a5a74b4c8ad53778fde1dd44595375970616945aa4e1d9c3a456a9b9c1f108a94dc64ef80fd1a494dbe8e182d0a6db19dc33d8b4aa6d7064405b53698d6e213c6a45367896e3542723c6c31c8d4d9614382b6a6c7213c35051c5a38a0b529b0c67926a14d7e33e9350a6bb0744147823ca6b7039408a4c798986131425b8c78a6b3184c68b53518d86184c9a8535796f618945c3535589264d4e32a82d09c1b1b1c70653518ade391a9a7c6c1269b1a1c6fc534b8d4a1a9a9a4c4c5096e2d629a3c6c10d862e0a9a2c46b1fb54d0e25f8df8a5eb2dd43098b7ea4ff030c93f52498a3a4922905c6e5241549f61af927ca32b0314154518180b2460221dc43b2329171e22385c6806b037c01a4037806e4bd297cc05925f13c562ea8f1490c702fc431534181b23c8a8b0c28b22c11d46071875089fb11bc27e44f98a1613e25cec0bf17391f9613e87e4880f10cc20347d7805a1f5a99fc53f0a893f262928fc8a66b148c99a532f8a424cba99ec1d304114c3e215930e8c6b067431a42fd833a0bf299dc28d23113c2e3098f0aa4370ba490d525b864e1f0a75ac5131d692a360cb8a8c85b702ec16d523580e61b2403b925a88231b243658161004a48d405984110336002212bc29104ad499e020926686831b2c1a04e39a516102c23b836906c508ee945840b004e0dd471c823aa673006400d8237016a102a99bc65109f54cd60a984f2a667054c998c5010ce6151a6fdc07300ea380a44ac93b116a19f46fd86c30c22227c35a807100ea05dc12781e3112938462228dca9bf71b0c308861f126638446fd532f82a64c4a996c6b50e76108a995c6910df14ca62ec81e50c363ada993c28904154c8e011801703ed0236064808ca63707241045317859e19542484637852618da88cc04f0229269628689a4a187441488c860721854c567888d990c32338a788c6150c2633624d2c51b0a322692649c5250945323e06882b6943f0e141c18a1e85df324c7888c8e818f031c177531388ee1402988c58300514c3e1af841308014c362de92788abf07442af4635888213fc2a546338c6602d431a53098c32164a982c2bd22e94c0e0ba922aa60314342368490a5fb1fa4406855ca53706fc94d47738ee6080a77ccef90ab90bf627f815c84af0bf412b417d82fa1bc297cc075038616aa01ac03502ce040a3a4c7490eb54bde3378362a5eb092404452ed8af6129a975c22722a94ba63ba82d4a5c71a2c8ea52df8d4647b416852db83860b8296cc61b03d6))))) (q (q (q (ReplayFast.packedGroup 6 0x14cc2978b4ea9b32d5c59c8b631fae2dfaa6ad4d51401535e50085e7165153562ee8b7aa69719dc9a554d38c3a2cdaa68c5150a162cc2a67c30905e601f4a5b54cda796532e15e91d6a98f01ec03e82f2a96f0b241658028a92f01ec03c8180a3af19f48eb547d8d8a21748e685a709f6301c1fd8c2ca7971b143618d749c1f14b48bc4d6590ae383a6a9c47728f934ce42e91cd22d91efe29483150f7e11dc90a932f02a612c422081a30a9933261b4840a98c70fec92347bf8f7e318c65ecdab0c2e2c0a631c7bf296e19f4a4b83971aca318c6bb8cc919061b0c2268d33097a3be2631c67d2796354c362839706f21ad439d8cbd0a5a11bc25e917918c5354e1cb8c9d097a354a9e5c67d0d8a0e5c1bc86b50d721cec3b493cb299632f6a638cbca7970e5c67391b32795525e6b294971af55236294948ca92f14a4a4b867d1aae532e362852d207d53260ee82d4a98f0fec210844d1941528625f84c918f552762949496a79752742ab47bf8f7e4e16a5086150c2e2aea3dfc7bf296e19f49c293cb072e531c69884bd1901531e66285150d821ae43b48397298e155c2998d30a98f113464053cb8cfa142c36083150cae491c3d783fb27960e5c63084bd19714f2e2978cb90d2211bc25953858f7e52dca478d73072e1b0433e852f19c6156c8d9c44d19353a3e2ba86250572458a3dfd4b70f7e4e14a6094bd0a52184434083150d961bc4747811323e21b4429793cb094e115435681f306ca0b248d981cb08d204f416c84f7063a1d7ca5088750c2a185c2d28ab2a983530430a86171579530657e861d19c94e169c287bf296e1b0433e8cc51ae635e428a86bb10ba34c43ba91650a6650f46b7857b0bd64fcc25053858f7e52dc297850b0d8219f418a86bb10ba1dd48b291cd270a491ca1e83fb19d2337c2bd85eb197212842d381dd027a53029c2c50b0d8219f442e91cd22ca4e12a62c5eb061d4e1629483151b52353c2d385a5027a0c74184867309b20d923dfd4b70f7e4e14a5ed4a10c2a33129c2c6d10c224e123dfd4b70f7e19f466285151a6212fc9a754b3889a44f2a4cc529021e135c20b47bf8a5e142c360867d0a520c5435d885d0fb21dd48e6831d0a1652649dc8673297a1efa9c2c529062a14bc34394b3109e21348f5871922ca477418e93b90f7e04f418486730ce24e129dcc4690caa4ee2a61c68b09823982a5bd4b71b2553063e794bf85760b3aa5ec13d061152dea5b8d60a977199424c8502a54f4a9c37d53cb8a5219bc2bf857d27960d8aa5cc1e3059d52de6c594b50cfa52da995c537265552de3608cd107f6143c42e8d3b239a4f22a0ac4a7282a1292747c41706c61ab474754b58c2e2baaa59d1d50d4612d42e98e96a8d717448e3c4470765068e05881a3238d491e28586c310ba473435a873f0a5e13e4923813d0ca2191c30687ed044a51aa9ced39d1af552c628a850b19894ee69dc8362a79311bc9e4548d89b25232a57c50f19a152b636086c51aed223e33e86570d6a470c0bb82d3049e020444754ab89c214eaa54c1e3280d529e3468e60a8771b14a1d532d81064cb2a52c52304764ccaa51c5130a163402a50cce30c3a2beaa4fc5170a2a26aaa4ec52d1aa54f4634393d0a9370da4207549986c60d9407b84b526dd525e25a948ca92b1a2c730538586c60d9407b84b5270a18449b7d36f0c86193c7ee538588aa129c0ee85d32709524e6a492c5a2e6213c32992c4a92319249565385a70a1a9aa47c5150a16330aa46c10f082d522e57f861b1b39522626c8e5aa90f1454730416b8a2e05aa63ac4bf099231d2a42c61b28f5520e23784f4a8d307aca3453c18a5e4f02660c5150a1633026b1c3270b4927b60f581e713d9331e663850f0a16334a663cd630a2a331aa40d1531ab151fe297943ca8fb043c1b1547b83d65152a3cc1eb03ce27caa3bc5370a5e34f25aecb330a1e2d7211bc54706120a4411b536f8cee4dba6b2cd650a1614546645475857a3f72a39c6771bf1359666a850f1ac951c63338308a8df428410a8f80a8db332c2878d5a8d131a243458d4c9c1319dc704546b863a0bcaa34c65728bb470c3ce82d328ba1662a33d1710d41519607b88b2a6df398432b864926dd518e2608d3494bb078c52e541fa83e3c2aa30c4c116a1517e0f289fca8bb0de407b8362a8b7135c2515459a8b2145428b89a89313516c605851d1311516e28a85171301254628e8950a8b3332c28e89ca92e35164599851d12e1516628a851712d1515e297880110e213e4721d1ef027a390aa2ac67d1cc54ff6193917aa44318949fe922122c54f7628593dc8e371c6c3515453a2a633ea42dc32710b53c363098f0d24a951462378cfaa89f454c59f544da7fa4884a1e5027a4aa2076813881c93cb07ac0f389e4a897469c92a5157a89219ec6bb8b8315fe36b46c786c50c3607ac2629156a89314342898d5ea88f18641c291a2a88b130c1c18490a88714bc84254418c2e1ae2a1fc6891cc150f6312868f0df150ee23691a29c5b0af44228e2ca8730e1472b54378a6e34d2a1ac1e522e550ce9259174a8631314a0e542f8a1a144c5ae4cbf8a1a14642898cbea85b14342898d64a85707ac9eb503da07a125a4fac1e713e950a600c877aa84f14cc37c542583c629029d4c4b908d64ea2a11c2bd0d2e1812a10c5750c4a) (ReplayFast.packedGroup 6 0x496c6074c278cfa1ae43af86b710de2d6467f82bd1a1e30d49a28c269a1f0c9c9d885a50c4a34b267fcac319fe306c9ed919c96b3491c8e0852f07f6496c6024b3b8cfa1aec3ba83150a5e2cec36f8503096a40fa59dd4e90a0a0aec9f442b9862a0ae42918153157a068c563cd210ce62276a6d84b0857315e49c28b3b0d8617ac0f4867d0f7e05941768ca50d761dd415c82bb158e01cc44e8b03297229ca44ec6c30cfa4e1435b886f16b219f436186bb0eea475c6878abb15c22274349846d2609343e167867d1b5a078c236852f22f228ca563c6c30cfa4e1435c875f1a1e2b1c6934d0f8cfa1b0c35c875f0d761dd435b886f0bd62d6468791c11b5b52e452c4b59a71a4ec461142b9862a0ae409e83091563065469042b98d864e1435c875f05722ac4563cceb29de35ea558cb5915990ae636186b90ebe2ac415c8d0e95632d645638ab107f62b0a690c5471d160c22687c51323822b8215cc6c30a26217439886b90ebe0ae48e08d6e96b3349c361885d0e620ae468d4b3b83d219f43df93850ea22af42958d0f16761adc28a851319552cee4378b588ea34e140f4867d0f7e52b465286b71b5621bc3a88b3a9a1f1b046d54b599b562cee92d8c508ea314bc6b941e9a96a19f43df8d8b0d862cec35d877515d60af40f444ed9aa613b43a8457983be2e143df81df26da4e142bc881b16b213145bf86c31e012d665a38b3f0d864d0a40dc5150a262cb22bcc7bf03be2dac3618b43166614649b693850af11be635b886f0df1077e0d787bf03be0c540a98d53103653045ac8d250a2619f46d48ce91aaa1b0c15e84b708d6195c7ed91a3238636941bc837f280e327c0ee85ed094132fe36086c31b592d6640d8d90969f1104205481b83be1efc9c28cbf169e144c262881b098a144c9c28b58969f457c9c2892d169d32fe0ef93850f7e1a3465f8cd10a32457c33e8df910361b0c61f4b6586fe46da5acd4d318a12d3e40d94d31841206e33e81530a460c549b78d6501ee1df440d8019046e0d24339831d09624ce41794b3b9a1a2bb628c8cd0957b054c29194a509e524be2959334925b145465647519cd20dac25841df8f7e32940ef936d14f61d445b287bf168253747098b4e8ea31efc0ef875116962cec5b7936d08da2e045ac91788ea3077c3df936d0ea253743df8ca5125e2af4a6e8a7b12592af653d8b2d07f61ae43af944e925f29eca6e87bf194a2d1c496c4c51e011d463df8ca5168629eca6e85799c262d42276d4e9282a0b24165923e83d307a416744ab8ad614120f4c1e314c1077e2bc8d792796530433e87bf194a1ae43a5875108da13b468781df03d20fec8bc855508421234a6641e98cfa530432b91c3157a0af4a5c8a3483bf1efc65293cb0ea213b4687846d0cfa530432b91c30d721d7c0b282ed19a624bc4968aed22f2501c15e81e903be475c69e84ab29e5343e9b38d8c89db1d443df8ca50cfa4f2ca6086b910ba45943af83151a1e3644a7884ed07f64e0ca404d0fa8764f2c35c87691b1a36b467293970a5e3af23a8c7bf194a4f2c33e94c10d721d7c6878d21195e0feca2945798af21efc65294bd0ea2509426294d3297a19f456f82bd1aca1dd4a7c82cea9f71b7c25254f983c6295aa12c7bf1a051d46a7587bf19fa19f47098d288af350942bc84c50d8a1efc6528751294d4e9e2bd84a08ea31b149d345799b1652d4362867d0f7e32946688e130d1a2b4433e86c51c261ae43af846d22da01cc32b91c310ba1e7c0b282ed0ea20af48ba82cf23ae0b9c2bc81e900b253ca709c68b1c2553d625d8cb285734674312857505714c1633e86c50cae470ca03803b057a1ae43af93050af253caa12d4f5197e1efca5986c50cfa3294a1283fb29f22b3415e865723860b3c0f18a46a84b1b1433e8ac9057a195c8e19425059d53e633e8315248d53de2d38cf6a9eb1efc65654f38d8a45e43de916d031215dc06f8144997f1efc6864ca5997e3292a69c6c3294d4e9e308868d274d38d63468e34a73f0fec21084250aaa09149cf84f48c07130ca7944ed8cfa339467692470d2614bc15e84ed0c061be29d3c46d0cfa0af48ea884f23d61fa442282cf260215ac9d34e359c6a4c020a2c1450eba16ca53dca7b29a62a0aa79c37f2875206e40d8180a9e347046ee8ced07f636b2a77c46d22d953b600c8027074153ae36286c31abd3296a7585150a163292a75cca70a1e33f2a74cd530f9e1412633cc5b0a2a319a6f4c3fb1bd152b636194aca9cf35943ba82cf0c9e19246fc51c188da4702a5ad4b5199e187457454b39a3e185c56553878d8a1b0c68051cf857a1a341714d538ce215fc11b4c7985420d1a0d1c0ab034531be23591a28333066463c938718dd33c628691ce991752dc16c419999e206646454cf199e2343c2608c6699f7142c6a94c8b991612e469e4c6f99f612f463746898d0e1a225aec5330a5e34c23dfcb5d072e117499787bf0a8a52cc5b6532f8a5211dc9978153096253962208cc8a9c714a408794e1835a02440c054df897e2c8a71ecb65097e2d3a5aed48d16b9354e2d3852d1c792d762948d530f7e52745ae8b850f7e1a34a6894dd270a51ca5aed4dd270a2d747818b6ea9bb1b143618b6096b314b45ac54db88821532a59d4db235e2ce45b18b7f16520feca5954dba9b62d9c2968b5aa9b7)) (q (ReplayFast.packedGroup 6 0x1a4c3de42d3a4be0b4c15d851303464c1433c8cbf157a24ba169d25f0a26068c9828679197e0c54324888f05a635d429786b710ba21bc8e691c1027a0c2418e87c285a715bc0d19305111e144c33c8cbf125e07ac35d86b50eea1ce415e869328660b4a497c1a31709223e2898679197e2e240f58e628c93144c9828679197e0c540a985230612151c18e8225268a19245c081eb111d192618a81530a8e0894184831d0a46144c9828679170a1adc6d6935110de19241fb892f23b94d166188b88a67319cc68753318ba61742982c61b0c262bf292fc1a31a49223e29181530d260af418a888f0fda08942959330a4af077c6bf52478cf2186c0f593ff280a539a911ce2108a1487626285130cf2539c35b943b0b224e8290dc46d1c59476e0628452a33b186c33c919d236f07aca73519da9ba3c0231ed439109d161e33c82bd0c0a18f42c3884d059e164435051778c36529a682c61313fa34142f1891c9c5b1a347164c7f88661002616d3cb0cf230b42b78c7f1ae930b6616865689175034244848b283d2cce28c8b32a2e319e4780503b8c36184c564491d8d4245c448e4ebda0761252745c2b90f2538161c2838318c1295652a8aea8843381421041a394a6077c6bf8a530346362a734c2d70dae14f2682c1eb28bd20ae15e882a99bb50b46884c5387f64f220d1ca530346314c5754cc18a6e496a629c56f0d86295633c8d6116da34ec0f582bd08de1a644154621945e143c52a41a38a4619fc0ef81a30e02188261dd38f1b2527d60f589f4986307ac15e888e962f14a458b4c2d857a1a643de4c0f8a26142c6824b3d8a5a355a529c1af14a518863109256962f486c332860a93eb27d45444a538346077c5298cc10f9e52b46248b17181e4f0459e867d16e9303e66e8d9d1a8e2de4237852d0cfa45e258bcd6b1a564f043488b5f0cfa0c9c3f64a5383be068c618850b0cf21f3ca568a53162e303c2978b3c981f142c33c94ad10ba47346078aff1fae2b6a607c50b0cf252b442e91cd0d761dd4607940917052c5e3e78a530a162c5c2978679295a1f3c59ec6b710de496a58bc50b0cf252b435d8775167a502455f4a538cf252b418a8a5318762c5c6318a9a962f142c33c831518c61adc35d885d162e30b44378775239a07ac2d285a7063a04f4a5f8308987714bc28586791822301c2b7869108de1fb4a3e9175063a04f415d83089863068c61c8e691af5294e60b8c311876294c6294e6996ba2b845b181eb1aa5383e1bc85989b5b07ac4474d53a4b6476ca03460b821e1364251423b8ade182a0d1c153062a343c33985470476068c690423b8a46054c11d84f29a1f148c0a983151c8212c40d194da9a031b0ca254b418a26142c5a04cff8d8a1b0c56f4ce783d64ab448e4ca5854228a264ec6c50d86359a63fd1770b4d2cee0ff85b695e33774563d25f0c112af60f5921c956f0fec2104a5388de383a1fcc2bd08de0fe23e7cab715e11efe1b983ba8eb319e49eb4731870a409a301c4a700a607ca0efc1df062a054c2918abd034606bc56345798d8651020efc7bf03be2db46528b490cf653749c2885d239a5362261c677269d0ae68e684f683d3130c71f91b683bf1efc18a81df057215e40f481530c0614e43e746038cce354a0f4cb3b0f7e077c15c8ca50af207a45298539295a180c09e93850e61180ea56867d0c0652cc680885d239a53da301d4ad0cfa1d64301861d197a2aac8e0837f098620043f593008c0721748e691c10c0632723acd4ad0cfa35dc63f94bd09861ae43ac8d2e94a752b459d87bf194a07a433e83150c2a217435d91cd0fe21dd47458ce707f6454c9c18adb2952294a673cce7096e11ac67f8691282d339e56794a914912cee3df81df057232942bc81e9295a343c6738cab19861a4c15e93850a5e11b433e831522ea1fb442e856b063a47348e0813d28e22cea29cc4e105d214e2687d385295a19f442e91651a1e1a6c6a9c2e9244515e62bc81e90cfa1efc2f885eb1aa62af42958dad1cd214549c286c30d6e21bc75e8b591df21134650943d192d3af6693943d1a3539a628a91b3270a36ac68f8c9b0d82130c77c4dad8cfa4e1467186c319d632b466f943d0a261c826a9c7bf194a17c42f58315270a19f4a5686b710de354c6d6867d1d1639a46408c63194139a62618e689d17349c6318d029cd3113433e86bb0eea1adc40685571cd20dfca1d91a315c2296432a94b89cd34e2c6934dad9a3e326c3018d729aa7338c687cceb198a51fc66f4c27889a30025acc4c3096e31da3a8d4a915591cc633e86bb0eea0c546a987cf0576475c16780f703ba141425086eb29c113b60268180857315e43df831505721cc42918153157a068c69086730cce12c403f84ed0dbe0d1409b85028e6352b415c81e90cfa15e43df87510e6215ec34d9385194a1aec3ba8b59184e33fe572940703c6296a613c57b0d362d6433e94ad270a1ae43af8ceb181f0fec9ce4b59a95a4e145ac867d0d6e1ed491d8c3896b319f49c286b90ebe1adc437831516b204f459d47318ea252b40f487bf194a1cc46938d7b270a11b46d3867d057a3f6a3e7cd53046e1f3c00c802707421282398c67d295a4e143df8ca510ba1cc435b886f062a303c6b7868f0c4a15d437d860b063a0894179813d184d30d691f84a6981f491c29783fb287a) (q (ReplayFast.packedGroup 6 0x503c56e8e2d08de2b422a9c2d301f62a043de8b7085a7068c07d8d90828b154c0a282d301f62d54524455385a603ec540868d111d051616980fb028a2d542b786c30cf2503c562921b15b9051616986130d8603ec33c8b4316aa50bc78040fb801e19cc07d8529028a077e25a8e16828b03ec2a9800f028a15c42b981df0a16503c56f41df801e154c07d81450ae215cc15d81df0f9e19e46b28775059e07ac67f94a68ae714a415d867302a63904258844115de03dc9e88fdc8ae3051407d85290aa6003c33981a3260a2bf465f8b551aea142c61841458aa619e40d18b811506186c5c1934716aa2d84285934c81f7154c16980fb098a2d1c81d8d2315921b04a3d8515195503ee169855327a219e40b282ed0c7a20ac5aa94ad10d62b7c57f889b11322b24236852f1c5a47542b88573109e21343f4871922ca4c0424991c123de0e1c07d814490d752b4a42482b8a264b1c5644145830e051231ec553168e144c1698a830c36077c4ff8b370c7a456a34cc4b51476128a2bcc113072200a22a9c1af0aa614a45aa86990ade184c361800f057619cc33c857922ae142c4158ac3096a12fc2648c1a905719e4a34457996aa1a6441594d10af120ae53f8a7d097e21aa2bcc55316aa1a640d18e3d0af220aa2a9cb550d3224bc55e8c0f0a16154a55ec92f16aa1a64309800f05762b3c55e8b6715852af630986c30cf22af2497cb550d321b0c0d18b3f16822e2234cc1a3125e15bc30986c3001e19e46168ad90d324ce49ee8ae2985b068c49782d30a5215bc30986c3001e0aec339867903d6517432b8cc716ab4ce40074aef8a5238e21fcc50f199d003e1fc800f1b152956361850f1a6528ee07b91d68b0f52442ca400f8ade1b0c0078dad07f2295227bc5812621003e27b83f9001e2ba40f5861b05a6363c34394930bc6297a007c00f0ade184c16984f707f21a3451d448b8d1a161a007cb550ade184c16984f707f22bbc343800f147a184c36186791bf214342454aef96aa0b4c27b83f915dd2d56687846905a615bc36184f70cf238b2524caef0c2615bc5244aef8c261b0c33c8d1115de337432b91c30f3a491a245ccfd15ba07ac2454a498d0e28ee0078a3d0976292a27bc3f909ee2daa4f5c15306111ef63438d0489ef0fe454084f70f7a1a1c447c88f13f91f6629b8a488f7b0fe45b844f787f2068c5b743f989ee0fe44f584bf14761f6428586c5290a2b5227bc3f913d628ec3ec850b062a1ef429784f70c2612fc33c831518c62aca27bc6870c261b1433c81eb0fda195c35c831d23861d7c18482cf027a195427b47bd8c260fe44f584c9097e12d451d87d90a161b1433c87bd0a522d5460dc5290d8a0c545529499021e538c2518ab3027a11a46994b558c2612d433c81eb0cae470c3ce82d51e1603dc61649eb93d628ec3ec83f903be142c3628b5515aa1f3ca4a4b558cf2186c8db4ac38d8a529a524c84f109a1c648b28e4309ed223e2b78613111d28ee1fc8a3b097e29f45aa83f914761f6452485798ade184c25f850b0d8a19e4a4e83790af2195c597874b0ebe1e749cf859894930fe451d81a3167d28ee3ec83f90cf227ac541861b0a161b1478049eb8fb220ac1fc486b8a1629f4296886b22b520ae309850b0d8a45c23ecc3f903be1f646d687cf16c63544343882b097e4f3c2b7800f149120ae343882b0d0e1b042b7800f13d615bc2948e3a90574b1c56f47d987f21ef43ec8b6318361b0441594a322ee2b7a415c6130d0e15bc0078c1b1056144c51d482b8c2619e49a747d987f21ef434386c10cf20c540a98d0f0612151c23487d9158612fc2628b6719ee07ac2b7882a9587343c18e8469158633bc56a85a51bca21c2677c6c119dd2b0e18e8d0f08d21b0456185131a3e33be33c856f1c591f660a981df0f9e089440d87d8967f12fc9a48b3e8fb30c7429187d8983712fc2628cee96cf12fc2628ac09587186c29181530d0e19e43f6852b27c213ca3ecc6c10cf21adc35a87d910de1cfc295937524c237822a9c55315be2b0c30985132861154e36081eb290a144c5b38c1b0aa6354a71dc1eb0c3619e441584691c7538f671e919c9c7707ac34682bd059e1e643ba873910ae166471d91d49aa335443de83f91b5a52f48abcacf0d9e2b84346852903d6043c92f856f22ae11a432a836306f24ab4785525f8d1a4f3c96351578cf220aa567c68d22ae33fc56784bf1cc1455e8ce93cf0d8651ea6a8c7bd1b5a2d8a618c67903d6195c3ce91c305aa0b3c07b86531c1e0d8a616c379082d0fe68ab81a3125e0fe409e8c3087f3142c36284e5260a19e461683f924bd30b698286510ade30b46a8525f8a161b1492f4c318346455c497850b0d8a0b4c29493050cf20c542a38225186215bc99a83f983d60fe456c4c31a60a30c457e5335925e142c36281a324bf4c1433c8e62a2af0b4c0d18d791b5b11dc687491d8c2624725b3c50b2776306a572c5e314e5223e2f194348f7b0b4c33b81a30f7a52b4607888f22ae184c35d86b50eea1ce4572921d170d2b96572924716cd2e2633b86131e01223e6078677159a348c5a6941b28551ef6169867703be349c28984c50f7a2bfca4591b717051ef61698d27098a144c18a81530a8e089433b86c30c264d441fb93350a5640fa169c1a303be367c0d18d9103460b4c5804649857a) (ReplayFast.packedGroup 6 0x844838505da0ba086c84c5367804e007c00c831519150a8e9b3821b05454fae34186c90a421bc28dec68b0a5a46f29eec51f0a4e05729edc6eb0dde09aa3e2c35f08061f141c54e35898a38d29ebc05106c94726959846b23910bd619682c305e948662379218a04b14a41b14c4f80fa0a4c8124b95989e0cb45ca52bb80660d7c20e92bb27a302ec03253cf8d2e07fc8d053cb88720ee29dfd3bf20fa434c10790a6a77f4efc10e8213211d4efe833821720b14a86950923aa75b035c2b453a18cf6146c35b539f8dfe1344281537d985e4df46ab4a03803601b22eac5d5273e29c24f9ca67140607ac4f94b7783c607945bb45d5a74229942ea8a6aa74317742f18d96a73f367c2ec8da4a73b17946cf536780624d9a9cbc22100d14e3e0188062a71700841d1537581c6046a9b7c5e312a937160e78dc4828f038c0a3536d83b208d298ec4e502b90a8e98e82a2a6cf086c030535185021e2a70dc3d51c354d3e0168062a69b10dc6645211802e4d3217bc2c305ed45de13c921122ed1dce13d8772a69b00941d1534584e60aa29a1c70d0e6d4ce602281f703e64cde30f84a6a66b15ec2f58504a5f30744147820497d703445f552e3887e0dbc1dd5187851a10348c342e780ae01641734773a5f21dca962c2970415161e96286450b0d4b1696286a2a42f03f428d92169cbb14b472e471d8e3a4b8a716c67d1c594c4e25a93d288a710ac22953118dbe4bb28d8c0f719250dde337850109620ddc5a74873a362477239ec73d10e546760298d049c6712ec8ce8e32a60b13c482052f794da366e30a8a3299cb4fac6cd861919c94b9e118800ea58f06440ad417d82fe05f2116c055045907560ea8208a56b17145d152ad8776009c1044cfd831a12b467e529d80fa0a3c05b4b99878e10745cc4ee5805e3b92945c521262549861cb861f2375497e0a986730611495e28a86b6a4ab054c929c3150611385e2948e168b4f05042d3524781fa22ca90dc529021e516a8f9d4650829479626b8e5aa3c70b0c17144b388d612ca8d3d1a7261147069d88add237146de26b9184a3430b0c18f82e2a33b213c3f492b2a32b187c97b8454a30b0e5c743517784f24652304c6130c1120ae291882a8c1714a4305423b8c2608ea05ec61324a900de05e8036a2e30f7c9a041518a46054271cc61f1c712f4e3608bd297b31b045ec4e878a423a1a8abc67d277d080602c82009fb71b0c7ed51338cee4b9a85ec3c30066018a85cc0732309425e2ab8ead23b92dce33d8b72a10f19e48d05065855a0aac05b505f8a1e195a81dc1dd044a09925b2c51916c9409606b92b49fef134c6494fe5851a3cb27f0c5170ab13f762f38a6c98d74eb463584c91a153f566d4861519d13dbe129834d05e507a628981e89ed315f41ca84a68a1b143428c88e098cf319c289851918bd3c0630a8e438a2a03ea71ec47708f647ca19ec195067938ee294810f292d38e62bf81ef0a0938360c891f2985b30b462c4009a51600226fcc029029e533a3f9c5330fe5354615f8d5097db09041a34bd98d8e1b0c5f64bd38d8a1b1c5ec4bb3872a11e41b14bb197622f4c2878bb29763142c28a8bb09bcb187430b8c109b9f1bdc83a4dad80f601f42a34a3b947644721aad0b906aa417a682c07f1a0936366c690bd1fca09148364d8d9b1a09041248fe09b1b3f5412190649aeb421c7fb824921cd354619082f6947744cc37b913682a3054451d4d33a1963f9c12490749a23014c25348638072218a301c671039a180a687c0231b9d34161b4802895532aa45d284c7177d2aa62628aa899fb037408d4cef8c0e08aa66ec4d3082d331e337845498c71e5c1674c319f06433c10a90a2985b0c7c5f94c1b86420d22529c52308fe05445298c0f969e12c2529c52314a61404205815123552e86226842696c30c9c5b04b8d8c3a09425c4ca11063e287257ecafd1ea64a7482c422383c6088a554c4c917412a8e55484c515451a2633b86891bf12d0633b91e295fb2d0457e4b83a1b63e3c10a90aa97032e0484b82211ed12e0610b82191ef12dc6193832d140d2dae14b820696ab14545aa4b61865a2e6a5aac44d0ab92d1e0a884b085f30c848ee91e505f12d0610d820f1ec12cfe7c390d3042a429a085c52922b200a408584a2966f06040d291f295ff19f47064afda11e4a747b74aef865a2e32571cca1089a33aa56ec7a310e12b3e29393b49587039c0748674957b13842814a838a5204dc2514a7f835a4cda4ffc9ff211e08647b74a538a4612a243dc87b1a91292618f8bf0947711fc28049ff842e08847b049778cee12ec812492f967211345944929864e2c3a199c33312ed226e29585689133347c25d8d4e911f178c4f8486b8ade494a415c15309611ef605380a5067d18262b786088baf175c6d246998bc2178c514463d85160cfa2bcc6c10d86348a2b9c5e3143515c60d8800e85730ae442e45538bfa1f7226dc69b0dfe136c169c5ef0a05077e3cd87572565068e2369450801f003c5299256828b0af434c94a681f719dc9a1400f8346003c33982bb05920b2c07d814516d6363457481eb059e1dd442b81df0a521a3449493d30d4612d42f084a306ca15e464341df81f6003c0a28b6b15d2186c6858d8f0d8251ec99c9448828b003c33981450a52077c2a982d30ade1b0c07d867916aa)))) (q (q (ReplayFast.packedGroup 6 0x3b7604c809d1dfe0354215842d085e3ecc7dd8fc11f8a3d14971436d86da3b722a0c18d031215027efc11d1f513dbe1ab8fb49ed7030c03241638482058a7afd42900d93d4e1ed888a9ea301d496d4ec99f62341e7668faa8a83341c7d4423784ea0164170929b250206f40e18fad047e3ec412b8ec90a820bfc11b49f78b5e1dc44fb4f4da2be29c23b8c00100161dc27a2c197088a16f47e1817b1e8a3d3405b4f4f80ee10ac1ff4f4d832e11140db854c9e8b16f47e185cd1f5e085c13a85ad05263ec403a81c305c2065c222854d0ac23cfe7de842b1e7b4f847dd4f3580d23cba799c2dd1f513cc60928fb49def3cbc6c0c1331f69341e7688faa98f30f649864c2d98f23b14a5c4c258946385c74d4abf8c36186455f4be78442086c8444b95972a0c7c5f34b9398960c7c5f24a9f864e0cb45c94a95864e2e52545ca9515160cb454f4a95864e0c7c54a4b6196c230b25c8c32d172120c6418901b083a3ef2418c41f08263eea3b6c0c3106227fa0fdc1fb0ed92cfe0bc8a4c94bb014c1d34a55817646fa526c0490229291620989ff0c0e28fe3ee85fd0805285e028811493ff104c22949f7850608641ff497781860f3452e49118cfe1a0c4bb8911096e12fc5a5491192ee19fc4888d0692ef1a0433f89771a0e12ec6c081e714c525de340867f0d0612dc25f8a44927328fc53384bb1499245e22383ba922312ec5b7490184fe3bda47cc8f920fa429c1088f8691f323e410c82131ea523e682c821f1ec1239626f850291af27fc59f48cd8c0607d2456cf3f115a3d1410a9002918b03c40ad48ad9ffa085c79e48a19ed622b479a88a11ed622b479a8f5091832f1418f8c24916f27dc4f28a16915b3dac10e821f04263d7a450c2171e99225e068888b808e01b21d2c019004e0e92443c0fd27da475a3eac51b0a3a32a2286c61514a90d061ea84a682f71f544438911015a028c03f807900fa23340bd88f1127a22841fd834111823d3c4458fdf116e143412490bb035e0ad2286c17b119a23c4488893d07f60d04462850f23e21b143ea867711590d06450890100fe01e400e80150ae222dc08a888b010651a20bdc7d502f6233448886c509ca19dc05680a300f201f415b82651e66077428688f1127a185432b91c3116e16a4462417b92ee187c466889702f60f5c8dd417b8c3e01e403e831704d609b446b91bb0d0202ac00e801506820f6c08e813b02f6045246bc31700f63dbc43c48978faa225c2ee8938919b23e47f188cd11ca24440568015003e228446b8397122e526444588c128f6514c097834d040a07cc7988896a8f724f447883fb114201fc03c80831fd53f8e7f188f98c3e23e44bb4fe3a8f6043c07b87d5068624443628677015a028c03f807900fa47c415a88b711e224f4450888b0a1e0fec04186571fc63f7c8e1824105a951ee48b897791ae239647287d4922f135c48b8e4c928f1a2c4bb49218a2a1b0c07d4911924248543ea88b7120223c449e85190c2a251ca3d8910a8fb1464730547b89765072249c46b0976124aa38c07f00fa01ec17983070dde19cc258541b81fa506a460c8a11e9e230447851cba2b6472c8aa48c180fe01e403e807b01063f7c7e583fb0282230248bc6eb11f30e5c057802123760eea472c5e7112d238629284cf1c99236e46d88e50a16238246dc50f0a2a245a286c50d11f2143c46d52a1a542496a798cf351e612b1e1fd8615158e13d23eac943015e00843ea83ba9ffb08641108ffc8fab02bc01083b30ba614e43ea869b28e202bc05580a300fe01e400e807b0ba61384281830f0a9a1b8437184f302562cdc0dd47d58faa02bc05686388fab174ca3d80af00421b8c27087d4a8f71a6c05780ad004201f400f807b0a8e19c41029378a8e302bc01089430766136c1dd546981fa3eeaa33c3111b59240e28c850f1205517e10285d0a0af145c4054f358432088410f90569e6701e403e861f28bd3cc603c807d048b3ccc1228f3104823cd2122c243048a3d42a2fc31304d5248e28f84b09207248c481545d865a1fb2a2dc0af01561532a29c07d00f63db618882f29e9f228449e822711893cce7998f4f04923db2a28c2b704c9248e90a8922859b009c01282cca89f1b0c30a851d0d6d512ea3380bca3c7178c8f149b38a2e144c4d95449862651041198c8aa88300a40ac94ce97ab1b2c3648bd487f3523c1fc8d5ea6e7187c1ce9372a87709b4160c0cb245503e616080f905a150d628b86b6a8631a04a1a5425a862509433f8d54a84b1314a12519f8c32161a5cbc0c301823b4a573cf070ba1291668c81e714892a06346919f280d29760318b970e5927f64fe8b6903ca2a02430c05310c20e924f6c9ed14ba2b9aa1ac25f03e950ce32982cea8631a0c67c542f8d0219fc2fd4d078d021a0c6838a3d03ce2d0aa06c61b281950b61ea83df1e1150ae06190bc9a03184c68054259a762d5c0d880fd138145de2f18d42967703148bb42fb857e089c17d465b8d2e2cea111c65b0445507e15e869703fe52e42db87170f254d5618f9155068e08949aa541b8a36475aa0bc6c722f55056341831b1b7150360f585869caf395c9b1540587f6103c89353ff84660c32429c01910a5478e0f385869fcb187c282444988923f9284cc1ff23c54176340817d0c3e02427b5d05d1ed63d7282ed05d042a) (q (ReplayFast.packedGroup 6 0xef41e78fc30b8a21b211bc215060e1c9c034414b82963ecc7e18fb5087a05c46c080d71e5e08dc10a8faf052e16fc92e423789ce3efc183843d046e12bc7d8872306b23ebc14b930689cf035c21e9190895f3604797843d00d20f1c7dc85bd17450d6692192750b5a04947d482dd10963eda11bc171189d06561b38c7882974cec7da411b82f60c1c7d989e31f7a05c427780f39e623ea41838fb305123ebc145819481b705c494e8fb10e561c54391878900aa05ec05b8f07052e0a547d98fc51f6e0c1c11084331baa0bc419489008133002c00f8015004205ec7e185bd07be49ea04bc005241d002e6c08f2f029616b47988fa9147e009400e80db1f5e0b747db8fb50016025c0c681851f823eac222834f1d9a45847d88fb30386085410192430e463c12005cf311f52036c7d78fb505ba3edc6c08f2f0132052c2d68a3f02e203cc0058fb3069a0cfa005ca3f060e02640a585ad1b023cbc10a8f511f623cc47d482dd1f6e08dc00580730686341a005c307046e0aa400592d70f1d03ce14582911f663ec418382151ea1036e6c08f2f0132052c7988fa900ae008c2e2877b25f208147e18fb31f620a5418382211f6e062c079919b063e1c549a2409d81520eca04ccef7013210a40a58f311f5200740118171013a029c06d8fc3044208647d98f071f5d036e2e285bd1f5e3f1416e8215085e3edc7d983591f7902760b882051f5e086410a8fc31f6616f42738fc48133027404c8429004a3c1204ecf3f004a10a406d809d1e623ea4391874d02360ecc1ee83df1f7e3f0c2568fc1095e3ecc1108edd0e561c543919243013210a40a5801d02e202dc8018faf0b9a0a5494e8fc51f6e3ec4178831f01e5400e0a585ad1e623ea40b882dd24ea3edc7798fb0895f3cc47d4801d02e212ba0a5c02502960eea257c4af01b23edc783894887cb00cc3b692691f75052e7988fa9147e036c2148445087e10e47e08fbb1f7a063403b89e30f2210e47de89e31e623ea402b8429088a3f040c68a3f087e3eec03b878b0e46009425683b71f7e0f5c1f28fb9217a3cba09fc3df07aa3f0c9858fb881e703cc7d99003027e3eba079cf311f5225240a58fab01e603c40118df71be617248be917f816a081a8becdf31bee052c7d580f101e617243dd50039e623cca0a5c0db1e623ea40c59003029613948bf917d129145fe222843f1f8213c47dd517d947e3cc47d4818b00ae45f48cd870b004a45fc7e287bb0b5a46bc7dd86070c5545f6012842922fa45fe2e683baa2fb3f1421991af1f75400e7988fa9031601d402b8a3f004a1d6c3ae872705ae10a416e8faf20060a5c7e2842f1f7a45f41da854922fe0f7c7dc8f2f1b823f0a8bec2971f8a10bc7de8429004a17147e1917d07663cbc1de9396a00710a4012801d02e202dc1dd85cd1f8a10bc80183b28f7700941dd43ff87fe08b43dd85ad00663f0c5d18fb89e0b4c6403445cf9f7616b4971435986b23ed22a7c4e50a9d17262e485cf0ce928fe1388023040a3ebc1408fb704ea3ecc00e91611f5e0a0c2238fc49417015421689e314151de601383bb25c6245c1db8429088a3eec7e28fc100ee1de47d781d11f62181c8df83e307ce0f647df8f2f1f723c142aa835f147e1f8a8dfc1d11f6209fc0e48fad1f82278c7e18d811e5e087c01881d3031a063c7d491bf1f6d1de62228fc1085206f494d8fc31dee14d62d782830432080c3bc870f0e2614d294dc3bd07c60f9c1ec8fbf1e5e3ee4782855506be00cc3f1927f0fba08442fe8fad0806072c3038fb090bf0f7c42f4fe3804605c47ef842f13c616b4013805725363f8c7d781d11f6201d413f92e50e1618ac30393df1f753f8e94d89e3037a007c0b8828325b601d403b8fb11f760a1c0e5843f1f5a3f8c79782110406490c3919320a5b70a0c02b842f13c606f40b892e50f0a0b747da8fb705160d3419b82ed056208fc119922f1f614a6e00f818d03163f047db844522c1139e21784331f7a139c7dd5281885e0a1493552419f6a37d67db818b024a3ea2677c27f19dd37c69938fae941749ac4fbc7272179278e0618ef6832b0b747db4171832a4a040b8894985ba3eba3ddc219050627da0ecc1d904791d0e3918068832b06547db41d3879e074a183c0c11ded0bc613c82a8848f171410341d3885a08b20b8c0b1040a06547db81911f56490405980b1015637c46fa81d3039207447d68fb1060e0bc40d58a7f0352282c4a48a070a2e05c43b587430d761eec12389e327660992920cd8124814a060c98fa8a4833cbc05280b1040a07247d6821b1f660adc7978fb504360d5c7d951f1885e10cc7de8fbb07ba0a6a8c8c3f123213cf697c80751f6122fe12982b284d305ec05b8ef304e20a541458fb11f5e3ecc0e1826904061de438988bf0c0e3cf229ac283043210a42228439087e18bc7e08fbd1f760f3c0618f4f0a6a115a8dfc023033d42ee061822ca11303547d9419f833e0472501c3e1140645fa774c3bd07920ed41b38fb884d305ec2d782691f8913fe1478fb100ea0a247d982971f8a015c13880b50162031421786f525e21c4c920862b0c5e181c37b8fbb1f82153c27284ff1f563ba4178814a902709cc12082a4854709cc12082a3102648ba801c3bd01723ef406983df1e5e4e5c7e14ffda4023eb27f1c0d1016d3d1603a827d24d5) (ReplayFast.packedGroup 6 0x15247dc4099812e10e40b8814b02f602dc14c9240812f10e404b846080230084003800d1f5e09d46c08f2f042a0c1c02a8010812f025c7dd80771f8a10e40108007001a3ebc13a8d811e5e08541838171077a0f7c11b83ff1f861e3c41c85af04d20bc431783291f6d025e00681711f8a025c7db8faf001613ba04bc36f087200846c08f2f000e00347d7821502e209a442f8fc28043001c0068faf1b023cbc10a830702e210a47988f331f6e3bcc7d880211f7a025c04c8fc50a9210cc7dc8fbb006639ec03083df0e463f0c92185af24e900860108fc1001a3ebc7988f331f6e10bc2158fc51f7601fc45e409982e2025c7e284331f7610a4003800d1f5e0c1c6c08f2f042a3cc47998fb71de63ec42d692750536490c391813e812f00847e0800d1f5e3cc47998fb7013222f2010c00d1f5e3cc47998fb702e210b421a84311f7a3f147dd829924b1004604b82e0801b00440068fbd00420a3c7d882971f8a02d46c08f2f01b64ad42e28fb91cf612647dd40db8022001c0068fbd1b023cbc7e18221079e28a2008c021052e3f14003800d1f7a10bc1478fb100ea0a547db8271015a0c1c6c08f2f001605c41de80f31f5a072406d80111f86046c7e083590b5a04747d4818b09fd046e6c08f2f00aa002c0c781d30f1600ac3ed877a81b736047978007004209c41478fb1001a3ef403a82211f8600466c08f2f0b8a0cdc1ac8fc0801b00840038d811e5e036c006822107be3f0a006c271052e3f141478fb1052a3edc08d83bd016a0c1c6c08f2f001a1d0c03a83071b023cbc02a81710efe1e043c4878b0c5a063c0c3832f1f823eac2b0854b045e18d42728011080e3eea006c271052e3f141478fb1052a3edc08d8d811e5e0c1c21984351f763f041ef83d51f863ee46e087230e561c5415483430ac22a340b2800d0c6a3eaa08dcd811e5e0c1c1de807500aa181c7dd934d1f7200cc03287230e561c5415282a9047e089c7da8343024a3ea40c5878b086a3f042b08a8d001e283a079c0310436019439587151025036e010828f1f620a5c7e28007060e360479781491f86088406d8fad0f1a204c303878f1f761c9c9a68dc11f71036e00381491f86360479782210016072406d919d1f720f2451440db8392001c6c08f2f004209c405a80ad00163eec06d8dc11f72014c1b38028804303cc7de8171087202dc010817b1f8617141ef8db681e7001c14e817101e63f0c0bd80b7040e36047978fc3079e001c11083af145103ce2e28246800f3ecc0798fc3000e3ebc2e29326800f14d47de8fb302e217a4003842f08563f147dd828d00fe02da003c5e91f6a3ecc0b8811b1f8a0a3400380b710f20d34a29411b9f6617a4005817102363eec03f80b7051613bc7db411b9f66046c2e48fb104f614d47de89e31b023cbc02a86f300ea4b943c286f50e26070c2738607051618c4117832d1f6d1bce7da8fb3141237d22f4c5c91f62070c13d8d811e5e3ed429a8fbd13c63ecc02a80b50852111421f84471f823eec7e284e7024a06347d444e780ea4b943c284e68b93360479785c904221de22e4c5351f7a278c7d9811b02e23ed42f48e770b9210a4222843f088e3eb47e08fbb1f8a01dc9448283244a1c222f4cfb50a6a3ef44f18fb3023603cc7e181711f6201d413d92752546489437985e9016e10a42228fc10e1304949378fa88bd33ec403f88910bd23eea379cfb100ea278c6c08f2f00aa0a341458fc51f6e37d494045e98b7a3f1430388928b9317347d945359f6603cc8b88fc289df0b747ef43b1a5f22ea4136411b81e63f0c1d88f6f26ca03cc7e18f6f000e3f142d6811b1cf63eec6c08f2f1f6212648fe8fb88933181c225843300660f0c41887c50b0a17d208dc11b1f5e03cc7e18f6f000e3f1414183df07b23ef47dc849902e239dc7d885ad25c63ef421789e31b023cbc7dd883106be181c20189f70fa11266222843f1f823eec03b8336876345c47de433787b23ee46c08f2f0a82282a0d3c211037e00c47b581ed0de61caa08dc5ad264d03ce07985ad1be203cc0bd81710b5e069c7e240f39b023cbc0798219043e212c7d740f3917e3f140bd8d811e5e05c419b8faf023639dc05b8fb101e60a2c03a92751f6e4a8c921872300d2360479783c907a23ee47df8e1123e246047e043378a6a22fc7e2817b02e23c1c214828902f6002c0b884ef088a10fc1d883af1f7a3f047dd833700563f8c8d5433780ee3604797828902f605c42778fbd079e278c02a8df71be63dac3b6872b0e5a1c9c7dc87090e1e17a422b85850aaa0e7c7df84990b92049c7d4818d045a4a0413f8fb71f620d4417f83368a6b37c445f8fc502f605c408d8e77016e3ec4079927524861c8c6c08f2f1dd2360479a411b850605ec6c08f2f02e202d408d84ef088a10fc7de8fc11f760f3c7a785350312063c0e18fab1f6e3ec41818f1b037e3eb245fc17b02e2069a425cba91f591dee014836706de3ee47dd83c113fd034e0698a028ef33ecc7d685cd850e22fa273c2b3047e33ba257c0d11ebd10f61f385c51daa0ee2103cfb3060e111c21f8fc51f76081c0e481d11f5a3ec410e8efc848f1de41234359888a0eec1ac8fbf079a278c013835d06ce0dbc7dc8fbb085608345b58fb1148a3f121acce1106b221b47dc92e307c600cc7dd8fc3264e3ecc110876c86b3))) (q (ReplayFast.packedGroup 6 0x3d607a84f696d7145428e89d096770c7c17b46f78dee496a4bdc97b178525e64bc8b7e92f725ec07e8b0692f325e407e8bc0964336ac3098da08503184c628427d850209f48464a9f93aa2dd468b93f71b3d2a0e54f8b9283b3199c32f866d0ce607620cfc0ed033d294e20c8a54948b05842584a3f865a1f0a0a4c52d089a0522084c109022200a22cac5210b2916fe30c85be9463144ca224a278d22509a510c50f2431287e21791da9077008c41d46498d8219220b7c51b02dd282e28b816c941308548c145d78a4a175a315c4d70c551db632e876c8a971c042a54a0380f24a5a4fbc0bb269d278e01693d092931484714424782e6091a49ac52519b9240633d8e128c831b1432048bf862a37e2398c6130e6122f633e94e691271b1490e48918cee359243cc67b27cd217e309902690971a6c9bc483d8a364bf241dc01714a520e60878a829027185c67346498cfa19223ecc51b27f11f166388c830a6631f23c7c1f503ee072c9ed478d8192371a3c5c3d508bd1d26939874900691e2606493028ef7013c8f34779830a4dd23b9c2931bfd1d060c787408ee3149426886ff0ad11db633186710cd208ba3a1c29504151cae28a8385098a395a38ac4d71c991c2e29990968e131e8c17146fd8a664a8237bcead1fc11bd634b90988de714cca2e4635907e0fd2317c5ef244d18b623b921a8c5704441cc84148bd319e43f645d789a2128a2e7c39106c917262698e168b7f1464a1c44c38a32130a2cbc67726d11656743934d1c51152e34d8e7e8a931a0495b45418e1618aa29ac1ff215113fe2f794aa88c34eb4230856889df43147f8824321a9139e6d286251b510946041851d22de094224cc1e303ca2dd2210c61d28690dce03a92a4859b0b341b94407852a0b621ffc1c30ee50f968f082e2876b1a341c6c6770df90d660f38336869b1ec432d43378cfa1ad435d87390eea50cc2ca43299c0a31b41c08cac860f16fc962416182b605840ce84a885533e4c20c8f90854b0a941548a3085e30dcc1d942ef964e0b8658f838516410aa651082a506fe289a152ca1f1441024e06480928547087c2c8806725720e3214cc0df1dc902ae05180ab03750a3e32b864b0b2509d630c86151b3909a6072815c819b0124066424781ca06440ae4237809248aa117c373076d0016002822f0bc2176c6cb422f8bae367a103c1e7037e0b52101c4c51c11080633e917a83a7192c8b941bf926a165a0d9ccc50c3235a20c3c52f1a7505c669685331ab9058e6b08b5d1af5052e7d18fa70dee3e2a0a4c50f0c2a0fec2109218827f1874041851d27f5046e30f845481e711bc3ec40db896a385a04cd1a5295101a617284ad0f85018611382f4804312ec23583850a321242008c3150d961a0c6dc400b885a063c3c5400785324322002c2ef1e2a327a000c00701aa3ecc00082731f6209e47e2827522d63eba000c0071dba00440008faf000a001c6c08f2f24023eb410d9088800b001c00280690e461dfc7988fa9030a3eac00880011f5e03cc7d980b9014e3604797800b02e201847d880211ff901868b481b31d9900860e082a2800b00440008faf000a001c05c8d811e5e015404c920e800b01d40398fb11f560c0c9ae400180223ed41a78d811e5e05c40028fad037e001c05c80a70022036c000872324861dfc0798fb305463ec41018f311f5200847668201030a3eaa002c0db000e02e40798fb302360d0c000883b0e55000606d800701723604797806100d20004002411b81b60044010800500d21c8c92180071e623ea477f818d1f8206147d580db0152028c6c08f2f0016046c09f83e51f7104fe0298367005206f410185ad107d046e0038f311f523bfc0c68fc11b023cbc1e1811a80d3001c7988fa91dfe06347e080b91b023cbc85e806902373ee41e68e111f7d001606d8007017202a46c08f2f00aa1e2c935920f0e464a8c002806904060ef42d683b881e7035400340db800e360479782152111008603a80731d91004600390891b023cbc008821b042a00847d681c91f5d00467988fa91f6e25246c08f2f002202660188fad0392001c04bc0a7040900467988fa91f6e062c6c08f2f00aa001c05c8011241d008600380a71b023cbc10a82051f5d00467988fa91f6e3cf44a4400d83920db2003c011000e11142a08fc0800f36047978007001a3ebc10a80111e623ea40c58fb702e23bcc7d88275060e0084391872b24861c5493a82a502c616b411f8fad23f60eea010c0971f7a36047978007001a3ebc10a8307013201a47dc83bd1c31004604b8fbd0042001c0068faf04ea36047978215060e00447dc8033078608b43b880770b9d00460798fb100fa0084003800d1f5e09d46c08f2f042a0c1c02a817106ce004493580771f7610fc05b82931f8a036c2d68771077a0a6a06dc0771f7610fc0068faf174624dc2d78fc28023036c1d980db087e3eec03b83b70b5a0042079c0971f7a0084003800d1f5e09d46c08f2f042a0c1c02a817100ea070c7a8919b24d616b43c2870b0e4e02647dc836701b639ec93c83b51f763f1405a8607167608bc3168343064220f47db40db9b023cbc003800d1f5e0ef411b409980660f0c7b540978042001c0068faf04ea36047978215060e01540b88439012e052c0bd80b705263ec403a809924d63d4439385ad1b82) (q (ReplayFast.packedGroup 6 0x253a8b9c519129942f685e8a00a2e3131c52150bd946629cc521851928393ede25084a50cde3eda82fca2519e939362ee8d87098a346a719c61f178938ae1cb84a1094a19bc37584d706c934de2ee8da71a3638cc6a54d09804a006c8fd861f149533d65218a6114024fe44aa45db8bb628a42ee8c968bb7179c2ed8a6a989739346254ccd8bce2982654c1091fed19a600b839d22e2174c7b4868102f6129c33786690cc6417a5dfc4c529e92ef60548634949705ec2e9923f1c56129a51ec397293128965128ca90a2614542ee8a2a944b289485e85190bba333251cc39709ae45ca4ddca39137612fc5124a39898a12ec69b85dd1495289668485dd147926ee67a85dd147126c65de84bf177d26564dd89b092b3256430e89949447288c25f8a24a2fb4fd413551738ba63da40bd84a70cde15fc764517182f6174c2528505073a38aa301c6710c0614128b7c0a9016606ea8b5c321278d45a630a83fb280532a628985151951453e30c9256a1f3147c37849cb8d8e272a6c1cd831ab5432694584411489431663a8c86948b11dc2908a4501ca12c285ec5130a3228ba84ccf7d043e41d284bc6830cea1b642514c4b947212fc51e4a1d943a178c62545818b0616026aec4791ab9160633785810212128a844c2671bee09aa831d3d70945417e3bd8362a0af186428e8e60974711bc5d142518c3a09425d1c5111745391628d8e44a0ab11e446450279c9e415c5fe50038d8247da6cec6c10d8636724e5c6c317c126ce68b89b3200635fa4d9c9b30a36272a801c69f098a2a7a7fecf051ff93ede37583649b733edc6dc8c5a9ffb266442791eb19222ca415e82cf03ce28a24f5c84d22ca054c18a925b0a5639043398ab113d531ce3e2852f0a6e31ca17bc32d22ca4a443e1852b05ee04f49454ba58a5e4a825cfcba50a2a2e7a7f5c0fd25bd266634686a2932f26644cb4fe98cf24822553caa70a42393c53c8aa708ee05127f1c50f18bd1ff623491b089f71ff427d4fdf933e14746304fd3a2b2128a7e7cfcf0a3a145c62f4fcf933614544ca4fc59efa29547f34fc1814e464a79dc5291cb6128c23d8b3693f327e479d841908263fa279dd0f9083e3faa154c2a91e733cec209841f1e7127e67f69101083a43ea4f3c9e713f138362948e5b0946105c23d84791c1a3f027e1d3b91c59279e0f589e69f8313b41d14fbf8a1646f27ded4df16493cce5928515163d08a61148266934319cc1784999934212ec4cc476f83ca4ca4150881f0ede3cca7ddc61319353ee630a89469f6f146c28c89948c8f468c32394729f6b14641c2872b0c8a191c40e93088b7f16fc9b14bad83ce15b415e942327252aa65548bac9f6712ec63b482b862a497c4154e4f8d823282632c3151c9d2c8e5918999248e31923a8c75114513ec69998e4104663ab27d7c0230466383279bc0d526c90aa61548f369f5b07749e94fab8c323d7a7d4c61520a93e9e07e93769edf083c6e64f6b889e48f2729c5211ca5324e9cf84d10cca324a5f6c31f17da45527afc6c520bd359615e8d64959f0c6c30f8ace9e6b185c7ed472b8c321caa38ec4bb0e3a146c79a4f518c3215b48d34f4f863e0d2279fc69b06153cf629285689e6b12ec959487984363d9a276c05109d90a4633a830526d9076614881d88c9f2eac2268bb685a321e4168864f0caa4e6274bc5f1072e135428186df0dc23a5a799c5d9229d3cc62f894fb0be23cbe281866309413c6e29484169c6f033c09a888b082d2d9e331866509aa38da568c57f03921412562cb6715a212ec5624f1588320b6a4fec04300d927b64f689fc80f701ec9b542ef85de2d141bf8b34954b3c1477a4aa1954a2a8429b8a209e0b3c1434cc69919223c1e2f38a649e0b327c9ce8a709dff0f6c8fe4efd808e0f6c036836707b6027273fc51918b9025e0e480451cfe025a77bc07100ee3f3a779cb030542315a774c4bb1a953b9618982d89dbb0a845804e21885610642288e210111395e72b89b69dab133c766c525082d3a2e8ac83629cff4c6c73f8e8a9d93042420a4e7fa636011473f4ead88fe11f40144e8b87b6072402281f70af64ce207ac66f01e939fe0e492449caf269428e8cac9c9b12ec2628a4a9c53276c30a89ac8ae731242b98c549c2710bc22b4bc7808a07da232cbc7016a1192708c0e9223138260cb85689bf3446450b84549bef012c0fb49518a2a25425f9c6c10d8e2fca6fad15f1b22355425b8d249be735fc6a185331b4130ee05480a50a992dae33e851b01fa4ba24c9cc3b1b1525f65b589ad0a2e3342221c443081520160398804918b12b43bc430183360c0446242df85be264c4be4df1a0c63f4c121906a9b0750dc6c14c7b8a5e14b463d4dc186220b6204bc09700d927d64fa8a0503ca079c5444db98a3a14644cb45e98a3a17a2232c0d908c9139e2738dae9b03199c33885d08b2b135c2ca43e587ca0d225c7c31f171e4f3a680c6791a01359634692de9abb0d9c1b24d2d802a4e2a683c5ed253d339e68f86151959320e83c90cf041e428a27bc0bf09ed0cee37786e308720cea63cc615167131c65f48c4f8c2a2eda61ac025003604525e2ce3918690d061ef83409747050474592e096132c244be80fd1789209e029859f104d0b7e16f8993863e0cb44c94b93a36a285a432c0bb10c913de20c842b0129) (ReplayFast.packedGroup 6 0x5ec25281f10052464c06d8313299e322ca20815504622694a5691670d12393485e456585be4df438e845b978623041908aee81df32e430a8d4e819b036c077926101de1a7c175823f01b60ef422d85650672267470d83e127c23b5487590ed019a2cca2b2c4d71c363f2476a8e870ce606ac1238b2a88b70a5406d44598bc6298214ac3af0283035c23140ef81b60d0406d83e102822a9c5509315091e1a7c7618aaf01b6137422c845b05d64f840778339133a39147be821f145503be0bd831303562a342b280ef016e04ec1188e11019a288c8b0826482832a9c98a848f155e036c26e8295038a285c1f5934d02810a5655380db155e0f8498a848f01b6137422c845b0d3e0bac11f83bd27c2050406682950672267487590ed16673f1420e8fe6852b1594189817b0ba606ac54680b7095208c412382f3061a4abc14a8d8082831a7c1758677027606ac54685651da20474254932301da2cac19c899d1016411c84c814096570c4c6904aaf81b6268c8af8aa1068315ec30f834095534c54346848f12fa51ca553d21d195a14744db4aa18d1a4c5424794728b1f163c9e945798d8215e254ac6730cce49c46c04a6fa2b2173e26b84a309ae173c0844a2fa782360a1d6c3f5075a0e9a511cee505e619cc16592ca943b186465545798d8615e49a3924713b928461898025002e322ca67823102aa02da4e2ca95172926a6a008cf282e305c429793809037206c5998b429307305c18f8bba92a3260c28d8519130125364a88a2f0a2e25323a0c4350e8126764d48a1d063e26724d4cb710bc62a0a4ceca110bc62f924cbd49f139d253e0f594852812503c32594ad0f3212d439c8e0f1d0d1a6626b8e868cd3253c28d91728bb752a40f187751ce61aea2b8cb4509762d4a247c6c10d8629bc6ce40db81b6176a17dce4f294d042e8be826681b7036c24782fb0d3e05ec2e985710a523ff42bd861f1c7219a47f28f6903ba042c98994d68ae30bec2e980db0ae238e40bd857b26e6456430f8f69091e32a47e7848f01b615c42e9857b1fca077472786770d32535a443c0c904d51a66a03877523361aea2b8c48f05ef1a7c7fe40db81b606c42b840db891e1a642b882fb001e221c5cf8f33132e11dc06d868d23aa4f4c427884d10ae1ea417b877d18062fb45574571891e3f7c2b84997a9623f8c63e4699835e1a62443c48f133e393c5948c89294e1bb625f8c768d3306e434c45718cee123c4cf8e4f10ba473417d86ed154e15c455746ed891e2ca42478e4f0cee267c35d8775295228a234cc48f155a1a342478fcf133e393ca398fcf1652393c33b86bb0eea52a451145e7948a396a2b8caa11555131e64a8bfd064e26748138c84891f179c2b884c70ba6123c2bd8fe51f5a535a263c5e70ae2131a2f0c5111ad1131e26381b10bc1191e32389ad0a1e2722323c51d0a2233122f0c5e7270a3f7451989550a3a3c0a2b8c4c114a1131e2f38a6d1fba333451994d70d1a366c2649486891f17847834485938a143c4d442fb8d3215ec17d94d7090a31b434c82fb0ba6535c2bd8fe503ba4eac9e944858ba63f940ee85e722e24f4a17dc2fb18da0bec2f38a4285f70bec2478fb285f7535c34c82fb091e267c242869f0ba6131c2b8851b132d15c62e984c70976393c33b8aa8898f393c26391bd12cd131e6dc8646891f0bec34c85d3110e535c2638699090b174c2b885090a321a348ea884f10ae1ea43f4877d27a651d40ee80f7091e12149d3929f0dda53848c08c131576054c5f68bb69647003c6c58c4115d646c45ee4571964615c45ec4b238d1a475442787e923d615eca398611094e4a7c1bc81dd262d221e2638887098e4f4c0ee929f0c2248742614aa98cae470c59146479c9e4f4c0ee864706f24e9a551d1e70c8d221e5bf8975150a1b0c8df44c38d1a529ca3a86c301fa276a17dc4c3098e267c34c85d3110e2a8ca6b93f305f52a8e2638e4f097619dc3ba8e7f0d75267e64d861715590bee25d84c7274e4a7c30886eb1cfe0de418c84c71c9e19dc35d86570eea1ddc3f5935301ee538409e81b515461a7c635800f05f62aa2443c4c30d32174ca6b84c7110e07747278c9b155a47844cf4887898e393c33b93a7253e0de43088db90cae1fac443899e898748640ee91f123b63eb45bf8b2b0c2e130c58f51f1835e47c290cc6990ba64e9c94f8611232248942e9929f0c224e9c1bc9191036a4862912c3790c8e487628d8519135948664968646a3e31a342f394d712aa03f4a3a51b98f261e7c8dc51e78c9a12428f0c61716d5476e9e98a78a37f185c8dec51b1e0546c611391caa34f1a343618cd91e2251f282fc6c70d862a4a72bc31b0a91391633b86572466470c4bd82d4949f535482f85dd1a96346c72289d69427290c2ee8d1a934b269472b4a0798f22dfa448d1931376289445e88910efa0d1c10e8a4314da1b0ca1f8901149d252e2bd836728d505064a58a070282284a8d2ca1b0bba31328c9d1930bba4bda8cdcc9b0c2a31828c9cda30c2a337a7eec6c31fba393a666cccd19113ede0ee8fb68e4314543908a2686c705ec2e984a1094a19bc2be857f0dd604241b14aed9826187454e492d95da24b46864aed8a262bb28c8c6c10d8636aa8c1cb3916fe0fec5b15181a602124428c8cc4a17b42f4515ca43097629424a7ca2b0a3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbda2dfc5bf167129de28b934a93cb279445b81e514ed293e5748b55157125aea04896a913322644e94785819a357c6b38a4f1985182630b8a9c8bff185460944838c26456c42686c30d1a0af42418e6089d75024274c03f1cb215bc361868d057a22cc0f08e2d05ce0d8407085ff0b661e1423a84e909d618246f08b3b04fe48ba554c973289e2cd2550c515076916361da85090b192a4e8ac82332531176e63c85da8b1b4f4c1bc858d1f8528461db837186e20d924eec0bb13b9007600e8a10951b19f4a274a4f898a3ed2522c0c51c25074e32181d2947312fc7df4a2b8a463192512c5f116cd20ee012883a85ff01cc77b41d985fe076236dd26d002e104436d86d90d961b240208043166d01a63488068851f19e41474a2380aa483a509c4e5280921ce3608872854700c415142038a26080a472c6ff11c9277601c8b9883a71b340e949bb9c7a30924d9c50f158d26bea389440934b032482e49a18cfa508a4cec6c724651cc628c8730932b531c645496b97da2f824a7c31f1525204e15e8812924714445984921932a13144d74901937e27746b189ce917b19944d04899819a26ac2df89b48e3b291420580b31d364322367c051074d1816066838c890719dc2b78f0d09061812352cd1727422752153c2a71a4117862ca89c70a1e26aa2cac5110a3a330a2b2d49f132e1474667448f8a46319404585590a563ec20aacd991a2e469c5ba41458a322efa066c0cd0bc20514361931502aa1164721848e819b165406d85650af603342f0817b0ba61a94a568bd9001e38e430f8bc51fca342441d459581b615940668a3d0bc2174c3088595253e07749e98a068d4b178406d80cd147a24b433b86b7109e456c2f080db019a28f48af456581b6033451e85e10aca1b0c3469193144a26eca3946698dbe1b8c13345e1836203322eecd8b0a2a338a2edcb7f16da2d5c4908b388b1f24ec72c89328ae74d5c5bf456594da17746d1448f9466178c66c4459a2ee2942167cd170bc6290a0aac4591afd05166cc85e314d903360a282cf019a036c34f85d31d86123c0a287d516fe2d2463c86c30bb505160a28155059e149406d84cf0d1a191c8c286cf0da2248a242c5e10909051634f80cd059e036c0aa85250372174c2478573057a46443468677262a051435b8a650f421ed44279133064e3682247c4cf11c20e5c245c12907e905560aa8a13133a03f42b292d282ab2a9c245857b0ba60af40aa91910b1e12ec24789c08b1f19dc5218ce70d761dd4a0394a903ba3f94565448f897603bca0d415581b60554245c48b057a1b4436783410bc619a2245c48b0bc629b452186c30ade108c528448b9a2e275407e92470f361d5c2498d42884712ec235848a859f19dc4be82cf16fe1b0c63c86a50e3a456a167c97d0846036c2c78397091e464c2e98899059e12d474394ac91330e5c9e9889903ba1844252448f81b625f4211858f24c24e1406d83970ba64e9c0ee848f1179163e2c78b6d12fa2dfc63c868d27de2d220b6c13d02d9230695989c08b2b339c2628d8b0c2a33422c7d15f149e25f421180db02ab19dc34693d323aa07744278d070c22055435b44238d3e3b0c2ca88c10846036c2c78899a94e4b4ca5680f723c916564d985e319e9123e25a83971d0e52b4167413f8d8622640aa40cd827e036c066848f0b2a191a3eac7d512d614644b447d58a361474596474b8e9626d428c89aa8e97146c28e8caa891f2a9c066c0db027e123c2ca94ad019a4e1422586770e962a1459c897523064cb22cac39708ee16547e4843a8e97464406d83970ba60b3e33b86bb294e0af43ba84b51f6e0b3a247c0cd23224e142478b490bb724045ab448fa70a19dc8c886bb0eea529c24789b709762702247d247159652a4515413f8bb604fc0dc897c88471a243ea413f934a1a34066848f0f9e112c06d867710ba1ae48b2874b129e2a145bf8b3916ea25d45c3924901061644211813f2306181c7258594929f03343e78677091e1aec3ba86b90e96269422580db294e532ca0384b501ee396c4a783790b223b54344494f8f9e19dc511894f15f62aec55b8ae09447336451c89d4934b123c51145db891e1a3434f8a231d8603343e785db0a12248e0a2892319b1176e247869f1d8603340fa857305d61f3c33b86bb0efa26942ed93f114e528e69248af294471a7c76182bd019a1f3c1a08aa70bc652144f849a5953a48ec581499d92aa17744eb43419a2e506c4ea40cd868206e40664145857a19dc2f18a6d12aa28cc2b7851d0289248e28e89d4828b48dc0a2434181b6248c30f8a3901b6248c1a08a4e92472aa4460c6890bc6224653084bf14a11f563468d7f13aa366428b86c3262a51ca38ecb6d097e2d5a344cd7f097e350a2b2ca2b0bba3ba468d44c396da13145a441558d86347c2618b7e819b033406d869f02aa175430f8a3882ab033434f80db02f6174c2ea91a529aa38e430f8155063a0ce4448856503ba12942828379247e4d34337868902b2248a2b2d19327a628ac2ee89d723222dac68d4155819a174c34f85d51c7208248c982eb01b605ec0aa837907360e4c1f586892892159485e8f7d0432426a344d193134a34dc85e4155819a535434f85d50c3e464c2e984a503ba05545ec90bd0bba275c3ea8e4482ab174c34f80cd0baa38e430f84a70afa) (ReplayFast.packedGroup 6 0x329a0a2c4b51cb6051407083970e2a10543758cc6828b1a343518851109e1b0c33b8615289e3d7c1da85151385038607084c9098232ca070cc5d097e317a01fc0e10022004c0d884b50d1a0334351884f0f521b0c01f9385001e0ed40a281ed158a4bac4d841ed8d1a1a8c42791eb116603dc540803b057a21343cf87a90d8619dc70b8e5b08d22ec45a08845063e2cec8aa91a10aee1c6c06f83fe807f033425a915f0d1a1a8c42787a91502077430f88570efa0c6c9aa91eb116603dc15e884d0f3e1b0c70b8f1b1cb638ec1ce81fd1762313c1c6401180220334361803f03da1f540fdcc79076907b601f80110d1a2a9c0f6403f83620044346803f1346176c0f6c6c31cc218546739217135900fe008868d019a1b0c01f9385125a0e3201fc01100261a3407080cd0d8600fc40d815598f20e32080c7e90d1a19dc2358493108a0b1c080403f8636187c34680cd0d46215c3be884f0f522a040ee9355125a0552008c0cd002200fc0d8868d0d4605b60b6884e81c7038c4b4850f12dd05b633b8975289e2ce2071d44f124500fe2ed801180261a3406686a3109e47ac361869f116603dc00884d30a4a06c491c85ff1766103c01f86471cc100fe30082eb22050046070801112fa0334540868d0d46213c8f588b3007621343cf82bd05ce215c3be88550ed21d8c3618e610c2e185407789ad19a204647f0893f069214ac298852d0646157466280c5251602540b6401181c2033400984810b0a1a7c0b2803f02aa004407186cb001e070630f87052829004607080cd0b0a12040b2803f02aa1b443618011001e2edc7218b2280231a3406686a3109e47ac45980f70b0a12040b2803f02aa1a7c30f81c117621c1400841c18da214a45d989ef02a62edc3618e4317b9055634680cd0d46213c8f588b301ee21543b487190d86398430a938501de33444788bb7091e331423791530c0238b2071cbaf0a2a2f2201fca810d1a1a8c42791eb116600ec15e884d0f3e1ea48d8831f1676472c38d82e501c607040f681fb0205004e06682f7007e004c2b8868d0d86184c7868b4909120e32009c68d0d46213c8f58013135206c40aa92471379055634686a3109e1b0c9ac86a4807f0bdc34680e1019a1a8c42786c302aa00fc11d8973168a4bd49d0423b8d1a1a8c42786c30c262d249d08974807f033434f803f04761b4454f423b8d86033401f82bd068100fe34686a3109e47ac4598a81007621343cf82bd05ce215c3be882d0f521b0c309856f2896396401f881303c2120c7308e2d20ae03e428884e908e23d3c93185b106461e0c3e8922f047631fc6f0415582aa2dd40aa82f7019a1a342df415582ca0bdc07080cd02aa00fe346891d289600fc351884f105a39642b78613109a1e7c3d491eb0d860af445981e11cc238b424182e709d611c4239884285ef1a3406686a3109e19dc17b85b303621634554868d019a1a8c42791eb0d8622cc07b9239090a4c541c6458d819a0bdc2d981b1096a1a3436186131e1a004c1bc8e870b1916ce06685b3096a1a34066810f0a52105c1bc8f0d0d110bde30482f703622dd434680cd0d861a6498a8e608d331a34351884f23d622cc07b92390909182617b852509a61a3406686a3109e47ac36186130ade512c2ff8379082e3a1c087858d876a0c964ba851116c50bde06682f716ea033417b858c82330c9408c82e48b1b1a343618f111cc235fc28a8cd885ef1a34351884f23d61b0c309944b0b1a29dc34686130d861a8c42791eb289616341bc881729320bda2ffc8b30ffa38b22d9c68d0d46213c2ff801312e216ca2ffc677251a2aa45468ccb097e32d22d9c6c30c260ed2101c3791ca5038610180cd131203842d98203019a182434686a3109e25fc2ff84c1161e26145468c068bff1a343518851109e19dc2ff869912a211dc453944f0a223022453c9811ebe261a34cc5ff0d864d2a304c525072e1c5434c8fc901ee044433786c30d1a1a8c42791eb114e18241c688b315262592453c397023607740f782d5114e29ba4a8d1eb1fee254407b944f116625924bfcb0b12fe2a345fa49519fee03dc4598b0c81c3038410180cd0d1a1a8c42791eb12a22c4c4c59247183d254630986c312a20ed2070c5b304060334346852509a6038407b841706f23c3462440e18d1a1a8c42791eb0d8619dc07088b30c263c344b286b706f214447438b1095271444588498996321a34351884f23d626449238c228b67080c066868d0d8626242ff838c840706c42d98203183a30a460586c31f71080e066868d0b661b0c54985ff04052a4e3618c191e023012506d23f023516ce34680cd141a45442d993a2941b31042ff868d0d8651cc28a8c1293df11dc607928a8b6752641bc862d102e1c6405e8a3d181a30f46158fd7186511d6a328b7e86c31a34361838c81c322cc58940138d1a1a8c42791eb11662a0401d884d0f3e0af4173882d0d8619dc309856f1cb23c340f080e127420ed442280f9151a14441b085b3002611d438684c10711038601d86a3109e20b436186770ade396478681e1108a03841b08841109107f68ac8673152608cc0fe93b71dc9253ea0380cd13de1c6ca54894e93df27bc5f68a0c943b287468a4ac783ce501a53bc97514ee2db238dc68d280e1c6c10791ce955f0a8456b45bf8b7e2d2217bcb3910d6)) (q (ReplayFast.packedGroup 6 0x3e45bf868d019a1a8c42791eb057a4b7c07b83b510aa1da409f94a912a507ee9238a40834f1a3400880cd0d46213c8f58b7f004203e415e92df01ee21543b4800f076a04fca5486c514ae00445bf82bd019a1a3401092df01ee03e4351884f23d6501c42a8769001e21443ca80fb076a04fc42691650ec614845d989ef027a24046c5893f0492282a09fcae912c233fc3ec8ac90a422ae438a81a681f719dc54d8c3f131e1f6428b8c21182237947af8083186e1484729871506f22e845ff40f98d1a0334351884f23d600840088b7f057a2a0496f80f701f206c407d89d3248e345491c8c9d1ace14443e783b481f70af4066868d25be03dc351884f23d619dca068961248e2b2491c8ff715be33fc2348511108a162c1da40f9802200845bf80fb0f9e04fc00780f8827f1f3c0668a810d1a1a8c42b877d109e1ea48f5896b019a2ba455c905f154103ee00880fa82331a8c4278851102e0a3a080c07d00f2481a07dcb7f188e1a3406686a3109e47ac5638a1880431a3406686a3109e47ac010801116fe03ec3a58101248e339c34680cd0d46213c8f5857907690406008802113b503ee07d868d058e0334351884f23d600445bf88b301ee0084269852524723fdc20b8379020223841ce80cd1502077434686a3057a21343cf8d4f127a326c0fe84c11c3a2fa2080c68d019a1a8c427881710a219dc0808595262a033408c83b4820326ac4e98fab138d03ee066801116fe1a34351884f23d604fc0fd80fb248e339a07dc13f0022008434680cd0d46213c5bf81fb0da21b3407d861f150207743f489cf136a131408089be83f703ec30f868d019a1a8c42791eb00222dfc45980f7150207740e08ce31b161a3406686a310aa1da463a8b55193504fe0108011019a07ec3a5813f076907ee0088ce3058e03340088b7f1502077434686a3109e47ac45980f701f6187c0e0802110aa1da44269165120214741da81a71b15070626b839708aa19bc20a41a798ea2d547274119851e327207dc02100220b1c98a80f98d1a0334351884f23d62dfc4598a81007621343cf82bd05ce215c3be88550ed2205c42880fb0e96070407c924711f6342c68a8cf706920a3c0f084bf023215642ae83230a62069c65541c19242226207dc68d019a1a8c42791eb16fe22cc07b88550ed2205c42880fb1356333c66b8cb70a2e0a3c25f8e5d06f2394c66140fb81f614744cb40fb8d1a033435188510cee3d7c42791eb16fe22cc07b88550ed2205c1da864b01f607047298e5b06f212d426b8593098e2d546be41c18d1a0334351884f23d603e41da88510cee3d7c4598a81007621343cf82bd05ce215c3be88550ed2205c69794eb1ace246c25f811906923f8414781e10aba0c8c29881a786f63daa07dc9d3138e080c147403f8ca21252010c1b100220b1c34680cd0d46213c8f5847510aa1da407d8021007e333c4768bbf0a26069c36286c70382330a01fc02101f60b1c0088519007e1b346c581a78c3e1a3406686a3109e47ac23a88570efa21543b487e90f520c6c2628b7f150207749aa823b02022f2c697890d091d040623581fb256500fe07d85190042187c34682c7019a1a8c426879f109e1fa4008803f1a722d9425d92b3190e0de48dd8b7f1b0a297c54094a7279e0774a758bdb08aa148c0a98376807f146430f86810b0a1a3406686a3109e1fa411f80110d3e13145bf8a81294e2a8c0ee86bf06f20dfc22a84a51c9e19bc331857b03aa0bac7498ef107e20fcc77581a71bb1008607d868d019a1a8c42787e902ca004433b802111d6333c66b8cb7177e23a4289846b25660e1c1be82750d9a16242118101007e211213ac68d019a1a8c42787e9199e3ad407b8b7f199e144c4768cd70d1a033435188550ed2529c44986c70f0a07062478bb4804303ec34680cd0d4621543b4884f0fd2004428c8021098a1cac4988d411d6a03dc0e09315128d008669c80211af907064e5848f193903ee163801101f6347c30f868d019a1a8c42b877d10aa1da442787a910a20c6c0878a3d16fe2a040ee935519c60c6c71d80cd03821b440778d8b17d212fc8d9848f147235ca0e0c69f0cee3d7c5ea81c081f7004413a8d0b195633dc50e851516fe12fc47e868d019a1a8c42a8769109e47ac45980fb01ee1b1c9c3848f178109d60088ce30022177498a80cd076a1b1c163801116fe0c6c71d810f0d1a0334351884d22ca214433b82f704ea3d7c1728597096a396c6bb42758c3209d46a08d631af90bde1fc85151b1e27ac5ed42e5819a1a8c42a87691cc2165c5ec94ad091e363a163c01118a10b160f88e8a847713142368e3503f738b41bc856b08a907b62ba86250cb5051615e8fea81c71e34137403f858e0b144204013a42a236a008c03f0022004c34680cd028a038c06686c3169212ec59786150a320ed2071c4b50d46213c33b81b101c607b4a27896d0982259a0f6cb2f09822c7a071c6a3109e1b0c33b83971d0e31e4071838c828b033436184c3028a3ef451e897103f505162649460807f00fc34680cd0d46213c8f5814503da18546739247135907b606686c3154e0ed20a2c0cd0026004401f81450d1a1a8c42791eb116603dc25a86c31cb623840f68647076907b630a80ef098231820a2c68d0d46213c8f588b301ee2a040ee8677028a2484a2792471946) (q (ReplayFast.packedGroup 6 0x1c260d781b91a92213c8f5816d01c21cc43a585970e1225323a5cac70bc11cc634386c101c251641c680e1262916de1c28b4c82db2e1c070869f1d8616dc070816d0e622dfc97a874b167235244278817017a0de4435949916511d2e40d85968e6306d40b6472b865a2c1a0b6cb7f02da35222dbc0e116e9074e0e985b707191c765728da08e37223c57947098b2e478c4b846fb8e86228237cc3190ad507f618d81fc8ddb119c51446d183c6419a353c0bf1c411a8636286c3279a53aa0e0d3bd21890566290815903811a263f486f88bcf179c72d8e8706d21c721f6c4770a420fb2210d4a108423232315cac31bf110862608d3e87db26ec24942fb87360e4c45f41fb94c21454519415587d20fb42b440e181c206bc00841458c2a36aa070c0e1154e03340a28d1f19ce0d820a2c68d019a0514351884f23d638a49238a06828b05140708aa70e1105160708aa702aa03340a2415582aa276a0a2c68d028905560668360827f03f475e924681c31a3409f80e1072e0bec25a8e870e2e0334351884f23d60554210868d0d46213c8f594a9270a07ec67f838c82ab1a341cb84b51d0e03344b88b7f29ba055209fc2fb096a038438b80cd0d1a1a8c4278a0123d60e5c066813f0843046c33791f285f703841cb801105f60c5c30f811b0cde15f42bf862b0d12108217dc0cd0e2e03841cb868d0d42213c09f91eb270a0beca5484d71d0e07ec67f934a8843135c76442fba70a1d2a09fd1eb0d1a4e144a68a0111660e3407b86c50d861caa070c13f0e2e0384066868d0d46213c09f871b0e2e1d8c17ac4c90dd904fe09f842100221c5c38d82fb05ea25f4a5386c319c50bd606686a7109e1b4442691650f52187c18b869f259e0e74275807d044a0e5467582f5176e52dc1198cb90b4a03cc18e89af19890bee09f871719a104fe38d86fb0e621da428a813f05f51da638b871b019a1a9c427876393a22a346c547318e2e1bec30a8d8b027e326a38dc71712e2281c384c0cd0b2e2e1a37dc6fb14521324066868d0d461bec51988550ed22d5451446fb8e2e2982210c7170df6033438484c91f9e393c33b868d076a1a8c4ac884f155a108407047098e2e1c6c37d80cd0e121a34351884f23d61d8a37dc0cd0e2e4e1437d87310e361e0c09f8aba8e630334398871b0d1a47b4a5447318e2e1cc23c1c71715d51d8ea548aea8e6319dc06686a7109e1cc43a5c971268e4d2a398c6cd16da25d4542842116711cae7298a568e37033438b85dd129a165c539471783720042384c7090992537a38ac6ef04dd1c265a884c116491bee7278fcf2695064e09d819302390c9645983248df3479c35b46bf870a2b4a352c219212918863108a7083b7076c33a469980fa01e405180ad28a11a2603e84ea83b7076c8ac46518166102a310cedd18a918762b7880110061e7439f92d1207618322edc5db0c4117862f08a648c2f083c17140f58ce203d2304c46b096e1cc2300c619195917fe1c28f508bc3186451945dd93e2187451945db8a16145451645c38cf220822dfcd7f0c3233422dbc645098916ce2b685b68b63186435d45598ab20c9c5c845958c32186c54b45938a32511a2c6cdff03370b6419f82d90336151a2c4c61b15d515e61968327171515de05a93c28ae3349c9c68d1e8ad71b24807455d8d6a2dcc8d18739249515665ef831f188914c634986fb0e1221c2242c6c10df105c60b8848489d750ec13344e989d234641bf838319b513a61c08383195d131e36490f8898b19e49ea44bba58235aa247c545091d124e44e8500891f058c887417182e235c42968d4c890b05c46c440098d920022241d03121de0b74850447581062e321bbc47506ee0f441e283cb1f2511d61bb8475078e0efc7d044759f320f34897446794c21134519442386ca1bac22a437786ee108c1e083c31f49108e7ce83c922910ffe84190ab04223e3a147c28f19350fce3808f3e870f42ec11680bb1fd90df688590ff083e3fba1bdc01b076d0dde89a912b079e3e521a0c34125623d6410a906c8683425443c905a864743cc81982dd21490bde5d4920106b50b9e63987c518f63232172c02f005a0002125c73d0df5058e1258162858f1c5c3f342c58bd6489a147d391194109d62268ce882c734ec6c9853702c5092e5ae8b3d02c508ee2358d56840702d494741fd8d92148c2a441fb83f61474287895e83f7256c2888ab4838311dc4f783690961069e288850f134d04fe2648b5508ce457207dce3903de08cc2e181da80430b148ca401180222dfc15e80cd00421a3496f80f701f606c43a592390bc103e64b080fd15910086010938500222dfc0668a8101f2078c34682bd25be04fc1da81a712a603f452041a780222dfc15e80cd0d1a4b7c07b80fb247252b207cc01116fe0af4066868d00424b7c07b813f01f603e44b080fd1592149438a923915aa2aac67f9385298504fe0d880fb81f600440108b7f0d1a0334351884f23d6215c3be884d0f3e1ea44a78a9b2952286207dc0110042003c2b28011004203e45bf868d019a1a8c42882bd25be03dc427879523d6501c0ee800f01f621543b4813f034e092c066893e834f184457489610fb22b240e0899f0992293a09fc011004203e45bf868d019a1a8c15e92df01ee213c8f5800f10aa1da41da813f2952069c0fd80110042) (ReplayFast.packedGroup 6 0x7fc64b44bb8d260b8c56e87c288cf078c42d440783fe28a20d5c1ab192e32843498b29057a0ba45148c0103fe0c9c1f241ab9c9e1a6c2f584070a0612d40d5929f274e18441bc8c7709b2137c6368c6718dd06ae0d5861f23f609662bd85eb0d3651ac12c91fe83571a6c2f584070a0615ec9768367035651aa203cb2919421b7c38086ff266a300464481dd1aa60e8e2998c76868307fc111d4a90542088a173c32d0de90a9e0668a8083a7187c2bd87010d3617ac4b292ed0a0617440d5d1ff02bf02d46e5414989b205240d5897f02be11dc0e985a30bde13fc36f86e10dc623b40998f3b06f20e643e68a6f034e0a9c45381cb110d0a9e5e985450f9e0b9c0b186790d6a1ce40fa8339054e2a2c49f81e520c23d6c110906e854f07d4840880b0ff9074e0d5814909b225fc339866b0cca1a0c0e98741054d0b9e19c82b10a8a12ec54187f921b1074e4c0813312fe13640d5814905ce1bbc0e9841685cf1364339866b0cca1a0c79d82a7a2de0bc20a4c1ab02be11e423d84770ce619bc153855f062623c409e819102ba14a4a468407075e02d448684d912fe4c5423b866506f206ac23c866f08d21da41d1885300a608140a4933106820b9ca56898f17ea2c2c4908bf886830d046c58d610c3a33421a0c679295a0d0425e8cb91a6224845ab43418682176c2338ef8829312ec4c481490a1a29941a084bd1afd101e53f884b25ce101a2afc2a70356136423c86730cde003c8b78fc11096157c0cd86e30dde168c20b849b035613644bf876903a7117415884770a8a0de42cd81d3097620843fcc8e11891074e23b867902c607d415887cf0a8a20843fc81d30bb6119c842855b13d920868718f79079a439a3fcc9230ff223ac7cf821b21091fe66ba82a1097a31022cdc45d03ea0ac43e7854505ce2624410859b20de3d6c84282210dd90a9e0af897f035613643118985130e11e423b86730b4617bc37188ed0732456498f87f9054e34844ca8faf001d261e23b82e7130e26244c582e7131f4a84650498b9c9e2fd46018bf717f61864390498997fa4a8464a49878cf219f4593450d8a1a32d24c2c3bd08f2471a4c0c4d908f6199418581930dc21da20a4c6790cfa2d7c5b48b7f166a05245a941ab88ee149466e898103561e924c0ce1b0ee114366a0850d1a552486287861d06b229b230ec3fb0c3a45b240fcae1054229622cdc8210b36207c3be8c01124228a24bfc15f09b2118623c86650cde1ea42f5946b08f619cc33586830a0623b436f800d2669057e339866b0cca1a0c057815f0f520bc20afc0af08ee057c4bf852509b61bfc268846092ff02ac71d948d0dc6168c696497d819e36f24b9c77d183525be0f881ef005119d633a81cf01e246724b6cb8312da088410c909092db3dc410b8f6292d70cb438548b78b5e085c53547fd8ffa22dc58981e3153125a6136826f050e323a4b3c6e30dbe0ac473a8e7704d925962f58fe492c30fc400848219042279a25dc4bb145e351a1c6c0cd0d0e0e324afcdb706ed1e56287879492b319f497445b98bb215b42dc4553929e154c98749538b7a3ca24a8c4d90c161994187494f8856104c3f1494d80ea410a25dca2f0975251e56582a1184524fe5b88b88927b247484190db04363e3a48ec91d1ee2087c834493194a2248e5578c2e924347d4556491d843a08847aa490d816a1032480c2171eed23f697c932704c923c6558929491db105420b86650dc2140a475cabb089a2baa474c5eb0689238653282a115e5229e45384ea80432264294810f0041236e13688a79e6e09ba071c7cd01c522761b2839502110e7630f81f1073a4b3a44cc61f0afe07bc22a48938cde4dcc8ac4887910e042a43cc53310f1223e1cb8fc890f31a44a1e873d284121ae3b691fd094d215633d867d1691210e33d867d1689210633c914e905b21dc2d2482183ce079453c481d8d824f8a2aec6790ab9206e1508a848fe71fcc92889f08fe707940f58a008c9b05d4135411382260e64812464b9b221454674438387062cb22ffc6790a3217fa2ccc6c10fe515762ae864b0c9a20742cc41e9889a07a240bcb6f26922d2a13acd9104ea327a409c6791d65200e28b850b097e26e23fec58513c91f669c48b7e8fa308cc9b347c5a64644623acc75916fd151e0a78546818b03140608f808f3f19848ec4709804e4dfa1f8c1af02310fa61f483f106c919160fa816c834f069c6b08517139104662c281188b0f0fec53641d38d821b1452d411983a6178c08c8a3283a7074c192c4cf03ba2a020e9cb390233046419281d30a3a186426781dd0cee1c743608e62864b3afc0e9c1190a3a186426781dd03a5046608c83250bc6255a192c975099e07748cf4119a6de133c0ee86191a92213c40b859b07020de48f58587210e04644b3832512e101a68b2879f00d1190e1cc84168b6f14dc3844597870a125208cc6190faa165c2db8118899f05b400841198cee0464322864324110c962678ed51d0e03dc19241a78a16069a3d4ca251d2d1e76360880a8f2b1b0c8b447858d8a36d2379c6910de51d0618d8e0c89f7144427d4291a5920a42142c2850e811e0e33e8bac8ed304a471b470b8d221c2a151c3c905451d8e0ff8d868e6350344f8470988de26ca0b6c0cd0e621c240b6874b23c629ca3a5c61919d51cc638480e11b41)))) (q (q (ReplayFast.packedGroup 6 0x29405380a91ba23f6403880cf1ec200b406a908f01ae428404390a5085a23a405c8afd20b2278c1c382490e4a09e494190a91e2a02241b4909e810b035484780a5014e02a46e88fd9019e3d8447480d72142013c0288afd20b242744f1824925ba172a005c0870b7619cc06b90a109ca002c04290410a021bac37780c91fb2059c7ff80cf01aa423c04a804f00a22bf482c826f213a092420f89e8812b16ec272800b010a41040648fd902ce3ffc07380872516211a042c8050b76002c0b28301213603c4052815b060a423404390a5031e035c850842d0172021484780d11ec201544258f44810b16ec005816501e202940ad8305211a01d4180909b04fa021c852818f053a090c47080d72142021c852842d0b7619c4333867311d202e47488e9500b6015401690bb09ee025457e909f083e19d484e400b81ae428404390a5085a23a405c80c91fb2033c06a8f61211e002c2aa90a30136049c8148085028e07e48204085805a0154038875b0eba1c9c39a82d713c60a7c04241f981aa423c0678f6111d20a443eb409b810e42940c4818d1085002e06a80cf01923f6404390a503f2026c0058773213d07e605c80d7214223a404390a5085a03247ec80cf01aa423c36b81f9213a16ec29e86a72052067c84d827704591b5e36b87e108ad1a9e04390a5015212b43ed41f9883e488c43140878d4e427405180a9014e3cb484780a51ba23f640678f6101ae4284043841929ca427a043c8e913ee1c94941802d0b76199c33980b9014e028c7488e9514aa00dc043823f04860a4482c8165211a41040e6805303f208d40b394b7072a30d47ff46a7814602a40538f2d211e02946e88fd9019e3d842dd86670ce623a406b90a101723a4474a841f0d4e41045ce8a5502ce08fc1248fff20b2039c027877b03f20d742c292bc8d4f029405380a91ba23f6406b90a1083e028c796908f019e3d844748a55052316ec33886670ce6029c748823f04860a44846422d9ec200b484780710b7623a405c822d14122bf40e68ee08b77201435380a3015216ec0538f2d211e033c7b088e90fba2952353c5bb01ae428420c841f213e539484e45bb81ae428405480a5014e3a4474a90a5085a1a9c2aa90a3019e374406a8f611fb2423c3ef88eb07c60ee445e85ba91d723a406b90a101723bec47647df8d4e029405380a901ae42848528dd11fb21554851841f11d51f7611f8249048641646ff908c8d4f035c85090a5085a23a40648fd9019e03547b0908f005a1dcc84f841900161a9c14f927e8ee7033c7b0802d01aa423c3ef80d7214210b447480b91242114493f87dd15fa4a0c16d823f04861dca490c0d7214202a420f8cc92139110e08f902886d3107c22183692139212e474884a8fbf42a43ef80d5211d212e39389f68fbf035c85088e9148a1f7c39380cf109523b650489e2900b03247ec47db9b96428a005cf61005a0154847807101ae428421688e90172029c20c86a708a249fc11f82430fb62bf4846880500163c5c8208303213523a606b90a101520ef447490a3077e386484e48e9815223a4475cdcb213923a606b90a1078623860678f60914f08fc044487794aa00dc11f824320b21dce3b9908c909727dc7b04843a0823b4481448419c6238bc37848219d5a2d1c01447c3913238e42f894ec8f0b17442238bd08ea31a6c2814741a6e22e12168c67b05a11bd63ba8ac6807f1d5c01f461d8a5a142c81f45db8d824ff22cdc2e909fd157e37f89530a061a6c79445358bf62a92263c533278a289a20dc6791085101e2728544874741fc86a82491fe10d1e0fa8e8505ef27cc17b8b7728f22a1a17bca6716ee2bd2004c6cb00da02a4901800885cf1bfc90641d38d3653120d5cb290356327c26781dd150206ac0668c9e835732841738c8903a606ac6488e4f18ee1694437884118c10b9e0d582e71802137c174854b0bea14fa173cca10362074c0d58c910cf231847ef86190f390a3e23785370f09074e0e98a29035632445948ac70eea19e47278fbb1fbe1aea0e9cca1064e300418e8a29035632445948ac723860cb45d5867918c218640e98f6d02a63d7c64041d38356324430c8a2916522b1c3cc873f0e721dd40f386791c9e089464d8f0b1bc2106c35d41ab98ee32840e98bab065a0a3c0e98bab05ce300419c8ca1065a0b0c0d590f100d21ecc60d42e79942074c5d5832d03561c042868c77192e28a4173871f10ee169417b428f99421a4c25a84d909be31b4644846b0a6616949bd887083a706ac65081d3053a0d1c6008327051e1a6ca6284b509b2137c63b8c6d257e3222147cca1053a0d1c6008327165219f464b828f0746101c1898ca515590e8e65086ff07463222203cc77194219fc2998537191232040d884c71fbe18443ce428f99420c9c15e828e868f2ca415e81ab19421c04188835b0372143463b831d1912325c299828f880e12ea0e9cb2903560d1c380850d03a60a3c29a41d39652074c55681ab068e1c042868c971452078c0ff9067264e416229acc7719420774a03879322ca289c17bc1b91911074e0d583470e021434188853505ee28a4147863303a5143634d88e883a706ac0e9850d215114d630f81ab266a325c147863321aa4c9c29a8a28868f2ca4650869318020c9c42d92a7068e07743da91eb0ea2187c99a828e8a1b) (ReplayFast.packedGroup 6 0x47f40938445214a00f47b08e1b2142030c85484290b5a01447ff802f00aa048484f8077205206340478057211e09e41428a232136235c57e82031bb6167c02982571ad9023e01e8f61018642a4090909f00ee4234918827f0a8249ba02bd0a9088a429401e8f61018616b402a8121213e01dc02b82852135015e05a808e807b02e409a90a300ae4284090909f00a23ffc84e803d06be0efc209848d071249f43e384e50da6039c1f390a7019a13342a8814681cf01447ff909d0242427c02b90a1082604d4851848d077e316c84e8121213e015c850813521460efc0288fff007a123493e84e508263b340a38c5e80af04d41f580e7214642741f0800b013e41640c480511ffe037402b8121213e0d7c01e8077020a16ac3a780f0820b048484f835f083a01447ff848d007a07cc1c780dd03c204140eb874483e701447ff87c103af1d34078ccfd01e104c6a1580c30261071e0058f22833b037c8204189a4ce3f620b4c5fd080e4c3a098c72d0e1e27fa090c3f7046903c628390a481d73d8485190a100a23ffc017818881d30f1c0d540e7824640a205cc00b1ea5022622681aa810b50ac0e3894e80a3110c090909d00a2428c07580391d223a54042802501ce03a40729041011204a47b0803301e2428409882770e461d3446280b8826310e41ef85c081e304a47b08085024242747488e95048610bc2e390a8811303a407380250242427402890a31d223a541de83bf078a03c2042c121213a0144851800b010a0ef41e38168810b048484e80eb0072002c04490a50ac242840fc81291ec2021409840898112410402890a30072154425688c50eaa1d4c38887290996120411680eb13ee29347ec408980ae048484e80512146067485284ad031a04a47b08089214210b4121408981d636ec0908051048e3a1c0948f6105da1394005843900f6045413880390aa201240278fd920b201c44fb80bb0e4639a43bf84351db20224854419d81d6067417e8269213e1394090909d007215442b081292142154c7b0412180a2428c1b382371ec20f6c090902903e609f485081d718ed09f611b83eb1ec108de11b8e1b214108de11b8fd9010a106411ad3e1213d021602890a3079a27dc396870f0e4a4a0c05d80390aa21144217842b2152427c03f8877010a423a078d0a1214e10e42e0405184fa03c484e849d00a103c601c823504fa03c211bc00b01d608da13ec4dd0071090e07580390aa207e4a1581c70fc508d62b390a082f310e497740eb836200e205cc5612149028e2618816807308d4051811f046a02e41ef909f0486427405c83bd214e03ac85180390092010c0278fd91ec2416447c8591257503ae11a83dd017100e68148235007212b421d90a4807304a4814909f0486427405c83bd00723d84019817904ee1c8c3a6877901d509de7b0806713ee235c47c8b051fb105e6121909d02ca27740bc8fd8848708d41ea80b8846b08d48528445022d08d6850842d025a428c2aa80b9023e40a4121822d077a08d2121c4ad031a1d3440388c50a7a41042728246846b030c216855525fd08b60948f6083f3002c20f8131846e3f6205cc1310172427422e90a101e303c40d541d9857a46e44594131817242740058131087642844fe854509ca3d84a1587230f024c3c84f81cd8882045a098c131214905a64fe8f608263428c05c909d0252047c7b09029078e12b463b40eba6b6410205cc03900a3014442c403981ee120401c90a10172428c0e680eb2052075c0ec8f61018604c41b381f9021e2c944cd81f309961fdc369874d0e521de44fb938f238a05a20f9c4ad03e507e609883670072428405c90a3039a15540f9c867214904c60ec8f610072428405c90a3039a4274743814728561cb4387894f026107660e6800b13f9075e00583bf079a42747b0805100d903ae05c90a30072428407583cd02423d82075c0b9214600e485081cd03ae42942aa810f053603aa0ebc8691d0e0682075d09f214a252463e80eb2609073605c90a3007242840eb81cd213a3a1c1f38f6128561cb43878147129e46bc84f41d7817200e424581cd821e0ef405c80392142002c1c88dc707b63f647b080bf13ee1cb438781cd25c6245c84f90a908321fea0e6cf61005a428c1d78117214a0626216815b8aaa25da0a3c5550a8a429205cc4d7017104c614d909e81e30f0c0988f608173127484e803921421204098829b1ec2427c1e18033013750ac209835f25561c9201cc00b08be026c84e80a3213e0d7c240800b077a043c11b8fd9007210741c4870d0e5a27dc1f08f608147002c21b84628137002c3c54095a17240a2044c2932119021e1e781aa810b10bc21690a908924292005c087214a16ec05480a5014e374406a8fd9211e02147ff80890eb6002c11f824305224234820818903ae08d40b380df106d002e0448733014a029c0548dd11fb2033c7b0800b01ae42842e58f15213a49dc84f4089814a029c0548dd11fb2033c4258f60810b029405380a91ba23f640678f61005a03540058087214a16ec333867311d2035c85080a31d223a540738247208206240428089039a1dec1ae809511ae07dc0f985850b3e08fc84e841f0b964d0c1c540958b76029405380a91ba23f6403880cf1ec200b406a908f01ae428404390a5085a23a41c3827704e6426c0ec908c8113)) (q (ReplayFast.packedGroup 6 0x1a140984013925a12d4009810f1cb5004e0e0801285eb518c0d541c1925a07044968a3d29320fe43468379026251b20e0c5150a16132425f8c770c5a32c2009c1a702c624b428484b50382108470b810f08d211e423d841705ea1a1c1bc8131019a19dc009838901c207744b78b6d001e21ec5ee43899ab645e466543019142020217ed2d51f010b5e15e8d53064e4aa410784ba85a71aec2e1877528650a4625e859884f30af43fa88b2840f1a6c16942018ada2b1c0f385d91f8d07ee07e803f83ce0b54103803f0f3503ae30c851506b1020697b827914c203ac4aa808101ee280428b8a6d0d86532a075ca7301d6178453286c104f207ec519808101ee280433e91d70d7219543ab82d7040103ae53986c104f207ec04080f7140203ac2ee94ca81d70a445078a6d1b36187c53986c104f20c540fd808101ee280433e91d7071a1ad442e8657057629c439f916523863a3c16a80eb14d50a4613c81fb010203dc50086c7057e4bdc8eb4201821e290a040c08104020c041488b1714e10a460408a0105223eb40b6408194a20804040830107124cbc52c8a1b04f20bf45304389940209e45308301040214a433e84171ca612d452c86c514a24bdc30e43878dbe236a180c30106d329c4500835d899e0774153430192aa0c0450082bd04f2298428b82010cfa294426c854b1cb629ac52c846f25ee3f6c536430184f229841008a1b09b2396c52c8a5105fb14b49508a728103080417e8a710102522452c408184f2298410082fd14e2294429684e5060228cc26c8081035611742268545228d0c0625a83010356020617e8a7104021ea42f08a651cb6296413c81fb1466283c3638a010cfa267435a87f30e760d744aa831b1e363cec1bc80810b0e10921aec2fd14e208043d485e104f207ec50786c7140219f4530885d239a169c528430184f2298425e8a5085fb283c148827903f61b1c50094a727a6095c2f0429184f22242100ca0104f2290c496820114e2312c8ad93d3109e077451980e114ca17841c28290840309e44968a43140219f453082fd14e61b0410082bd0d2614e42cd85f114a229ac532846b096e14cc2b688451d71080617e820114d617bc34d8a1b14e6138428186df14a20c9c3498a01057a09e44968a430cfa2984235853310e6354c3f681dd0b16341c53242019402286c13c8a7305fa24b4521867d14c21a3c1008a650be229442358533057a0c9c6a987ed10e6077430884aa8403290c53985851402286c51985e104010bf65218a51035609e45308a7303d228ca13cca73140206e450d827914b229440d889550a220c9c33e92f7278d039e34980e682ff519c0bf42ed80b22532171d31b11f907a61bf81e885af14642cb427f8a1e09fa07dc2c901f50b462bd896485471b2c752429f828e2e12009c01312590a4e3479420852319ec344428d8d821c8209fc51b027d09fe30a8ab681f7160c07d4279940229cc0d889550372286c13c8a4304fb03f49d2427994e606e450d923901ee4e9213bc37f035508062d682bd064e1a4c36086790bfe146410086b723ee22dc3d082e284d317ac9d3425783ba0382123c5751f51090e1c991ba846f3bcc539423581fa3432116d0110d6640720cbc545032e0fb2101ce870f4907e62f5875083e74be4900826683db03f416841eb8c4a07b439e93b083cb0dfc63b41d79a2214120e3c68f254d06862be8454833b373c83d418993ea29a457b81e316f105fe1998dc082d312dc360867b27c5056e0ff8a00828f2e1c3608b390e2e2db428a8a07071904c60668f0c8243206c500410587e22dd2078c1ff001503ae0ee9334813319f404c40e785420c9c95340b987b247f204dc9fb03ca29f204ac0950122026c5798a6516ea078c540409b812a02443f9809b15022a1204dc091012a026c05c8b191332215c3be91f48173024404a940c81371cc450040958122455c0fa871b1d860bac04a861b2812178c0f581190eea39cc35d81b103f5025615887f90da22992048c2b10c4207d417b82eb20cd023e19b875880af3fe4803821b1e8101467b389011f4900f6053828d15cd002e00580511ffe048484f803d1ec200bc02b83bd013642741ea836707b2428485380c302f6018c3929229017210647ec80910f1a05940bf804d0f12410406f810309020e9c0478e39214a208404a408f8136427402b83d5007a023c07540958172026c84e805707aa4284090909f08323f643c68e9506ce013401e8f61077a01447ff802f0186018c392922902ca1e2482080df020612041d389a50e5a1c3c1ec90a702f610ac04790a30016065c2228563016e115c0d08271096e025205cc03d1ec2015c1de80511ffe00bc04d909d07aa428406180630e5a1c3c0908453213d026e04790a300ae0ef40288fff007a3d840178121213e0d7c246809b21420f7c85382a320b202e439289f700ce3f6441288d6817301447ff808f2146123401e8f610242427c1af8057005e0ef404d90a107be429c151905900161af49148389083a3f649fa816502ea0674424408f80ae0ef401e8f610242427c1ee83d7214204c484e405780ae071c85040578242427c02b909d007a3d841e1942b010a1c8c39285510f0205a49878c7b2149015e0288fff007a3d8401783671c360ecc8508429088a429402b815b2145015e1b383b3238e) (q (ReplayFast.packedGroup 6 0x222403b80751bde1d9c3b5873f05f101be4a0816f03620a8c037800e85f3183431f86ba854701cc03a82a3128a232c46182f90d22243a151c92b128a14cc487406f80de151417f807700e20a8c7fa806f02c50bfe037949b291a24b41d188ee80df0a8c037807300e201d418c815314560bfc7e58233046220ec53f810d081246aa18cc2a300e601c403a88cb06323f2c19e8fcd128a0c8446142a3854601cc03b892b1196251448f84f90a5e1d7c43a925a854724ac4a288cb00e601d415181750a46022c037883b071211f49f084b086330c6449543a380e601dc03a893b123e1854320431980e601d40a988cb128a0a8e4618e510642243c3bb882c82ab0554649416f82de25040f4c4df00450796208923482df24ac0b7894103ca008c26c88f709c2234c483892503d2237a0f2c02309b224b444a84e1096a01cc03b82a311ea079467842a3804613641518719101a12d418c8e5f12090c66296846f0046138426c82a310021ebc3f584b500e601dc6788379063247a449b4319a5da06ac5188b6511cd0a8e03980771bba454c47a416f80e601c44a0867f0e02008c1518b6d09c2136448488d5125a343444a86f9110a238c0b791d116c90a8e18c80230e0219fc1eb83a305461be41f0888d10fe138444181e910f90f86291852111010f5e1888023096a1c0428b889527d60f5c33e83e1120a236447a881d0c2a23ea1f0c517004612d4039807101fa05bc3b287eb092e3ad427081e583ca23721ebc023117622bc45584e1116207a445443cf8a2e145443f4319863201cc03a892b1112230c49d8517116a2bfc1dac61511dd0c66380867f063215ac49583a3912a1454477438f812e002a1c6d2fb04dd0e2601494b727fd0d6e3f98af286ab1f4400743339c463894378432d882e011c7e9402385d2008a191c1c91bed023604681aa860f167484b423987b2219a0cbc3330611056e4af81aa82b34be49938266822b01649a8411182b62dea050c20d267a1d0c772409b8142026c5a940a183ce0562046d1fd06ed002611c86db001100e617a80f08047028404687010616199c33283f300720204078820d05ea08243a1820b1b821bbc18c8019004606a405a92c7022a06e408b849302c6404a06ac4b9035500e60cb870123320c2c33283f31d3e10541b28e870dde058c2a280d5035617c417a81290102047c08880390ffe1e3c1a8832281ab3a7c743854502c60ef406a845d060e0cb41e383bf1f3d0cb689683cd1f2d0c1e74f8e87091d065e050808d0e020c2c33283f3233225f404081ff00160bd4104931b04164c9c37783190622008c0588057142e4b1c0dc8493032e058c83d90d104363e120e2c31706b6094c6e04171876e0ee4013917e81ab04a420a40a187e606e46c3870123320fcc0e285f11b4e02846a58533097a21b488740a18e0246641f9808d014205c40e285f11b4e0c2c33186670cca31dc183831d065a03545d343078b4a3aa44378c6923d6532421140d5862237041ad828701aa0acc2e6811a83fb14241b2892c838b020405081c503ce023416a87990e721c048cc85d30142079c96883f31b4507161f98d9682e305c41bc80a1011a1c048cc85d307e607142f88af925b2365a0e2c1b907e6361c380919907e617d42cf81710142352c57c8a6b035612f40f1907882e30c1c0b881c50d9e06bc61a41c582e20c1c380919912fa07140c94171860e1c048cc831712fa0fcc17a81b90be2167c0408171236a064a0b8c1fd0a8a05c401c41fd8e0207f45c943078e020c5c1f981b9011a0c2c330830706aa152201cc03920f608447c243558a42127c2a2817120250c1e380919907e60f642fa42359a9a34744ec8c9908d6146c25c9410844f3c642cc40a187e62dea046c3f3011a02845bd41a793b203f468e40f9846a2732050c1af011a0fcc9cd83f3011a346c04683f316f619f407b87010616199404683f30bae396c0b880a119be35bc23791791b45028604683f31a95023638083f30616199407b808d09461bbc17a838a811b02840b281a70e020c2c33383f301f2291c0ff800b041a1d0c98d8209264e0bd46e08019062e2c240468acd06aa089c69140f9834e1c04185866723320fcc050816501f2002c0ff8a4281f30c1c10687432636082499382f51b82006418b808d01f2189487b83a3065a2a3a07ccb7f12f203e41968d328143069c380830b01ee19941f99199071206bc1c58307041a1d0c104932705ea00640508317011a128c4ae89b50c4a13ba1c5c00b03fe020217ac743264e0d6a0d3c2f501fa069c1c4c389035e255a1c4c3f303fe002c1b0c20b041202d401383ba85eb2e1c0d3c1b9034e2d5c07e81a7035e27020d3c1a701fa1c048cc85d3035e274443c89da834f12044968b6d096e069c0e0c62516fd069e2998eb1144d004e38b915f12c2070425f82f51afa1b0c34581a70026181217ac0e103ba070425f82a716d907060d38013019a07041b08d388383069c00980cd099231dc0e091b70d420ed20e0c1a712c2004c06683611a81069e0d384bf01dd069e0668b6d1502077407085be82b3078c56941318356132417a4013802206e425a801302b2132425f8803026231da0acc013034e24b425a80cd1cb603dc6b28b6c826324b4743837908ee396c90a86c90d060e441cb85e70aca133c0ac94590ef6) (ReplayFast.packedGroup 6 0x8346f58edb00b6019c7428267043627c2033c0050d021ba437281c90351016e340823f03ea001476d8e8504823b02018c05b006217146f5808104360a2c742405b806200142e28eda8063001434086e90dca071400280311ba619fc737821f06d100c604280050d021ba43728081043a07146e4401f800a016c0188079003e02446e98de71b92019c10e811e812301e4018801f00b600140488ed71cde3b3c10f8591023f1a0433f86831271024601880858442036200fc3d5003e00c203cc0310d0219fc1ee8f0480cf37242c88dde80cb1a04341839e806300c41ee8031285e04dc77a4037877a019a018c05b00621a0433f8078806337ac7428f21010a50b40518e850062001476d80c104360ef403287290da61c9494186e70dd21b743728551006e0244420848d099e1332048c561023e3c942568e48806f1b9c37486dd0dca509442087ff1d0a001476d86810dd21a0c372826f1c2a092401b86bf1581021621c81ab1c32024202dc08500b60774340867f0d063b0c17581af019a339465f8d2516d606da156c0050432085c6e94085810a016c37386e90dba1b941ef82ad02562102156c08500b60f7c1ee8f21284a10e40928e49095a3c942b081168517001434086e90dca07160e492f9035342240fa40858d0210e403ec7090765016e340867f1bae016c77a807987be17ea02dc0051d8e00561108080800b01e400a86810cfe17ec00a800500b612bc6f5400580b6005432e8659000a01f4a358deb00364632002c005002a3ca2002c05b002a1a0433f80850bee00146f5806d81a20dec036408580fa016c00a86810cba196433f85d1095e3c146f5405b802a4d0403e80150536016c0d586810cfe1a0c1cf837709c615447828f131e3a0214784409187a20f1c784407d802a50ba03cc015003f1a0433f8f04802b024400a807d003e01e490591ac81b319fc1b440cb933a2f72048c0911cd60a2c32f86e90cfe0bac7718f3705b200445b0409186ae02441f38dd7035e0d441ab83bd0dce1a0432f86e90dba1a0c37280cb1ce250c40fa9323038a4464705823f258e0ccc3eb81671ca9032e0dc83570122028c1f18eee81471a0433f868301463d3448881e713523512048c0910026033477a81371e41024604880cb01b20aac15681a9016d0ab6340867f075e0e020dbc67f13bd0366340865d0cb219fc90f870705660d1c01e85d481971a0433f80a50152036406582ad07060bdc73e8dfd27c20f3c20c8e7881230ef41ca80d101b2032c0db93e10d0219fc67286830cfe1a04048823f076a3b0c69283cf0cfe1a04341892d0102367c6fa81e7070a15721e7c67f19d10ed66f58f1d1e26294c70a4395921a39d4340865d0cb219fc05b803d070317541c043838d0247e483281f4868f1a0433f8346870319fc31984e71e550df66cc86251b410d7e190880a82d748ec9ec816a80a3149c02843438a4a079201cc5ad007101463658050833b067483f433d925e2db20f6c51b03d90c6611981ef09d50c0e09c801685ff1e0c366820085731b1415c424da27e45342789052831b063412641a7834e2df203dc3131f8245bc03d88f085c30c9c4044235a9523b148fa41a7834e08d2151c6af0d623e92028c315276900d601a805083430e540d042858a6e24c213cc6810c5501be037828484af01bc91e424d80de1e4211ec64f17b9056698d815883cb224c44e84a283331e9c27a418f85c20e041c1418589b2008a0b7c50d0dbe4cd20b2c7c504dd057692380fd2751045640f8c3881bf0d5445f40bf81fa09e2021c4e1004500d601a8215044242ca01ac6a521d1005e06780df222a01b402180171116499c09a80bf21fe4054888848d1fde048c81a8cfd0e9e17f49148035209606440ae829b09ca441420e835f0862100205fc06d003602fc1d940df80da006c43340bf80da010c80a888b21fe499c7f78165017e412c06f8135024606c48888f1b206a123442481850e921d14272874d118a445499f8198817f0594036888b0032499c0378429016a43fc7f7843f088e111421c9105222a442c1be835f017e218c39787810806430c11e830321ea063c08a92f9001501de1c68bc680eb235c04040718cf6249a037c06f00e20d0c008407180de01c434680cd0d4501c6465807100de0fc44994071909e47ac45a806f04ae501a037c16f119601c4037889e80e3020403881e3116901c6150807100ea09340bb87b923e901ce0f1808080df0a8c037888d03ca2494039807700e20cf2151c2ff12560a8c0f2807700ea0ed4419875f079e0c641eb851126bd0f5e0f2807700ea24649b0851d11bd0c660f2891f0c3e250437f83b510661d7c41a87770cfe05bc03980771bba23fc2928e1f06310f3e0398077123613f448543b58b1e24ec4a0807700ea183c49b83a38d3617ac47242ff85460794039807700e20bfc492833d89f611bc48a42ff80e601dc6f78761239a13e448f81e583ca251217cc6790b610a8e037888883cb24ec0f2816f05460be417f431980e601d44618e5111950bfe03980751146394445242f9854607946fd88c28547079403b80750f5a1cfc72c860f126e22d44618933128201cc03a861f266a077470141e592760c4c15188ef12820be403781e500ee01d4444892b0a3a147c9b0854912650be637f892a854701bc1e786c1076a))))) (q (q (q (ReplayFast.packedGroup 6 0x147c04243558d920212147c691051d0d1e33e9434832f0c440cb403d816200f212bc69723a508e61b3823882d30c5412b40ad8a2605a201ec0ad00790d0e18988f0838b19b40e242478aea1a3c360824707f611b44178af1272a4882197c51506a90afe1bb851d06d103e607c8b6c8523435c82284f121b1056e414815a851b171457e42578596151a03cc3ad00f1078614881aa807715bc30986c3078e0d1c1bd835d07020e0c34885150a660a3472382bf133a1fb43148627007645d40f0832f0ab611cc238844f04ad0c66189861f09a60d0c8318318802300446cf441f8022192a20ec0110e8110660088da4882300449b84275802209d2201c011298110060088bf287f3004431043f38022139a1f8c0111205068e00881a287db004465f43eb802251da1f0c01119c90f7600888f287b7004445c43d78022244a1e7c01112850f1e00888ce877f004446843b5802235521cac011179d0e3e0088d3c870700445cd43818022310a1bfc01118a90df60088cba86f7004460a4377802233a21b6c01119a50da600889de86bb004458d4357802236a21aac01114c50d460088a74869f00446c8434780223162199c0111b5d0cae0088cec864b00446ac431f8022365217bc01117710bc60088bee85db004446342eb802228d2170c01115b10b660088d24854f00447ea416d80222c020a8d04d224613c488f414782a20212089c37d1b2d03ce23b808481c34be4104874326cd03362978d0c80ef499c12a807680cb2be41508c4c8023004407081dd054e051a009c8c1136d004603289611b3200440668d49109e1a7c14f896113aa2a3466c4011802206d4008864512c236644b080cd00ca352442691650026021416c8be301e60c746f991ee81e7495441586731c820dbc5a7401392c235fc4b08013019a01946a480110a163c3c18e82d917c60d540b68cd901e607dc6f486730226345a16cc9611a9221348b28df3147d03ce428831b12c203cca2b8cb507f63502167ce5301090b368fc8698856712a404242ada5160212145c57913050a1633e885c84071bfc26f85250ee23824101427b9512281458e876f16f909ce0d5837f19d509260a485d684832a1407e8aca845f3d242788f9084571bac38a41db89b6352a002c0050599075600281da839f001411741c5800a2a520dbc0050ef506ce00282f0801b001400641a9800a0db20c6c0051b8905f6002817c82c700140ea415d800a1efa098c005039d04a6002918e820b001437840db850a08da009c0db1892036c009810527763682082c1b10261036e08284cf03ba036c54040d9842e0202042c0d9010a30e208cc6c10cfa4fc2042cd7b010a06c40b192a0822b0af41938c6281b306bc04240a3896e1c2a048c3270f2d02166bd8b63010a036433e83270c8e1e72042c091010a045461c8d7b16c62b8423380808123024405181190dfe35e208cc0911af206cc00280a309be046406c86111c3e14940fc8d031af62d8c4e480811ade03f408fc1ff03b104660428c39012235e40d980a309be07e46bd8b6317ae0af40408d6f0d260c7c0ff83e481b3021461c40a39af6021461c8b630102058c16b4085810a35e4048c35d16c5021601184df16c602140488d311f4e2722048c1851a0502160c2892d008606ac5b689c31a1a0574694407987ea18d41d583a680cf19e430c82f922f63fa48d4871f0ca6185a009c01302323122009c01300cb1c7419281468027004c91d87b710a2456c3d983270d3e116403482bd1d85004e34686a305c2215a002c01302661b74372806700ca021425a80130dce1a04374867f0d06001477381b107ce04a414f8ef506664dc424682ce80cf01941ed801280cb004c03283eb0d0219fca178f0500ce004c09781ab010a1b9c34086e90dba19fc34186e51e12210403c84e880cb06ac04286810cfe0194a178f051e120efc78e4085802604cc00981351ddd01e62609424800b01e477a80051d8e004c33f86831dde3d340518217071e39c203cc3e70025019e340867f0a69016e1df81aa806703740c640319a2e007e07e89d4802719fc1b4807900b600c400f86810cfe1a0c03381dd006602146d88dcd055a37ac2fd809107c6379c009829f1a4a3394246848912b1024634087090d0629746ef40858dca0014374868103ea42240de87090cfe088410a8e9d1d4e3a242fd83bd04e63a9c11f86810cfe1a0c0428e9928561c8c396877f0e1e08ac2de83e31d563a8450f8a45002634946cf86091aa90216340868314b900ce03c86e5000a1ba4340803100ce07d484481bd0e12016c00f867f0d063b4c6e98eaf1d1a3b1c5cb82ad1db617ec0198a5d1d9d00ce01983bd04f61a040fa823f000a19fc2de8edf085e018c391877f05da48bc1958ecb069e0baa03cc01f000a1a0403c81f503964bcc11f8dc300a602147698dd31c0e0244767408581b201e40e58dc300a61a040fa823f25e600c400f8085042a3a747008e990123107c1e18a54810b007c03c92f301b2072c6e180530d0207d411f805b006219fc6f18dcd1b7e377c15685cb083e37ac39b85fb0e1e0ef450f85bd1bd901e6018867f06d2019e03380791b920854733407984363dba033c0051ba639bc1088e8c80b700c400286810cfe17cc2ea8deb1db63a9c10a83688063001434086e90cfe1b9401885f30baa) (ReplayFast.packedGroup 6 0x2b40798169243605a400780a7015905a620f800f04ea0d3c1788333076a10944b5401d8cae0ccc1da846f0c91003e15383ed06ae05a414f867d001e0afc35d885d0eea473419983b5057a00746298376803b0f3c00e829e82d3100c00782bf02d106d619782ea8213135c23c91590212190a0cbc41f133905fe195837d06da1bcc17b40e5815a03940bf81b9032e187c20c83f3036a3da4056839706ae15d415383ed0d2e174c1f185b5036e208a0dac0ad03720fcc31992e308321a5c0da88c904c906de14f867d015a11e40fe86b6836b0a9c0da41978c3e17e4435417f8372065c07280ad02fe0e5c1f98633036e0d8a0cbc3f30c66065c056817f080603941cb81e107be0f8c119828f08f215f4211428fa7c202b420c8697119206d4132c0f3088508ce292888f20aa1c0a0f0c1b9036f1064687921323f602b40bf840301ca0e5c34b81b506aa03cc167869d036d06d61ab840f063e101c1de91431e4e12141fd832a832f05fc07280ad072e0fcc319913b27c245140cb91fb077610e48a5841306ed065e71580ac82ff03942fc817f0eda47f4250417fa3f60eda072c3330d8206e42ea829f00220d3c04080eb06ed02de05891de803b4fa400e40ad81ca0b6415383330d8202dc0da834f015a0ed205bc0b7053d05a619986c105a605b20abc6c106bd029630f80a503424ebc20440e5854e0a7c33e83570d860b641bf833306ee14649f840cd81fa0b82053c0f306ce135c2188365072203940d040a58c3e19bc1c08e3306d5021684481c90cd100760cc80a7066a0c4c0ab82f306ae02cc11280a5032e0b243388673003a033415f8169081202141fb817f26c200420bfc11b141a21a20b4c3ed053e03341b380b7854e08ca053c199019a0c4c05b80a7016a0aac118817f04ce099433986eb2456006c20582b30372153205bc19903720a7c06683ed054e0a3c0668199053e078433993e105aa05a416580b685ab0a9c1f6867320ca4f8414782cb888a0aca0d0c409169e02120b4c3ed06ae0a9c0d0801102d2032413241698ce6033415f8225060a05a2147c3670465068614f80cd034208ce15f841d2995068633882c90596283430f81a1073a52da0f0c29f0cfa033415f831306661b041ab8369069e08cc008861f054e0ea41a3873f10de3a3c20c8d07076a09d40f04233876a033415f86c1053e06641b483570c260d1c437867d0d761dd42d2831d1b8208cc04081e706b20b54214841d01e60d9c2e74199851e0f8406682bf06fe0664199428f854e0ccc208829f019a0afc33e86c10d6e21bc18986cb06ae0b6414783670a920c6438244118666120414f80cd08224e941bf444182a602121f8c2bd0d260f920c8c191263905867f6904902ce4042072c0e502c2194474d43958ffa27b45d2818887073e6c2788f9e848b363412283cd1be10dd6609861518a10dbe1f883dc84a319f40b6837707da09440dc83f886a702040b6841f080619f4a54877528160cca18cc3b506fe1494199867d079e0afc1a98327063203cc15393c686a70afc1bf83330cfa1b0c1788973054e1aea18ad2c306a10b4e0408099053d0a3e1bf8cc1076909fe2878376848f003c066844884870e0c2b441ef92b2123416941a3884a33ea007c0cd001d066608c829e819b06c4066801106ae15bc0d1837b02a60ccc33c869303320c749f08395081214ac2348873057a0a7a0ccc1a302a60c5418486730331068e1a78333019a004433c829f06ae15bc1ab850b057a0ddc1fd828f076906661bd93e1081105a620483f726c10336066829f0cfa03ee1ab86c3054e0ddc1fd850f0d721d7c19993c90769033606683150d960dec1ba85490ac61c12066c3150d9603340a9837b06ea152407d8441081219cc1a9830881f70dd40da8116819b06d420381b506ae033407d926108ba09d418f837707f644f41b7840e81f703340da841907e618cc51e8456819b06d41de829f06ae0a9c18a81690cce1a146d681ef0486033407d81a306ee0bec19983fb063a0fac0cc91dc819b19f41ab841907e60332121c1b503de187c8dd869c82d306d40b481ef84ea0d5c0f7837904fd07be13a845d06ae0ddc16c827708a105a61238419036a0d5c30f8d07048617b40f781f1081e0ddc1fd845302d2341a22bc45d04ea16b42fc83d32295091e2d683f3036a0a7c33e8357054e03361bb833307f6091c066944c88a70c7c8a041698bda46ec2bd817b14960bec0b492010f0911461fd8a1306de449a13fc37707f609fc3e991cd06660d3c9c182d8889b1134880437586f6054c18a8395028e021403f866f06ea187c1c4896f09da11521cac15306f61082170c46b09290186170832500c20e52227c36905e22e8c1da444da21213c48244449836a0252221c36705650b4e33c82d2887f00440f3829e886f10942634435872e1172218c0f306ce128a1e9c42b01010c7e1f5831f0a5a0c921dec50b0a1e0db2031c3bd00c506ae1e981aa87870f0c0d5405d80ba06aa02fc05f03550f2e1e581aa8857177c0d544298bca06aa1e0c3c103550f261e481aa878b0f140d543cd879a06aa1e8c3d10355109625e81aa881f139420740858a020212210c4f3010910262588084829b0534042415782ae02121e3c40901090e0e2a1808482a7054c042438188fe02121bdc52301090d9e290808486bb)) (q (ReplayFast.packedGroup 6 0x45943ab8eb50072349c1888533147e2f0a0cbc1851166010a0c2c00f032e061418b818f035e1c0417a80f113ad065e02180fd030a0c5c01cc00f031e04c468d8701007106160078131031e010c3808199030a03f40d0831105ea03c468d4185801e07a40cb8131125a06bc021867d030a258c4db846b057a3cd44ed41a1801e04c40f4892d035e010c4bd94b313390666021813103c609040d78962832f063c0d789d6831f003c0d78043026218bc16292270ba602040c781e9125a34344e88d7f1c0a07ea0c7c00f031e489c2e982c50c5e065c0988551125a020402181991a8600fe702803e83334ddc0214197801e04c42a8892d0102489c2e982c50086349c68b86c10331063e00792270ba60b143178131037224b40d780430102063c36081971a2e06660f38601066d065e0078185026206e44968043004612d407e846b13aa381442f89da831f06bc02181311a4e03f44f041858262010c4e080fd19f105fe295852f06f611020b6c68f0d22352a0b4ce052079055e2998d8682a70e7c15290fa8087003c021815702a609dc59c4157801e0ba40ab82c503d211745b6892f23fa43ea0abc00f03d22db41748131073e055c497845d21f5055e098818f05dd054e0988b48829b10a48304143a63607d468781c9247e46ea098c185001d04be1c18f4a8253449c278904e8217042c04383c11f2d042e7cf83c9225903ee0a9925281c71a4c15e8327022a084c1f240db984630bc25b8a14818f003c34d85eb0a1a252c98840ad801e47fc102816f0749029e81b9117095a444a03fc5331a9501ce0ff8ce080c33df483a821b219500ee54185d9127d006e00786e100c246641b385250a061a6c34286670cca14a43758023003600ec3d4886a80770ac420386c50a120e543e781f500e600ec11b8e6d0d761dd4a03827b16f100ee1588509007630bc4988e6d0bb500ee15885090dde11bc29b906f1d020ae43f687f9027a0c74184803b010101ce158907101b6422a030c00f0dc201843d480730046081c2e985290a4a3f048b781f50f9e0ac41b386c50a4a14241ca863b011e1fe4089907280e7003c3708061040e14a429286d900e61aac00d8673001e008c8b7815c80e7003c37080610f5214a429286ef0dd6008c18586650042127c1f781932646038a030c0730a521494030801b08f201fa030c00f0dc20c2c33286670cc60184094407f801e008c8b783b280c3003c37586ef00e6008c08085290a4a01fc030802080ff1bac337847b08f2126c4b7845480e7003c2e983670a4a008c0398407014e31040078023185e0d9c292852d084a003c011845d00fe451a053c00f06ce14942038023015a117415880a70112031c8a390e301cb109449840c78a5e2cf2056c52516da1494370800f010235fc57581f90ec6088a053c081167208d455d407f8112304a039c00f06ce14a4292802300e6186c2c48abf0b2a1864559895b0a5e109437b4073801e16140fa80230ba60d9c36285250a1201cc4fa845d056208dc19b833d20d501ce00783670a4a101c2c281f50046174c362850908ba0e5419b8b6d067a510a01dc5d91389006e007801b0042149437786eb004600ec071800f0db2008c0fb813110a6072c34d86ab00e64f6c486883e80e7371c40c80c7177900ee00786e10dd61bbc01080230a4a00ec333850300c3167c071403b801e1b8401087a90a4a10d424f803b0266004201dc00f0d560c1a010c00f06ca1bbc37086eb1d3e4a1400d802300420184185869b00761ea40fb870903960eec054890d021500ee00786e106161a6c01d406182561052024c12f011900ee007802322de0ee2010c4150ffe003c1b286eb250a006c377802109d5006e00780230036418c370803b040e0e6420a804f009208ac48683ba8077003c83186ef0dd6006c011803b082a013c024822b04da0ecc143840c8077003c83186eb00a61bbc026826d004308ac14380231cd5004600785030d360232007c00f06fe008415f8011053e19f405680fb01c90086030800f03320bc419982a7053e19f4360885d25221adc43780ad0642354409e803a8023003c0308333033202b4008807f077e0f6c1eb836f07ba516c176867d06ae099430a916a802301cc00880ad00c205a41cb802080e7004403080ad02d20e5c44c8893001e0ccc0cc829f09ae173c20a836701ee0fac227406180c2029c14f816d06d201cc12840a786a60a7a030c061015a003c00880f30286029c0a68173059e0e5c21a8275107206b40ab80b5056a0fe48664157815a33242a68264828702b403080e581e61722053c061015a0d9c07982ad081206841e394e502864a12030c40304fe0a7c1da80610a6e0cca030c6c5050a47341ab8a2106ed00ee03083b4803b0a6c132401181ca029c14f83e1002210fc0cb401181ca004400e867902fe091c007835700760f840538351036a055a0bfc01106fa186400780e5014e004433c8c2f064a0df41c7851502ad03960d8801c814f007412382f080c31a448ee852b0a6e0ab200ec00f003a066415f83e100c20a7c17880110cf2100435d8657238625cc18a4095871a0cb2030c00f06fd007604a800f837205a405680a7001e03941ab82a700c20a7c93080110ade19f41de8401003901861ab83bd063e100414f867d0d7621740bf8777239a0feca418060814f) (q (ReplayFast.packedGroup 6 0x3d0a05dc05d02e2097c00080c505ca02ec0318023001e031404b85f100ba1c242f791872046465c800817104a640140e1890d047e1c8c3bf8cef0816406a02ecffb01ca0204804812700ba008c00780c5012e17bc8c390230be2044a093c00f0046031404b85ef0be2049c027918703ce044c81140e581023fec00e821b01c905c6011800f018a025c2f882b120121fe40fa87f31ff5025e81080810046025c804801d1cd604cc1448f430432400204bc217044208748008f43012e3fea0b0c1db001d049e00780c509aa10c40938c93080e407c0a9c153030e355a0a9c5370a5a364a093c00f018a135400d83d9082d031609391fd00460314810812702a63d0c2e290011c322434804815d842a02020a9cdbd01523862093c00f003a0314810822d202e03a4072c1331e85031600e80e5018a405a072c0e52012008c4868e1881cb039480b808104423bf47a140e5803a03161e483c51e8604e480e406fa66e19c4331815c809f008c03780e5009e03142a8892d0d26049c61785330aae203c3d784b2824f0c9c072c06f0aa224b45a480a316ad03660118c2e818b12dc01189288163448485882dd207101be5b6800f0162137c37f81f900de06c4034867b0d8203dc3ea92f5101502c65bd800f09be06c4034867b0faa2ce45bf800f0d1e1bfc31287950c2a0d7444d848480df0c9c07b404f80460c9c6114039801e136400d810f12a25234305847b03260fbc3b4402d86ba15a200ec00f003a00e42f8802d20ee0204027806f03ce3682037c04f170d01760f38b86809f003c0118081003a00e42f7802d20ee0174027910c80bb003c00e80390bde00b483b808100ba01ae0f387d880bb003c00e80390be217bc02e81132219017600780230102007401c85ef005a41dc027d187219a083c962800a8073442c0408023005a41dc10e821f042643347c08beb001500b6007801d09fe00b4768800f003a00e488585f126361c242709107009e2324884404f801640c425686331a9644340ff92648073008c0168ed12636002c06c90cd1cea18f4241402d801e007427f802d221600e498d800b009e0364866404f801e008c00e84ff09c200b401c931b00160c3c333910b0562461c1298e75221a0c3494985af138a43ba01cc00f003a00b488584ff20ee020410e821300724332016c081001e00b483b801d0be213fc319910d0226079c2b9402d801e00742f891f90e124c8c0fa804f071200a40de81cb039242fc02e802d010101761f3801c805b008c11f801d20923e04a3790cd1cea097c9498fed21de02ec01687e507fa018a027c00f003a1384883904900d6014c025804f1f0243ec7f68161202202ec14c4037a45a00da00ec00f004601bc005805901ca007426c80c5016a02a404f8f810536111c880910d050615dc87780b1010251bc02f805d043243346ea910b1b660abc39788271fda27e445340c580de031406383b8818b01f407240b1803a062c093903080df003c0728097003a3e0498d8ba9219a03142d680550392137c102924f016202d414b90ef0a9a4434037910881cb020407282fd0016003c0a9816f02e24c9c8664171810241dc10e820f0436442c005843d1f01054e83b80e51f02054c10f82fd2216002c2e285f482a7003c00e84d902a5039609a801d801e008c0b8869b03a60c2c36f86e3003a499c03b8969001e008c0b881d3003a1a6c18586df0dc601dc83b82e7220e0ac44f680e5219901de03b81f4803b008c007817103a614ec8838f8101d243ec9088195003a386411c829b089a02cc98e860b021e05d40a44195801e05c429d91071f02171400580e921f6065488681d30b5a209c408907705fa01349448fed24861c8c4324171804605c41dc83b7016615dc012811d0905000e6c98ae308ba068400181391dd90686040892d096a364c571845d1a4e33ac6ab8b87107a09cc23589e125661fbc3f48775101a155c296837b03423bac0a291a28343003c35894a9158e2c0c72b8da08337364c2128d56833310ac6d3419780460c4ca5b819a803b21a400e418f89b2003a0c4c02303ea062411b82b120d905ae00d91fd1421042608485ce812302445c340f780462c62048c16b16da25c407b8091067a2d5c3ec843682d703dc048886d02d50616292876882d7003c26886ff27963cf2098c023247630ba07bca07001e1a6c04884d901ee0b9c0988e1b02ab04ac49a41318046003c34d82e704061e34095824881ef25c45b6845d067a2d5c21282268123008c58c800f09aa1ea40488b6d0dfe04c42958f3d01ee003c26a801b02560b9c75d866507d104c6349832725ea2dd42f48b3881ef003c26a801b082e1bfc0aa4091801e1354950852b0a5e0ab4218813d01ee05aa034ccf90086349c0118c230dfa3432021cd27169233e409880810086008c0078c2305ae14dc1ae852b057a0c9c34886ff09be15a4048844b280e48ec1f280e30f6e1ecc0ff82110f5601a468984db0355010e0118c23064e010a098c081025b008c61180f181222b1a02bc023128d010e011800f184608d4565861f057a0d2463187b703ba1e8c99a82571a35008e00782e9004500e6993800a804702040078057030a04c40f4892d031e010c01184b501e2352c01c94131a19015e0078185031e008c98d9327026a04b402b4039830a04c40cb87930f36) (ReplayFast.packedGroup 6 0x1bac293813b0ffe0592010c04102ce034406782fd063e055c41f83e70466008418540418246055c77f80cf02ce097c15f806b01ca174c0688041032e016c0ab81cf0016046c160406b82ce097c0ab82a705e20c5402d82fd055e098413180b7033a034473b86671dca029c0cd806b022502de05b854f044e0b9c1ae879e82cf033c1f38166832f06c4915416782ce073c19c416782ae059c11986e31fa23bfc010c25100ee0394331866504661b7c02281dd02ae016c36084a703fa008499c86330e124c8c0e588c907764c5405a80b305b6065c08e80a702261f640f78570823709ec496811a82cf0f9c067411ba62a059a067c15703a6046c00b82510bea187c067411b80da095444b80c50466198c08d85f483a7055c0de93cb003906f622581bc82af084c1248195018a089c0ab820c839f073c97c822306c2084c0e980c5064619a20cdd2870335088e17882fd1405073e97c82e30426074c06286df0dc60ec4042419b85ea43da0b3c1110102059c0f3819a82cf1b040888167033704640e44167898a0d642b68b7a80db0bf40b3405b80da073c02d8081264e002c05cc1ff1b4d01b603681cf00ee089c062821305fa0ee2036c1cf00da4d0400e406d8336094411181cf00da02e2111c213018a089c0cd41cf839e08361098249032a03140fcc227002d073e0fc8da6839b338c675862519bd016e0ca8248802f01dc02d845d003a0f2c00b897d00b601dc22e9267053627e465c842519a1016e02d845d003a06f605c808c81d70cfc1978cf880b702040e6824903a6016c1468709264901de07581bd00ed073622e801c80ef084c06286e30dbe09240ca81d3010201dc2e28c3080ef433c933807720f209bc3f98304837b03ac1248195042603140abc2fd05d200740ab816781a20954933830a82af386402d40eb82ae443c61d80b702ce06f48898081039e430407581cd2206181c6d540eb82ae443c0b39113010203ac16b87d8839f433c106800b044630c464188b7008a072c888818703ed03ae0ab910f0876020400e8ef1035602ec07b81cf222207a413f818701d607220abc1f91a96055c6d342239862027c64141f986c20e2a0e7c1cf0c66444c2d792ad0015073e05a82fd0416433c00588b70c66444a0dccd9316b2349a0c8c3270175059e05b8e82817302e402dc16700b60f347bf4167a1fa0f0c7c1410f821e0b52053d0f7014e0a7a0a5c1db05320b6c9268a9105de193403d405181120142039c2270ad21bac0398133019f033c1138251018a25f404f8e2680e7089c2b4852703f201cc1db8025186a064a039c011044601cc11385690db207e40e74011844e0042039c2270ad2149c37586670db219c4062812504f207e499e835d060e39ec1db91fd0772009422a80b5015202cc0c8813327ea06e406d822f02ce0f0c79c814b00e628da0b3d01914763fcc828816713c101ce7b3814b055201ca074c92d0479036e06d812f01d202c20c8c22701664f740c88242867f03542128d0c840707ec07e820286734efc0404337844e117219ac72b170d02460488974813b009c04e423d867a267411e433395c6364a117c05b079a08bc7cb432f96b234ea196c4450253006c1dd883f06e1036e094912c8047008c06d403b804600ea166c02306e908a601182288517008c166406580460192028c0230515003e028800e80f7008c03d42a38546003a195c3a3001d05be0b7800e864b008c2024321804624c218fc023240907e60fc800e840f081c007431980460e1a11bc023046d0c5e472800e84d309a40074315804618f2168c2d1001d0c463e1800e861f1184007430b8046259a0a4c00f00460522183c55f001d0b9e173800e860b008c3fc425984b2003a17ec02312190bde011892285eb008c49f42f1804639d2177c02306850bb6011858c83a7074c00742eb9e5e003a174c02308c90b964a8800e85c3143400742df80462bb2140c02305010406011810085b7008c2bb42d98046156216ac02322dd0b4e0118fc0859f008c79b42cb8f52003a162cacf001d0afe798800e8573008c16f42b78ee2003a055c02301550ad60118a828563008c4e242af8046323a156c0230ff90aae011845a854f008c8c342a5a66a003a14fc02326f90a6601187bc852f2af4007428f89b6003a142d4bb001d09fe0118c2684f752340074275a5da003a139d3b5001d09b60118e6a84cb399400742538b46003a128c53f001d092629d800e848f008c3e6424189c2003a11cc4df001d08ce8cc800e845b140c007422b8d5e003a113c6ff001d088e355800e842f1aa400742138d36003a108c4d5001d080e011898c83f7008c61141e98046304a0f0c0231321076e01183388377008c0dd41c9804631220dec023056d06e6011833e836f008c58a41b580462c4a0d7c02318a106ae0118c4c834317ac00741958bde003a0c5c0230561061e2f8800e82e31acc0074127868a003a072c30f001d0316185800e8183008c54e40bb8046310204bc02318ad0176356800e80971ac4007402b89a2003a000c00102560072000c00f018a025c2f7800125c6406a000c0bb201201740728f43000207240ae90008003003c06280970be201740728f430176402406083f702e208fc0fb8ee10056012c80b800110620b6c399872700c50396099801c8177031404b80bb07ce)))) (q (q (ReplayFast.packedGroup 6 0x841fa8379003e0ebc08b812b024a005c1388a7f138201a4017c18b096e439c2998030803f08dc19086910a66007c25b91c8803f07ec00f8aca802f062c00b8031005e355a018c0810316084c11686df031200d40a182a4805f12dc6934017802e14cc8738f79205e403425b80c3005e0374081874700c5005e06c92a1085a15547bb902d2016030c019400187ea0de40c580010062013c03480ff002e0c8481590e11eea438c01f803719f9005e25b8016807f43947ba8219043e424c0a1906a8063062c04082372056438487184ad01b22d6c11a8ada80430034109822d044e0a52006c213045a089c22e8213001608b4113818b026600c401f808100ae00e45ac822d0102062c36a86df006a01040bd83c1010e08740108f951eb2180c687800c8083002c11686d50dbe0a8c1e18be7226a343c90988cd001900e601c8b6c807f062c0188237009e01a401c8b59229200547ce403995d6020411a80ba806300c401c90e507a23dd201cc3cd07963dea018cf7721c2021c874402d809a0522012c23902b500460c780810022385c07986c50362009406080bb01ee142c16f8098804b00440d88081004a00b45758b6d03c6216c6c9402d80220204012818f1c2e03cc0168ad70a5a4aa4581402d80220204012818f1c2e03cc0168b570a5a4aa45c3402d80220204012818f1c2e03cc28586c503c6026442d8cbc802302040168091002208d4048867d03c2025ca5485170d82470c16f8656802302440168081006202eca5482270f321ce40088253059606ac99481c88023002c0408091005a00c4a5487990e7605dc39c80bb03c2078c0c7818b012606140f482df02aa14740418379049e109c0a6822508960724008859f048900c6016801f010202440f194a910b61e644f0817708ea33aa016c08100162b5c54280c1031e2c0c16b8537025610c2012c01f004a06c45754025831e385c07982f7003e048429682d7160500860fa8305004a10a47ae401f8542020200ec08903d1005e71f92b28017005c120800a80271b8c36f92f9010a0a245d48228801700740058021002e020400f82e10af6068400986df02be129a00fc017031e34344968b6d096a35fc0168d3a803b020400f800b0042117400b818f003a02244968017096a32e419e8cad005a3364170857b03421b7c0eb8859094d00b670281df158d004e0b791ff018d002e00b82410062004c010845d003a00b40058743264e4c6c070808100c2014416c4031826a005a016c02d010207fc66f402d81121d8c0404013802e063c0108013003e00b4170857b0342031c36f84a705a602b2016c021003e0b541dc4013804224b4009801f005a02040348017096a00e415e803f26ee05a4018403f9a960104215803f1a8d010606c811f1a9500e600b84b516da00e40b680411c0a125c3f387ef0fe21df40988017096a5062020c1b50dfa2d4a01ccb7d16b62de40ff86971d6a0b1c2dc402d803e004c010802d0102002c0ff8d4b01f2069c29980390dfa06da01cc2d7040500b601082d30415007e12080168027005c1208081002e0084009805d003e01a45ba8e05085243fc1818f8710c241f4123821b21a5007e00b80210026017400f842903ce41f438482d50765007e4968017096a01a400f8038804736846a186fd0391004e1098021125a005c25a81270ba606540098081004600b4034803980624ddc6a14031a82634d2016c92d007e01a2009c0810042084c09381950026008e5b68b5701ee1bf45c340138062005c010892d096a01a470280fd00261bd43f740218472005e011801707be0082012c49906b500860ab83610042055c00b80d300e90086010818a8047005c0ab93ca802f008400b821304920654062818b03f1005e0118021004a062c00b4025803a008c01081bd004a027c90991fb1a1e011404e8028804b008c12885f50046089c06286630cca0094211886d00e500961288023003a25f40de40238042016c0c5802304a2174c0c381f5010200e401680250fe6419c03287cf1d6e20548b2925b040203da01cc02103ea062c04d832120cd00b6113852b0a6e00b2011c0230039009618292a90391008e010818b06c2008c1dd91fb01024efc1f38afc8047111c22282db016a0d84010818b0046061c11980e50dbe1b8c33386630a0a129c1768eff11ae066a011c0770042016c0fa819d055a27b4193855521e500860e780cf0042009401180b305fa04740408afd11ae061c9914023804a055c01182f10f760472011c0230082008406781cf02ae00e4319819a804701040128ed10042060c0678157039e016c18994c706120bcc3398667059203b431b80c501ca0b9c08e81930dc2061c03b82f10212063457e928700460c9c87b4041804a3b4416d8299033e076c926830c804b00840678157039e009416d8a91010200e602083ba804b00940ab8632804b00840ab803902520eec012813b036230d2012c15700720eec012883f02524b8c010806b05e2153409d82cf048e2cfc18d817323160bcc4fc81cd014d01ae0ab80390776008406781cf0102010646b8afd030e1c2201cc021019e02bc05480b308720eac02081bb0276041c086802900d600e4188406b821a0084067806b05ca01e2035c0cf02ae073c005805b0ba60f6408d4041888a10e417e822704a20cec15b8569030e) (q (ReplayFast.packedGroup 6 0x1e6c3ab8d5713c2146c06640359b26025c01a801d1aae3e9c4f04035810200a40008039003a06640bd8d931c7208240018d57096e00ec14e8021006900ee71c82090102369c0ff80031d462e3c84a8bf105fa2a4417d806e807300140148d931c72000410480031a4e02046ab84b7017242ca014c005010200a40408b0303c632f46758005280e1dd403880428057025c6d38341160500a64968cbd01322c0a001c005048208e4001401d800a349a00dc0fb03c1005e00b80d88027004c19240179aae2b5c0b0802d01cd004e1938a48802307a430c81c8801b001403480d901ee3e9c0f0400b803a02ea002c00b001a0f7c108801b000a08b433283d506c90036005845d0056000421c812880170014000800b0a4a00ac19685688017063c000800b005205aa005c01b0002105c0878128800b002c37080050052005c20b400b8dc61b8400a800d0dbe00140088101001600e42c080131aba51aa005c3370dbe1b8c00881010dc20054002808d001601b493380948073005436f82cb253e3da412c4037810203c46a14033903603da016c02d038100c60df9406805f211423580d8805b189404081ff035e0c9c1f840298036005c2518011073211ec1c88397051600a401681d1039619ac01782cf00421e3412d817d002a0c02017c01b002e128c008839908f60e441cb828b005200b40e583d9050a1b8c18c402d802e006c251866507aa00bc36f802c805f0e4400b84310036128c332801107320e5c14580210ce619bc3358469000200cc018931505161b140008273020a0564133814b110e037c00a81dd005e0ac415a829f066a00ec34a82bd102500ce00d932705fa075431a825d002a0412018c6e3005b0f64116400b8092002a010c1330015007e09c800a802b08ac005400d842e002a003c17100150016025800a8003002c095800b000206540d0800710a634b40b880050036128c0168fd2800f002c0008171000a006c0958416800b002c0028001032a04cc0d085ad073e16f42e28007001a008400a80310316462418f82fd22c20a1c11f827127c200cc00f8f88806701641e691312236431c89381c319de181c21987870f961c4c02f863106620dca018cf73079a4372010d0ad079a3d9200ac00b000e00040ca813303420e7c0ae8081041e3d5c0108f8905b60052010c00b0002065409981a1073e001c00fc12505ba3d1a00bc12b001500560008195034201f2006c00b000e00040b88195026606841cf85c51f2a42bc0068081042a437a006c00b0002065409981a1073e16f40038171226e00142e290af050644ac7ca80c300aa10bc2d6829d0316462418f82fd22c23c7c11f911d03864f848948cef0c0e1e1c1b98713066218c2003c001034206541948cd904ee345a002c00101ae05e2000c00b026e084c11682270002001416a82d30c7200340058213045a089c0008013000e001416982d5048e1b8c36f810102661b5431c81c50ba201ec2c180c901ae09bc99181a907ea06ca003c213045a089c00282d305aa000431c8007001b084c00640078016001c00281db042608b4113824702660004009802e800f002c109822d044e001416982d5048e04ac0998001042618e4003800d9c7215eca2f4007842608b415c833505ea1b8c36f81010dc2004c2e888ad0b0203f4034400580160004109822d0dc61b7c080812b024a04cc11386e1000a0a7417e8a9104da0a1c01e86710b02160c2bd8ee5125a001c09e8175063207740fb8053001a0ad419a8015002e0464192401790b60a0200acbf116422672006cee50836084c1168227125a003497a8b07282e03da006c213045a089c00687c9045a089c49686d503660fd42258bcd1786028c5f8400d96da0b643e48bdc800f060404580f4800b002c109822d0dc21b8c0d680010dbe04040998227001a05d4002801325f207cc56881e5054a09d405282f327c208140ee878b016a045c0038b6d05b20af463180ba800f001c1488151002a04bc7c585551f19001e17a829f002e14b41268fa30442439a002c00b02560004109822d0dc61b7c0808125001a05d404580f5034a1b840d68133044e17443c293e1088e001c33482f30a9a10840a081dd17b20014251830f262a007c285802f05ea0a7c15a852d1702023a00fd4af00410016109822d0daa1b8c36f810101ea1e1417980050cd2077437093e1084217443118227125a007c13a83790062281c63880ef19ce16a423587930f3645943ab932b0922051425b8cd4806324b4010802f05ea005c01a402f92da0202010c0cb16d9007e109822d0dc210841139315075a0e9c07480da801b084c11686e10dc6000436f810104d64be43c2857b0b02002c109822d0dc61b7c000826f071a07dc02982270266003414a83f4802f0aac25b829e801b002c109822d0dc61b7c000826f071a07dc029870904d64be4370812502561e1433781811bb604f4099822708ba4f8443382b3001a3434668815304ee042c89c400d801a02c40d18b5919f1003637680eb006900060088213045a089c01c800b042608b4095801f044e04cc0068021075e045c092892d0dbe005c000401f844e1b8c37094970155005e0058213045a089c4968133001a00841fa8379003e0ebc08b801700d200bc06c834b0f6a47ac3f493e516ad005e0058213045a089c4968133001a) (ReplayFast.packedGroup 5 0x196c58383d31496053c1774027862e1984162401f800a24b442a800d03ba000c36094070eea1aec00f82cc804704540e44011800a0044034921d003e078407e800d03ba007c00186c1059a256200fc00d03ba04540014011800a01a490e80030d26215407b832700022dec0168a0720050036008800d0002006e04085d900062dec07881aa80230014008800d0102006c1098023253e09a416886df03160a5c116894b29da007c927891c8047006c10983170102000c5ba81c91be60b5a00dc0050102215400880030d82006c0fd80f7035606bc15e869304ae15d401787a08037001442a801100061a4c00d8b4916fe1f6459c8c790a32400a00dc0030102038c0064011801a008c0088005004e0c7400186c10102004c0e4801b03560cac168892d0065006e00281af03f605ec001802d07a615d412082bf07360e4c06c837903d252dc235813f0b6e006a008c0050046003401380030d82020456384290bb21dd40d5828f125a0be40f4400d80220034013c0f700470c9c001400d801a004400c83170cc6084c0018b7b01ee2dd401681c71fca048200cc3170426000c3428b7b022200b412585b280230204011801300460c7400683170cce084c0088ee5014208c4010826d11410046008800d062e084c11c818b0042001445082090032009c1d3815a804700440068081062e084c011908303ce00dc855820f21b60a9c01a4037a58a00d6089912480470c5c1098a9100421bec49e4011800a0034113823905d60de41328611062e084c00881b100d207b401a4011800a07ec1bc861103da06c40f0400d800a008c040892d00061b04349800d00220c9c01b8b4916ea2ce41c28066806f000c04082d70a6600da008c005010224b400186c101ee07240088358801b0014040892d00061b0400680f700660b4471c81ab0c6608240ff802d216d00ce16f809901810036002800d0046020442a892d000600e45bf8a0703d6176c5bd82d1006500e6193811905ae1844295852f054a1414252835506f6051c33786630afe05fc0b182b303b6341402383fe804702040018b6d032202ec15e8115185a079c5758d7f05a2264c3b18530801b0014001800d1a1a2db405d827d13a10036011800d2476000a01ac0810006275c0f589da80470014034802910aa24b400186c10f6a1edc8f587e90d6e1ec43088023054a12941bc93e513ae0a4c4ed402381022b1c0114029800603dc37e8b5680072e1c8c88005005224b400180811b42079c3a594548053001469383170426000c0408d571b4e368423587828007001400180290c3e00d4113831704ca198433181dd058a4cdc0218379280e))) (q (ReplayFast.packedGroup 4 0x204008802d057a07fc8e080030ba60064a0f8575035d0066008802d057a07fc8e080c0802f001400b81fb003202042ec80128033007400bc011010215b42ec81e700620bfc0ff81e70d2e121c96688230b7100460088080802700b40ff8012802b17d40014013864e0052008c0030026004200ad3b10a6221c4329834c80272e1c0d085d301ee2dec0f58b7e80232dd45c38011000a2d240018007002a00b45bd82071c0a174c59c85191a022dfa008cb8716fe00145a4800316720e142e980bd102a45949d880f6801f0654001400d830e000e007800301ee0c9c006801100262db418b80190426006a009c029001f001400680110102000c096800f001a004404080030d8203c405d831701b2084c23587830355003e001800d0022020436080f101b211ac25b859303d100369c28005001e24b442a800d03ba000c36086572386501c07b81210bb5003e00691fb03ea0cac00785a100420092007c005001a07d4195931b062e198c8fd818b010221540ee8003094e075c1bc83a1002e003c034921d08d6004c08a812114f6176a009c00500d203dc09f81e0801f0204007802103b6004c4b64011801a07740018011003e008c5ba401f81020034001861f1c7207c40008027003e03dc5bd8111064e00b48b1853110e2194c15d82c30f62) (q (ReplayFast.packedGroup 3 0x346a003c01700260724002801900360c6c00981fb010216b4001800d0c3e001c0ac81ff00120b14005845d004202ea00dc01d010200640088013003e00140168003000e00340ff81fb0b5a008c0508633003642d2011c00503fe1a5c0fd81e1064a02fa00fc013012d007600b81c900270074040801f0026278200ec0050032020400e80130006001c30f800d0b5a0c6c0ac81ff00120b1422e8333037242c2010cb592161004e00185d30025007e0088081000a01a407e81ff248e07643c98dab232215d411d89a0803b007400185d30026020200ec0171b41006e06a80d88033006404080110006174c2d6802a8033) (ReplayFast.packedGroup 2 0x2003c004800703560044001808101e2365a001c00d0003004400380010006068400581ab000a369c0d8827d13ad002e00080030342001c0058d870002000c0d080070356000400181a100220204003807f05ad002e0008003034200260038da68003000400a4005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35686 : (runProg 6 (evenMask 217) (s35686,get4 s35686 0) p35686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 46] [57] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h30 h56 h64 h76 h80 h84 h90 h91 h99 h102 h107 h117 h120 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s35686 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,Z7102,(R u1 Z4 1)⟩,⟨(R u27 Z935 27),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1893,(R (R Z5595 u56 56) u120 120),Z1893,Z1893⟩,⟨Z2725,Z6050,Z2725,Z2725⟩⟩,⟨⟨Z247,Z4083,Z7536,Z247⟩,⟨(R u7 Z1146 7),(R Z5201 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R (R Z5684 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6389,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4580 u56 56) u120 120),(R Z7754 u28 28),(R Z461 u12 12)⟩,⟨Z1485,(R (R Z5310 u56 56) u120 120),Z1485,Z1485⟩,⟨Z2342,(R Z5764 u117 117),Z2342,Z2342⟩,⟨(R u126 Z3303 126),Z6588,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z703,(R Z4980 u102 102),Z703,Z703⟩,⟨Z1724,(R (R Z5413 u90 90) u117 117),Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z5841,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3519,(R Z6843 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3784,Z7165,(R u65 Z30 65)⟩,⟨Z989,(R Z5128 u84 84),Z989,Z989⟩,⟨Z1945,(R Z5613 u117 117),Z1945,Z1945⟩,⟨(R (R (R Z2821 u102 102) u117 117) u120 120),Z6128,(R (R (R Z2821 u102 102) u117 117) u120 120),(R (R (R Z2821 u102 102) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4244 u56 56) u120 120),(R Z7592 u28 28),(R u7 Z317 7)⟩,⟨Z1193,(R Z5247 u102 102),Z1193,Z1193⟩,⟨Z2183,(R (R (R Z5706 u56 56) u120 120) u127 127),Z2183,Z2183⟩,⟨(R Z3092 u64 64),Z6434,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4640 u56 56) u120 120),Z7787,(R u76 Z574 76)⟩,⟨Z1557,(R Z5353 u90 90),Z1557,Z1557⟩,⟨(R u126 Z2380 126),(R Z5784 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3341,Z6694,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z749 71),Z5000,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1760 u102 102),Z5522,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2605,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2605,Z2605⟩,⟨Z3574,Z6876,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R Z7322 u28 28),(R u65 Z62 65)⟩,⟨Z1077,(R (R Z5153 u84 84) u117 117),Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R (R Z5635 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2936 57),Z6200,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4408 u117 117),(R Z7648 u28 28),(R u7 Z340 7)⟩,⟨(R u57 Z1245 57),(R Z5268 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2250,(R Z5726 u102 102),Z2250,Z2250⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6486,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z609,(R (R Z4723 u56 56) u120 120),Z7840,Z609⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5374 u90 90),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2427,(R (R Z5803 u107 107) u117 117),Z2427,Z2427⟩,⟨Z3388,(R Z6738 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,(R Z5547 u117 117),Z1830,Z1830⟩,⟨(R u99 Z2647 99),Z5956,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3632,Z6898,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3875,Z7503,(R Z162 u12 12)⟩,⟨Z1116,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1116,Z1116⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R (R Z5660 u56 56) u102 102) u120 120),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u121 Z2954 121),Z6284,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4524 u102 102),Z7723,(R u1 Z396 1)⟩,⟨(R u27 Z1361 27),(R (R Z5289 u56 56) u120 120),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u76 Z2288 76),(R (R Z5746 u102 102) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3202 126),Z6532,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z650,(R Z4933 u117 117),Z650,Z650⟩,⟨(R u1 Z1668 1),(R (R Z5393 u90 90) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u80 Z2489 80),(R (R Z5820 u56 56) u120 120),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3451,(R Z6808 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z873,(R (R (R Z5055 u56 56) u120 120) u127 127),Z873,Z873⟩,⟨(R u99 Z1851 99),(R Z5573 u117 117),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2680,Z6008,Z2680,Z2680⟩,⟨Z3692,Z6978,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3754,Z7123,(R u1 Z10 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5107 u84 84),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1908,(R Z5600 u102 102),Z1908,Z1908⟩,⟨Z2740,Z6060,Z2740,Z2740⟩⟩,⟨⟨Z270,(R (R Z4111 u56 56) u120 120),Z7562,Z270⟩,⟨(R u71 Z1161 71),(R (R Z5207 u90 90) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2147,(R (R Z5690 u56 56) u120 120),Z2147,Z2147⟩,⟨(R u57 Z3020 57),Z6402,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4595 u107 107),(R Z7760 u28 28),(R u76 Z470 76)⟩,⟨Z1496,(R (R Z5339 u90 90) u127 127),Z1496,Z1496⟩,⟨Z2348,Z5769,Z2348,Z2348⟩,⟨Z3319,Z6622,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z720 7),Z4984,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1734,(R (R Z5417 u90 90) u127 127),Z1734,Z1734⟩,⟨Z2566,(R Z5846 u127 127),Z2566,Z2566⟩,⟨Z3531,Z6848,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3799,(R Z7217 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨Z1044,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1044,Z1044⟩,⟨Z1977,(R Z5618 u107 107),Z1977,Z1977⟩,⟨Z2840,Z6148,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z322 71),(R Z4267 u90 90),(R Z7596 u28 28),(R u71 Z322 71)⟩,⟨(R Z1207 u56 56),Z5251,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2188,(R Z5712 u102 102),Z2188,Z2188⟩,⟨Z3104,Z6444,Z3104,Z3104⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z4660 u117 117),Z7804,(R u80 (R u76 Z583 76) 80)⟩,⟨Z1563,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1563,Z1563⟩,⟨(R u126 Z2393 126),(R Z5789 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3355,Z6708,Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5006 u102 102),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R Z1764 u102 102),(R Z5528 u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2611,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2611,Z2611⟩,⟨Z3591,Z6884,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,(R Z7357 u28 28),(R u65 Z66 65)⟩,⟨Z1088,(R (R Z5157 u84 84) u107 107),Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R (R Z5640 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2941 57),Z6226,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4420 u127 127),Z7663,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1279 121),(R Z5273 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2259,(R (R Z5731 u102 102) u127 127),Z2259,Z2259⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6496 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z623,(R Z4907 u84 84),Z7844,Z623⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z5807 u107 107) u117 117),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3415,Z6771,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5033 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,(R Z5552 u107 107),Z1834,Z1834⟩,⟨(R u99 Z2655 99),Z5974,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3641,Z6918,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3879,Z7513,(R Z166 u12 12)⟩,⟨Z1125,(R (R Z5182 u84 84) u127 127),Z1125,Z1125⟩,⟨Z2083,Z5667,Z2083,Z2083⟩,⟨(R u121 Z2958 121),Z6352,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4537 u102 102) u117 117),Z7728,(R u65 Z422 65)⟩,⟨(R u76 Z1439 76),(R Z5294 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2300,(R (R (R Z5750 u56 56) u102 102) u120 120),Z2300,Z2300⟩,⟨(R u126 Z3206 126),(R Z6548 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z4941 u90 90) u102 102),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u65 Z1692 65),(R Z5397 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2501,(R (R Z5825 u56 56) u120 120),Z2501,Z2501⟩,⟨Z3456,Z6815,Z3456,Z3456⟩⟩,⟨⟨Z881,(R (R Z5062 u84 84) u102 102),Z881,Z881⟩,⟨Z1856,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1856,Z1856⟩,⟨(R Z2689 u56 56),Z6020,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3708,(R Z6993 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R Z7132 u28 28),(R u1 Z17 1)⟩,⟨Z973,(R (R Z5114 u84 84) u127 127),Z973,Z973⟩,⟨(R Z1923 u117 117),(R (R Z5604 u102 102) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2772,Z6084,Z2772,Z2772⟩⟩,⟨⟨(R Z296 u102 102),(R Z4172 u84 84),Z7579,(R Z296 u102 102)⟩,⟨(R u71 Z1169 71),Z5227,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2157,(R (R Z5695 u56 56) u120 120),Z2157,Z2157⟩,⟨(R u57 Z3030 57),(R Z6410 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z4612 u56 56) u107 107) u120 120),(R Z7764 u28 28),(R u76 Z481 76)⟩,⟨(R u126 Z1530 126),(R Z5344 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2358 62),(R Z5773 u127 127),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3323,Z6664,Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4988 u56 56) u120 120),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1740,Z5514,Z1740,Z1740⟩,⟨Z2576,(R (R Z5850 u56 56) u120 120),Z2576,Z2576⟩,⟨Z3550,Z6857,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3806,(R Z7252 u28 28),(R u1 Z38 1)⟩,⟨Z1051,(R (R Z5142 u84 84) u102 102),Z1051,Z1051⟩,⟨(R u7 Z1992 7),(R (R Z5624 u107 107) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2851,Z6164,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4279 u90 90) u107 107),Z7623,(R u71 Z330 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5258 u102 102),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2208,(R (R Z5717 u102 102) u107 107),Z2208,Z2208⟩,⟨Z3116,Z6452,Z3116,Z3116⟩⟩,⟨⟨(R u76 Z587 76),(R Z4680 u117 117),Z7811,(R u76 Z587 76)⟩,⟨(R u27 Z1572 27),(R (R Z5365 u90 90) u102 102),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2406,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2406,Z2406⟩,⟨Z3373,Z6717,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z5014,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u99 Z1803 99),(R Z5534 u102 102),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2626,Z5875,Z2626,Z2626⟩,⟨Z3613,Z6889,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,Z7373,(R u65 Z70 65)⟩,⟨(R Z1102 u30 30),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2052,(R (R (R Z5647 u56 56) u117 117) u120 120),Z2052,Z2052⟩,⟨(R u57 Z2945 57),Z6248,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4464,(R Z7694 u28 28),(R u71 Z366 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5278 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2280,(R (R (R Z5735 u56 56) u102 102) u120 120),Z2280,Z2280⟩,⟨(R u62 Z3191 62),Z6512,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z632,(R Z4914 u84 84),Z632,Z632⟩,⟨(R u80 Z1640 80),(R (R Z5383 u90 90) u107 107),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2454,(R (R Z5812 u107 107) u117 117),Z2454,Z2454⟩,⟨Z3425,Z6795,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5039 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1838,(R (R Z5558 u107 107) u127 127),Z1838,Z1838⟩,⟨Z2661,Z5984,Z2661,Z2661⟩,⟨Z3665,Z6950,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3883,Z7520,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1129,Z1129⟩,⟨(R u57 Z2097 57),(R Z5672 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2962 121),(R Z6362 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4544 u56 56) u102 102) u120 120),(R Z7737 u28 28),(R u65 Z430 65)⟩,⟨Z1461,(R Z5299 u117 117),Z1461,Z1461⟩,⟨Z2310,(R Z5754 u107 107),Z2310,Z2310⟩,⟨(R u126 Z3210 126),(R Z6555 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4945 u90 90),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5402 u90 90) u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u57 Z2515 57),(R Z5831 u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3498,Z6830,Z3498,Z3498⟩⟩,⟨⟨Z909,(R (R (R Z5070 u56 56) u84 84) u120 120),Z909,Z909⟩,⟨Z1861,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1861,Z1861⟩,⟨Z2706,Z6029,Z2706,Z2706⟩,⟨Z3716,(R Z7000 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,Z7148,(R u65 Z22 65)⟩,⟨Z980,(R (R Z5123 u84 84) u117 117),Z980,Z980⟩,⟨Z1928,(R Z5608 u107 107),Z1928,Z1928⟩,⟨(R u62 Z2789 62),Z6104,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4237 u117 117),Z7586,(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),Z5241,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,(R Z5701 u127 127),Z2164,Z2164⟩,⟨(R u57 (R u27 Z3034 27) 57),Z6418,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u27 Z512 27),Z4627,(R Z7768 u28 28),(R u27 Z512 27)⟩,⟨(R u126 Z1542 126),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2365 62),Z5777,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3331,Z6673,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z742 71),(R Z4993 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1753,(R (R Z5518 u56 56) u120 120),Z1753,Z1753⟩,⟨Z2585,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2585,Z2585⟩,⟨Z3568,Z6861,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,Z7283,(R u1 Z42 1)⟩,⟨(R Z1073 u117 117),(R (R Z5148 u84 84) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5629 u56 56) u120 120),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6184,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z334,(R Z4308 u90 90),(R Z7633 u28 28),Z334⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5264 u102 102) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2244,(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),Z2244,Z2244⟩,⟨Z3120,Z6472,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4700 u56 56) u120 120),Z7815,(R u76 Z592 76)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2415,(R (R Z5798 u107 107) u117 117),Z2415,Z2415⟩,⟨Z3382,Z6725,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5021 u107 107),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R Z5540 u102 102),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨(R Z2637 u35 35),Z5918,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3617,Z6893,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R Z7491 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1108,Z1108⟩,⟨Z2061,(R Z5652 u127 127),Z2061,Z2061⟩,⟨(R u121 Z2949 121),Z6260,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4515 u102 102),Z7702,(R u71 Z370 71)⟩,⟨(R u27 Z1353 27),(R Z5283 u107 107),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u76 Z2284 76),(R (R (R Z5740 u56 56) u102 102) u120 120),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3198 126),Z6524,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z644,Z4925,Z644,Z644⟩,⟨(R u80 Z1652 80),(R (R Z5388 u90 90) u107 107),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z5816 u107 107) u127 127),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3443,Z6802,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z856 65),(R Z5050 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1847 99),(R Z5565 u127 127),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2670,(R Z5991 u28 28),Z2670,Z2670⟩,⟨Z3677,(R Z6961 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4052 u84 84),(R Z7527 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5196 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R Z5678 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6378,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z446,Z4560,(R Z7742 u28 28),Z446⟩,⟨(R Z1471 u30 30),(R (R Z5304 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2319,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2319,Z2319⟩,⟨(R Z3232 u64 64),(R Z6568 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 Z689 80),(R Z4975 u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1712,(R (R Z5407 u90 90) u127 127),Z1712,Z1712⟩,⟨(R u57 Z2525 57),(R (R Z5835 u56 56) u120 120),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3506,Z6836,Z3506,Z3506⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5076 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1876,Z5590,Z1876,Z1876⟩,⟨(R (R Z2717 u84 84) u120 120),Z6036,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3729,(R Z7085 u28 28),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,Z7105,(R u1 Z5 1)⟩,⟨Z940,(R (R Z5086 u84 84) u90 90),Z940,Z940⟩,⟨Z1894,(R Z5597 u127 127),Z1894,Z1894⟩,⟨Z2731,Z6052,Z2731,Z2731⟩⟩,⟨⟨Z267,(R Z4087 u107 107),Z7537,Z267⟩,⟨(R u7 Z1148 7),(R (R Z5204 u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2141,(R Z5686 u127 127),Z2141,Z2141⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6392,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4584,(R Z7755 u28 28),(R Z462 u12 12)⟩,⟨Z1487,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1487,Z1487⟩,⟨Z2344,(R (R Z5765 u56 56) u120 120),Z2344,Z2344⟩,⟨(R u126 Z3306 126),Z6592,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z705,Z4981,Z705,Z705⟩,⟨Z1726,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1726,Z1726⟩,⟨(R u121 Z2548 121),(R Z5842 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3521,(R Z6844 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,Z7166,(R u65 Z31 65)⟩,⟨(R Z992 u28 28),(R (R Z5129 u84 84) u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1948,(R (R Z5614 u56 56) u120 120),Z1948,Z1948⟩,⟨Z2825,(R Z6130 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),(R Z4259 u90 90),(R Z7593 u28 28),(R u71 Z318 71)⟩,⟨Z1203,Z5248,Z1203,Z1203⟩,⟨Z2185,(R (R Z5708 u102 102) u107 107),Z2185,Z2185⟩,⟨(R (R Z3093 u28 28) u64 64),Z6436,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4644,Z7794,(R u80 (R u76 Z577 76) 80)⟩,⟨(R u27 Z1558 27),(R (R Z5354 u90 90) u107 107),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u126 Z2384 126),(R (R Z5785 u117 117) u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3351,Z6700,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z751 71),(R Z5002 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1761 u102 102),Z5524,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2607,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2607,Z2607⟩,⟨Z3575,Z6878,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,Z7334,(R u65 Z63 65)⟩,⟨Z1079,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z5636,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2938 57),Z6212,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4411 u56 56) u120 120),(R Z7650 u28 28),(R u7 Z341 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5269,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2253,(R (R Z5728 u102 102) u117 117),Z2253,Z2253⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6488,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z615,(R (R Z4724 u56 56) u120 120),Z7841,Z615⟩,⟨Z1606,(R Z5375 u90 90),Z1606,Z1606⟩,⟨Z2429,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2429,Z2429⟩,⟨Z3390,Z6743,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z823 1),Z5029,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,(R (R Z5548 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2648,Z5960,Z2648,Z2648⟩,⟨Z3633,Z6899,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3876,Z7507,(R Z163 u12 12)⟩,⟨Z1118,(R Z5176 u84 84),Z1118,Z1118⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z5662 u102 102) u127 127),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u121 Z2955 121),Z6288,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4527 u102 102),Z7724,(R u1 Z398 1)⟩,⟨(R (R u27 Z1363 27) u28 28),Z5290,(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨(R Z2289 u107 107),(R (R (R (R Z5747 u56 56) u102 102) u117 117) u120 120),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u126 Z3203 126),(R Z6534 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z651,(R (R Z4934 u56 56) u120 120),Z651,Z651⟩,⟨(R u1 Z1677 1),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u80 Z2490 80),Z5821,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3452,Z6809,Z3452,Z3452⟩⟩,⟨⟨Z875,(R Z5059 u84 84),Z875,Z875⟩,⟨(R u99 Z1852 99),(R (R Z5574 u56 56) u120 120),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2681,Z6010,Z2681,Z2681⟩,⟨Z3696,Z6986,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,Z7124,(R u1 Z13 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z5108 u84 84),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5601 u102 102),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z2741,(R Z6062 u28 28),Z2741,Z2741⟩⟩,⟨⟨Z290,(R (R Z4112 u56 56) u120 120),Z7564,Z290⟩,⟨(R u71 Z1163 71),Z5222,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2149,Z5691,Z2149,Z2149⟩,⟨(R u57 Z3021 57),Z6404,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z473,(R (R Z4607 u107 107) u117 117),(R Z7761 u28 28),Z473⟩,⟨Z1497,(R Z5340 u90 90),Z1497,Z1497⟩,⟨(R u62 Z2351 62),(R Z5770 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3320,Z6628,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z722 7),Z4985,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1735,(R Z5510 u102 102),Z1735,Z1735⟩,⟨Z2567,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2567,Z2567⟩,⟨Z3545,Z6852,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3801,Z7243,Z35⟩,⟨Z1046,(R (R Z5138 u84 84) u102 102),Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R Z5619 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2848 u56 56),Z6152,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4271 u90 90) u102 102),Z7603,(R u71 Z324 71)⟩,⟨Z1210,(R Z5254 u117 117),Z1210,Z1210⟩,⟨Z2195,(R (R Z5713 u102 102) u117 117),Z2195,Z2195⟩,⟨Z3106,Z6446,Z3106,Z3106⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z4663 u56 56) u120 120),Z7808,(R u80 (R u76 Z584 76) 80)⟩,⟨(R u27 Z1565 27),(R (R Z5362 u90 90) u127 127),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2401,(R Z5790 u107 107),Z2401,Z2401⟩,⟨Z3357,Z6710,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5008 u102 102) u117 117),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u99 Z1792 99),(R (R Z5529 u56 56) u120 120),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2612,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z2612,Z2612⟩,⟨Z3593,Z6885,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R Z7360 u28 28),(R u65 Z67 65)⟩,⟨Z1089,(R (R Z5158 u84 84) u107 107),Z1089,Z1089⟩,⟨Z2030,(R Z5642 u127 127),Z2030,Z2030⟩,⟨(R u57 Z2942 57),Z6232,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4459 u56 56) u120 120),(R Z7688 u28 28),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R (R Z5274 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2264 u12 12),(R Z5732 u102 102),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6498,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z625,(R Z4908 u84 84),Z7848,Z625⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5380 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),(R (R (R Z5808 u56 56) u107 107) u120 120),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3417,Z6774,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z843 65),Z5036,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1835,(R (R Z5555 u107 107) u117 117),Z1835,Z1835⟩,⟨(R u99 Z2656 99),Z5976,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3654,Z6920,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3880,Z7517,(R u76 Z182 76)⟩,⟨Z1126,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1126,Z1126⟩,⟨(R u57 Z2086 57),(R Z5668 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2959 121),Z6356,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4539 u102 102) u117 117),(R Z7733 u28 28),(R u65 Z424 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5295 u56 56) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2302,(R (R (R (R Z5751 u56 56) u102 102) u120 120) u127 127),Z2302,Z2302⟩,⟨(R u126 Z3207 126),(R Z6551 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4942 u90 90),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u65 Z1694 65),(R (R Z5399 u90 90) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,(R Z5827 u127 127),Z2507,Z2507⟩,⟨Z3458,Z6816,Z3458,Z3458⟩⟩,⟨⟨Z882,(R Z5065 u84 84),Z882,Z882⟩,⟨Z1857,(R Z5582 u117 117),Z1857,Z1857⟩,⟨Z2694,Z6022,Z2694,Z2694⟩,⟨Z3710,(R Z6995 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R Z7134 u28 28),(R u1 Z18 1)⟩,⟨Z974,(R Z5119 u84 84),Z974,Z974⟩,⟨Z1925,(R (R (R Z5605 u56 56) u102 102) u120 120),Z1925,Z1925⟩,⟨(R u62 Z2777 62),Z6092,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4176 u84 84) u117 117),Z7583,(R Z297 u102 102)⟩,⟨(R u71 Z1171 71),(R Z5231 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2159,Z5696,Z2159,Z2159⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z6411 u28 28),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨Z484,(R Z4616 u107 107),(R Z7765 u28 28),Z484⟩,⟨(R u126 Z1535 126),(R Z5346 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2360 62),Z5774,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3325,Z6666,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4990 u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1741,Z5515,Z1741,Z1741⟩,⟨Z2581,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2581,Z2581⟩,⟨Z3563,Z6858,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3808,(R Z7254 u28 28),(R u1 Z39 1)⟩,⟨Z1054,(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),Z1054,Z1054⟩,⟨(R u7 Z1993 7),Z5626,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6168,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4300 u90 90) u117 117),Z7628,(R u71 Z331 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5259 u102 102) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2210 u35 35),(R (R Z5718 u102 102) u107 107),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3117,(R Z6456 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z4683 u56 56) u120 120),Z7812,(R u80 (R u76 Z589 76) 80)⟩,⟨Z1581,(R (R Z5366 u90 90) u102 102),Z1581,Z1581⟩,⟨Z2407,(R (R Z5795 u107 107) u127 127),Z2407,Z2407⟩,⟨Z3375,Z6719,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z798 80),Z5015,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),(R Z5535 u102 102),(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,⟨Z2631,Z5890,Z2631,Z2631⟩,⟨Z3614,Z6890,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,Z7393,(R u65 Z71 65)⟩,⟨Z1103,(R (R (R Z5164 u84 84) u107 107) u127 127),Z1103,Z1103⟩,⟨(R Z2053 u56 56),(R (R Z5649 u117 117) u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2946 57),Z6252,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4483,(R Z7695 u28 28),(R u71 Z367 71)⟩,⟨(R Z1312 u28 28),(R Z5279 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u76 Z2281 76),(R Z5736 u102 102),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6514,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z635,(R (R Z4917 u84 84) u117 117),Z635,Z635⟩,⟨(R u80 Z1642 80),(R (R Z5384 u90 90) u107 107),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2455,(R (R (R Z5813 u107 107) u117 117) u127 127),Z2455,Z2455⟩,⟨Z3427,(R Z6796 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z851 65),(R Z5043 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1843 u35 35),Z5559,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2666,Z5986,Z2666,Z2666⟩,⟨Z3671,Z6954,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3884,Z7521,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2099 57),(R Z5673 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2963 121),(R Z6363 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4548 u102 102),(R Z7738 u28 28),(R u65 Z431 65)⟩,⟨Z1464,(R (R Z5300 u56 56) u120 120),Z1464,Z1464⟩,⟨Z2313,(R Z5755 u107 107),Z2313,Z2313⟩,⟨Z3228,(R Z6560 u28 28),Z3228,Z3228⟩⟩,⟨⟨(R u80 Z679 80),(R Z4946 u90 90),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5404 u90 90) u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u57 Z2516 57),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3500,Z6831,Z3500,Z3500⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5071 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1864,(R Z5586 u127 127),Z1864,Z1864⟩,⟨(R (R Z2714 u84 84) u120 120),Z6030,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3719,Z7012,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,Z7158,(R u65 Z23 65)⟩,⟨Z982,(R (R (R Z5124 u56 56) u84 84) u120 120),Z982,Z982⟩,⟨Z1929,Z5609,Z1929,Z1929⟩,⟨(R u62 Z2790 62),Z6108,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4239 u117 117),(R Z7588 u28 28),(R u7 Z314 7)⟩,⟨Z1177,(R Z5243 u117 117),Z1177,Z1177⟩,⟨Z2167,(R (R (R Z5702 u56 56) u117 117) u120 120),Z2167,Z2167⟩,⟨(R u121 Z3046 121),Z6428,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4635 u117 117),Z7771,(R Z515 u12 12)⟩,⟨(R u126 Z1546 126),(R Z5350 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2367 62),(R (R Z5780 u56 56) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3333,Z6680,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z745 71),Z4995,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1754,Z5519,Z1754,Z1754⟩,⟨Z2586,(R Z5858 u117 117),Z2586,Z2586⟩,⟨Z3569,Z6869,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,Z7308,(R u1 Z43 1)⟩,⟨(R Z1074 u117 117),(R Z5149 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2012 71),(R Z5631 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6188,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4311 u90 90) u127 127),Z7637,(R u7 Z335 7)⟩,⟨Z1235,(R (R (R Z5265 u56 56) u102 102) u120 120),Z1235,Z1235⟩,⟨Z2245,(R (R Z5723 u102 102) u107 107),Z2245,Z2245⟩,⟨Z3121,Z6476,Z3121,Z3121⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z4711 u56 56) u117 117) u120 120),Z7817,(R u76 Z596 76)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5371 u90 90) u102 102),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2417,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2417,Z2417⟩,⟨Z3384,Z6726,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z808 80),(R Z5022 u107 107),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R Z5541 u102 102) u127 127),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨(R u99 Z2642 99),Z5930,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3618,Z6895,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z7497,Z141⟩,⟨Z1112,(R (R Z5171 u84 84) u127 127),Z1112,Z1112⟩,⟨Z2074,(R Z5653 u102 102),Z2074,Z2074⟩,⟨(R u121 Z2950 121),Z6264,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z387,(R Z4516 u102 102),Z7703,Z387⟩,⟨(R u27 Z1355 27),(R (R Z5284 u107 107) u127 127),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2285,(R Z5741 u102 102),Z2285,Z2285⟩,⟨(R u126 Z3199 126),Z6526,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z646,(R Z4926 u102 102),Z646,Z646⟩,⟨Z1654,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1654,Z1654⟩,⟨(R (R Z2478 u16 16) u64 64),Z5817,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3445,Z6803,Z3445,Z3445⟩⟩,⟨⟨Z859,(R (R (R Z5051 u56 56) u117 117) u120 120),Z859,Z859⟩,⟨(R u99 Z1848 99),(R Z5568 u117 117),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2674,(R Z5992 u28 28),Z2674,Z2674⟩,⟨Z3689,(R Z6972 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4060 u90 90),(R Z7528 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5197 u90 90) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R (R Z5679 u107 107) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6380,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z450,(R Z4575 u117 117),(R Z7743 u28 28),Z450⟩,⟨(R Z1472 u30 30),(R (R (R Z5307 u56 56) u117 117) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2320,(R Z5759 u107 107),Z2320,Z2320⟩,⟨(R Z3233 u64 64),Z6572,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4976 u56 56) u120 120),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1718,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1718,Z1718⟩,⟨(R u121 Z2535 121),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3512,Z6837,Z3512,Z3512⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1879,Z5591,Z1879,Z1879⟩,⟨(R (R Z2718 u84 84) u120 120),Z6040,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3732,Z7090,Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,Z7113,(R u1 Z6 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z5087 u84 84) u90 90) u127 127),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1895,(R Z5598 u102 102),Z1895,Z1895⟩,⟨Z2732,Z6056,Z2732,Z2732⟩⟩,⟨⟨Z268,Z4095,Z7558,Z268⟩,⟨(R u7 Z1149 7),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2143,Z5687,Z2143,Z2143⟩,⟨Z3018,Z6394,Z3018,Z3018⟩⟩,⟨⟨(R Z464 u12 12),(R Z4587 u127 127),(R Z7757 u28 28),(R Z464 u12 12)⟩,⟨Z1490,(R (R Z5336 u90 90) u117 117),Z1490,Z1490⟩,⟨Z2345,(R Z5767 u127 127),Z2345,Z2345⟩,⟨(R (R Z3315 u120 120) u127 127),Z6596,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4982 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1729,Z1729⟩,⟨Z2560,(R Z5843 u117 117),Z2560,Z2560⟩,⟨Z3524,(R Z6845 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,Z7176,(R u65 Z32 65)⟩,⟨Z1023,(R Z5131 u84 84),Z1023,Z1023⟩,⟨Z1949,(R Z5616 u127 127),Z1949,Z1949⟩,⟨Z2836,(R Z6132 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z320 71),(R Z4263 u90 90),(R Z7594 u28 28),(R u71 Z320 71)⟩,⟨(R Z1205 u56 56),(R Z5249 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2186,(R Z5709 u102 102),Z2186,Z2186⟩,⟨(R (R Z3094 u28 28) u64 64),Z6440,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4647 u127 127),Z7796,(R u80 (R u76 Z578 76) 80)⟩,⟨(R u27 Z1559 27),(R Z5356 u90 90),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u126 Z2386 126),(R (R Z5786 u56 56) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3352,Z6702,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5004 u102 102),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1762,Z5525,Z1762,Z1762⟩,⟨Z2608,(R (R Z5866 u56 56) u120 120),Z2608,Z2608⟩,⟨Z3579,Z6879,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,Z7344,(R u65 Z64 65)⟩,⟨Z1082,(R Z5155 u84 84),Z1082,Z1082⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5637 u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z2939 57),Z6216,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4412 u56 56) u120 120),(R Z7651 u28 28),(R u7 Z344 7)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5270,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2254,(R (R (R Z5729 u56 56) u102 102) u120 120),Z2254,Z2254⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6492,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z620,(R (R (R Z4727 u56 56) u120 120) u127 127),Z7842,Z620⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z5376 u90 90),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5805 u107 107),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3412,Z6746,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z828 1),Z5030,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1832,(R Z5550 u127 127),Z1832,Z1832⟩,⟨(R u99 Z2649 99),Z5964,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3635,Z6900,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z164,Z3877,Z7508,Z164⟩,⟨Z1123,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1123,Z1123⟩,⟨(R Z2081 u120 120),(R Z5663 u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2956 121),Z6292,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4528 u102 102),Z7725,(R u65 Z418 65)⟩,⟨(R (R u27 Z1364 27) u28 28),(R Z5291 u127 127),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨Z2295,(R (R Z5748 u102 102) u117 117),Z2295,Z2295⟩,⟨(R u126 Z3204 126),(R Z6536 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z652,(R Z4939 u90 90),Z652,Z652⟩,⟨(R u1 Z1678 1),(R Z5395 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u80 Z2495 80),(R Z5822 u127 127),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3454,Z6810,Z3454,Z3454⟩⟩,⟨⟨Z877,(R Z5060 u84 84),Z877,Z877⟩,⟨(R u99 Z1853 99),(R Z5576 u127 127),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2682,Z6012,Z2682,Z2682⟩,⟨Z3703,Z6988,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,Z7125,(R u1 Z15 1)⟩,⟨(R (R Z969 u67 67) u91 91),(R (R Z5111 u84 84) u117 117),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5602 u102 102),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z2744,Z6068,Z2744,Z2744⟩⟩,⟨⟨Z294,(R Z4119 u127 127),(R Z7568 u28 28),Z294⟩,⟨(R u71 Z1165 71),(R Z5224 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2151,(R Z5692 u127 127),Z2151,Z2151⟩,⟨(R u57 (R u27 Z3022 27) 57),Z6406,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4608 u107 107) u117 117),(R Z7762 u28 28),(R u76 Z477 76)⟩,⟨Z1498,(R (R Z5341 u90 90) u102 102),Z1498,Z1498⟩,⟨(R u62 Z2354 62),(R (R Z5771 u56 56) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3321,Z6656,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z723 7),Z4986,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1736,Z5511,Z1736,Z1736⟩,⟨Z2570,(R Z5848 u117 117),Z2570,Z2570⟩,⟨Z3546,Z6853,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,Z7244,(R u1 Z36 1)⟩,⟨Z1047,(R (R Z5140 u84 84) u102 102),Z1047,Z1047⟩,⟨(R u7 Z1986 7),(R (R Z5621 u107 107) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2849 u56 56),Z6160,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4272 u90 90) u102 102),Z7607,(R u71 Z325 71)⟩,⟨Z1222,(R (R Z5255 u56 56) u120 120),Z1222,Z1222⟩,⟨Z2196,(R (R (R Z5714 u56 56) u102 102) u120 120),Z2196,Z2196⟩,⟨Z3114,Z6448,Z3114,Z3114⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4665,Z7809,(R u80 (R u76 Z585 76) 80)⟩,⟨(R u27 Z1566 27),(R (R Z5363 u90 90) u102 102),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2402,(R Z5791 u107 107),Z2402,Z2402⟩,⟨Z3359,Z6712,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R (R Z5009 u56 56) u102 102) u120 120),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u99 Z1794 99),Z5530,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2613,(R (R Z5871 u117 117) u127 127),Z2613,Z2613⟩,⟨Z3594,Z6887,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,Z7368,(R u65 Z68 65)⟩,⟨(R Z1097 u30 30),(R (R Z5159 u84 84) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2041,(R (R Z5644 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u57 Z2943 57),Z6240,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4460 u56 56) u120 120),(R Z7692 u28 28),(R u71 Z364 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5276 u127 127),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2268 u12 12),(R Z5733 u102 102),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u62 Z3181 62),Z6500,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z629,(R (R Z4910 u84 84) u102 102),Z7849,Z629⟩,⟨Z1637,(R (R Z5381 u90 90) u127 127),Z1637,Z1637⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z5810 u107 107) u127 127),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3422,Z6793,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z845 65),Z5037,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1836,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1836,Z1836⟩,⟨(R u99 Z2658 99),Z5978,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3661,Z6923,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3881,Z7518,(R (R Z190 u67 67) u84 84)⟩,⟨Z1127,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1127,Z1127⟩,⟨(R u57 Z2089 57),(R (R Z5669 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2960 121),Z6357,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4540 u102 102) u117 117),(R Z7735 u28 28),(R u65 Z427 65)⟩,⟨Z1447,Z5296,Z1447,Z1447⟩,⟨Z2304,(R (R Z5752 u102 102) u127 127),Z2304,Z2304⟩,⟨(R u126 Z3208 126),(R Z6552 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4943 u90 90) u107 107),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u65 Z1695 65),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),(R Z5828 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3493,Z6818,Z3493,Z3493⟩⟩,⟨⟨Z887,(R Z5066 u84 84),Z887,Z887⟩,⟨Z1858,(R (R Z5583 u117 117) u127 127),Z1858,Z1858⟩,⟨Z2695,Z6026,Z2695,Z2695⟩,⟨Z3713,(R Z6996 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R Z7135 u28 28),(R u65 Z20 65)⟩,⟨Z976,(R Z5120 u84 84),Z976,Z976⟩,⟨Z1926,(R Z5606 u102 102),Z1926,Z1926⟩,⟨(R u62 Z2780 62),Z6094,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4179 u56 56) u84 84) u120 120),Z7584,(R Z298 u102 102)⟩,⟨(R u71 Z1172 71),(R Z5234 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2161,(R Z5697 u127 127),Z2161,Z2161⟩,⟨(R u57 Z3032 57),(R Z6412 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4619 u107 107) u127 127),(R Z7766 u28 28),(R Z491 u90 90)⟩,⟨(R u126 Z1536 126),(R Z5347 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2362 62),(R Z5775 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3326,Z6668,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4991 u102 102),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1746,Z5516,Z1746,Z1746⟩,⟨Z2582,(R Z5852 u127 127),Z2582,Z2582⟩,⟨Z3564,Z6859,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3809,(R Z7255 u28 28),(R u1 Z40 1)⟩,⟨Z1070,(R (R Z5146 u84 84) u102 102),Z1070,Z1070⟩,⟨(R u7 Z1997 7),Z5627,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6172,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4303 u56 56) u90 90) u120 120),Z7629,(R u71 Z332 71)⟩,⟨(R Z1232 u120 120),(R Z5260 u102 102),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2242,(R (R Z5719 u102 102) u107 107),Z2242,Z2242⟩,⟨Z3118,Z6460,Z3118,Z3118⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z4684 u56 56) u120 120),Z7813,(R u80 (R u76 Z590 76) 80)⟩,⟨Z1582,(R (R Z5367 u90 90) u102 102),Z1582,Z1582⟩,⟨Z2411,(R Z5796 u107 107),Z2411,Z2411⟩,⟨Z3376,Z6720,Z3376,Z3376⟩⟩,⟨⟨(R u80 Z800 80),(R Z5017 u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5538 u102 102) u117 117),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R Z2634 u35 35),Z5906,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3615,(R Z6891 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,Z7489,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R Z5165 u84 84),Z1105,Z1105⟩,⟨(R Z2054 u56 56),(R (R Z5650 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2947 57),(R Z6254 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4487,(R Z7696 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5281 u107 107) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2282,(R (R Z5737 u102 102) u127 127),Z2282,Z2282⟩,⟨(R u126 Z3195 126),Z6516,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z637,(R (R (R Z4918 u56 56) u84 84) u120 120),Z637,Z637⟩,⟨(R u80 Z1646 80),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2459,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2459,Z2459⟩,⟨Z3430,Z6797,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5044 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1845 99),(R Z5562 u117 117),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2668,Z5988,Z2668,Z2668⟩,⟨Z3672,Z6955,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3885,(R Z7522 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5192 u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2105,(R (R Z5676 u107 107) u117 117),Z2105,Z2105⟩,⟨(R u121 Z2964 121),(R Z6364 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z436,(R Z4555 u107 107),(R Z7739 u28 28),Z436⟩,⟨(R Z1469 u30 30),Z5301,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2316,(R Z5756 u107 107),Z2316,Z2316⟩,⟨Z3229,(R Z6562 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R u80 Z680 80),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1703 65),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),(R Z5833 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,Z6834,Z3501,Z3501⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5072 u84 84) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1870,(R Z5587 u102 102),Z1870,Z1870⟩,⟨(R (R Z2715 u84 84) u120 120),Z6031,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3722,Z7024,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3782,Z7163,(R u65 Z28 65)⟩,⟨Z983,(R (R Z5126 u84 84) u127 127),Z983,Z983⟩,⟨Z1931,Z5610,Z1931,Z1931⟩,⟨(R u62 Z2792 62),Z6120,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4241 u56 56) u120 120),(R Z7589 u28 28),(R u7 Z315 7)⟩,⟨Z1182,(R (R Z5244 u56 56) u120 120),Z1182,Z1182⟩,⟨Z2177,(R (R Z5704 u117 117) u127 127),Z2177,Z2177⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6430,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R Z4636 u117 117),Z7772,(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨Z1553,(R (R Z5351 u90 90) u127 127),Z1553,Z1553⟩,⟨(R u62 Z2368 62),(R Z5782 u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3337,Z6682,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z746 71),Z4996,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,(R Z5520 u127 127),Z1758,Z1758⟩,⟨Z2589,(R (R Z5859 u117 117) u127 127),Z2589,Z2589⟩,⟨Z3570,Z6874,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,Z7309,(R u1 Z44 1)⟩,⟨(R Z1075 u117 117),(R Z5150 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2013 71),Z5632,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6192,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4380 u102 102),Z7639,(R u7 Z337 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5266 u102 102),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2247,(R (R (R Z5724 u102 102) u107 107) u127 127),Z2247,Z2247⟩,⟨Z3123,Z6480,Z3123,Z3123⟩⟩,⟨⟨Z599,(R (R (R Z4712 u56 56) u117 117) u120 120),Z7834,Z599⟩,⟨(R Z1603 u127 127),(R (R (R Z5372 u90 90) u102 102) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2423,(R Z5800 u107 107),Z2423,Z2423⟩,⟨Z3385,Z6735,Z3385,Z3385⟩⟩,⟨⟨Z811,(R Z5023 u107 107),Z811,Z811⟩,⟨Z1818,(R Z5542 u107 107),Z1818,Z1818⟩,⟨(R u99 Z2645 99),Z5942,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3619,Z6896,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z157,Z3873,Z7499,Z157⟩,⟨Z1113,(R Z5172 u84 84),Z1113,Z1113⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R Z5654 u102 102) u107 107),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u121 Z2951 121),Z6272,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4519 u102 102) u107 107),Z7707,(R u1 Z389 1)⟩,⟨(R u27 Z1358 27),Z5285,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u76 Z2286 76),(R (R Z5742 u102 102) u127 127),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3200 126),Z6528,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z647,Z4927,Z647,Z647⟩,⟨Z1659,(R Z5390 u90 90),Z1659,Z1659⟩,⟨(R (R Z2480 u16 16) u64 64),Z5818,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3446,Z6804,Z3446,Z3446⟩⟩,⟨⟨Z864,(R (R Z5053 u117 117) u127 127),Z864,Z864⟩,⟨(R u99 Z1849 99),(R (R Z5569 u56 56) u120 120),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2675,Z5996,Z2675,Z2675⟩,⟨Z3690,Z6973,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4075,(R Z7529 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5199 u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z5680,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6382,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z459,(R Z4576 u117 117),(R Z7744 u28 28),Z459⟩,⟨Z1475,(R Z5308 u117 117),Z1475,Z1475⟩,⟨Z2321,Z5761,Z2321,Z2321⟩,⟨(R Z3234 u64 64),Z6580,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z692 80),(R Z4978 u127 127),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1720,(R (R Z5411 u90 90) u127 127),Z1720,Z1720⟩,⟨(R u121 Z2541 121),(R Z5839 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3515,(R Z6839 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z917,(R (R Z5081 u84 84) u90 90),Z917,Z917⟩,⟨Z1885,Z5592,Z1885,Z1885⟩,⟨Z2722,Z6046,Z2722,Z2722⟩,⟨Z3733,Z7096,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3750,(R Z7118 u28 28),(R u1 Z7 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5102 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1897,(R (R Z5599 u102 102) u107 107),Z1897,Z1897⟩,⟨Z2735,Z6058,Z2735,Z2735⟩⟩,⟨⟨Z269,(R Z4108 u117 117),Z7561,Z269⟩,⟨(R u71 Z1158 71),(R Z5206 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2145,(R Z5689 u117 117),Z2145,Z2145⟩,⟨(R u57 Z3019 57),Z6400,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4591 u107 107),(R Z7759 u28 28),(R u76 Z467 76)⟩,⟨Z1495,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1495,Z1495⟩,⟨Z2346,Z5768,Z2346,Z2346⟩,⟨Z3318,Z6600,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z719 7),Z4983,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1732,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z1732,Z1732⟩,⟨Z2563,(R (R Z5844 u56 56) u120 120),Z2563,Z2563⟩,⟨Z3525,(R Z6846 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,Z7203,(R u65 Z33 65)⟩,⟨Z1032,(R Z5132 u84 84),Z1032,Z1032⟩,⟨Z1950,(R Z5617 u107 107),Z1950,Z1950⟩,⟨Z2839,Z6136,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z321 71),(R Z4264 u90 90),(R Z7595 u28 28),(R u71 Z321 71)⟩,⟨(R Z1206 u56 56),Z5250,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2187,(R Z5710 u102 102),Z2187,Z2187⟩,⟨(R (R Z3097 u28 28) u64 64),Z6442,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4648 u127 127),Z7803,(R u80 (R u76 Z579 76) 80)⟩,⟨(R u27 Z1560 27),(R Z5357 u90 90),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u126 Z2390 126),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3353,Z6705,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z787 80),(R Z5005 u102 102),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1763 u102 102),Z5527,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2610,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2610,Z2610⟩,⟨Z3589,Z6880,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3837,(R Z7353 u28 28),(R u65 Z65 65)⟩,⟨Z1083,(R (R Z5156 u84 84) u127 127),Z1083,Z1083⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5639 u117 117),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z2940 57),Z6224,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4416,Z7662,(R u71 Z361 71)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z5272,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2256,(R Z5730 u102 102),Z2256,Z2256⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6494 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z621,(R (R (R Z4728 u56 56) u120 120) u127 127),Z7843,Z621⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5378 u90 90) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2449 u107 107),(R (R Z5806 u107 107) u127 127),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3413,Z6756,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z830 1),(R Z5032 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1833,(R Z5551 u107 107),Z1833,Z1833⟩,⟨(R u99 Z2651 99),Z5968,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3637,Z6905,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3878,(R Z7512 u28 28),(R Z165 u12 12)⟩,⟨Z1124,(R Z5181 u84 84),Z1124,Z1124⟩,⟨(R (R Z2082 u102 102) u120 120),Z5665,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u121 Z2957 121),Z6350,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4531 u102 102),Z7727,(R u65 Z421 65)⟩,⟨(R (R u27 Z1365 27) u28 28),Z5292,(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨Z2299,(R (R (R Z5749 u102 102) u117 117) u127 127),Z2299,Z2299⟩,⟨(R u126 Z3205 126),(R Z6538 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z657,(R Z4940 u90 90),Z657,Z657⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5396 u90 90) u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u80 Z2498 80),(R Z5824 u117 117),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3455,Z6814,Z3455,Z3455⟩⟩,⟨⟨Z879,(R Z5061 u84 84),Z879,Z879⟩,⟨(R u99 Z1854 99),(R Z5580 u127 127),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2686,Z6014,Z2686,Z2686⟩,⟨Z3707,(R Z6992 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,Z7126,(R u1 Z16 1)⟩,⟨Z971,(R (R (R Z5112 u56 56) u84 84) u120 120),Z971,Z971⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5603 u102 102),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z2745,Z6080,Z2745,Z2745⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4148 u84 84) u102 102),(R Z7578 u28 28),(R Z295 u102 102)⟩,⟨(R u71 Z1167 71),Z5225,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2154,Z5693,Z2154,Z2154⟩,⟨(R u57 Z3029 57),Z6408,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z4611 u56 56) u107 107) u120 120),(R Z7763 u28 28),(R u76 Z479 76)⟩,⟨Z1499,(R (R Z5343 u90 90) u107 107),Z1499,Z1499⟩,⟨(R u62 Z2356 62),Z5772,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3322,Z6660,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z725 7),(R Z4987 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1737,Z5513,Z1737,Z1737⟩,⟨Z2573,(R (R Z5849 u117 117) u127 127),Z2573,Z2573⟩,⟨Z3547,Z6854,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3805,Z7245,(R u1 Z37 1)⟩,⟨Z1049,(R (R Z5141 u84 84) u102 102),Z1049,Z1049⟩,⟨(R u7 Z1987 7),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2850 u56 56),Z6162,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4275 u90 90),Z7608,(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),(R Z5257 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2202,(R Z5715 u102 102),Z2202,Z2202⟩,⟨Z3115,Z6450,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z586 76),Z4667,Z7810,(R u76 Z586 76)⟩,⟨Z1569,(R (R (R Z5364 u90 90) u102 102) u107 107),Z1569,Z1569⟩,⟨Z2404,(R (R Z5792 u107 107) u117 117),Z2404,Z2404⟩,⟨Z3372,Z6713,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5012 u107 107),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u99 Z1797 99),(R (R Z5533 u102 102) u107 107),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2620,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2620,Z2620⟩,⟨Z3596,Z6888,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,Z7372,(R u65 Z69 65)⟩,⟨(R Z1101 u30 30),(R (R Z5160 u84 84) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2045,(R Z5646 u127 127),Z2045,Z2045⟩,⟨(R u57 Z2944 57),Z6244,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4461,(R Z7693 u28 28),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5277 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2279,(R (R Z5734 u102 102) u117 117),Z2279,Z2279⟩,⟨(R u62 Z3182 62),Z6502,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z631,(R Z4911 u84 84),Z631,Z631⟩,⟨(R u80 Z1638 80),(R (R Z5382 u90 90) u107 107),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3424,Z6794,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z847 65),(R Z5038 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1837,(R Z5557 u107 107),Z1837,Z1837⟩,⟨(R u99 Z2659 99),Z5980,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3663,Z6926,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z194,Z3882,Z7519,Z194⟩,⟨Z1128,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1128,Z1128⟩,⟨(R u57 Z2095 57),Z5670,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),Z6358,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4543 u56 56) u102 102) u120 120),(R Z7736 u28 28),(R u65 Z428 65)⟩,⟨Z1459,(R Z5297 u127 127),Z1459,Z1459⟩,⟨Z2308,(R Z5753 u107 107),Z2308,Z2308⟩,⟨(R u126 Z3209 126),(R Z6554 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4944 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5401 u90 90),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u57 Z2512 57),(R (R Z5829 u56 56) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3495,(R Z6829 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z897,(R (R Z5069 u84 84) u117 117),Z897,Z897⟩,⟨Z1860,(R (R Z5584 u56 56) u120 120),Z1860,Z1860⟩,⟨Z2700,Z6028,Z2700,Z2700⟩,⟨Z3715,(R Z6999 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,Z7147,(R u65 Z21 65)⟩,⟨Z977,(R Z5121 u84 84),Z977,Z977⟩,⟨Z1927,(R (R Z5607 u102 102) u127 127),Z1927,Z1927⟩,⟨(R u62 Z2781 62),Z6100,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7585,(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z5236 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2162,(R (R Z5699 u56 56) u120 120),Z2162,Z2162⟩,⟨(R u57 (R u27 Z3033 27) 57),Z6416,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨Z493,Z4624,(R Z7767 u28 28),Z493⟩,⟨(R u126 Z1541 126),(R (R Z5348 u90 90) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2364 62),(R (R Z5776 u56 56) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3327,Z6672,Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4992,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1752,(R Z5517 u117 117),Z1752,Z1752⟩,⟨Z2584,(R (R Z5854 u56 56) u120 120),Z2584,Z2584⟩,⟨Z3566,Z6860,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R Z7256 u28 28),(R u1 Z41 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z5147 u84 84) u102 102) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2007 71),(R Z5628 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6180,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z4304 u56 56) u90 90) u120 120),Z7632,(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5262 u102 102),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2243,(R (R (R Z5721 u102 102) u107 107) u117 117),Z2243,Z2243⟩,⟨Z3119,Z6464,Z3119,Z3119⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R Z4699 u56 56) u120 120),Z7814,(R u80 (R u76 Z591 76) 80)⟩,⟨(R Z1600 u91 91),(R (R (R Z5369 u90 90) u102 102) u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2413,(R Z5797 u107 107),Z2413,Z2413⟩,⟨Z3380,Z6723,Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z5018 u56 56) u120 120),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R (R Z5539 u56 56) u102 102) u120 120),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨Z2635,Z5910,Z2635,Z2635⟩,⟨Z3616,Z6892,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,Z7490,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1107,(R (R Z5168 u84 84) u117 117),Z1107,Z1107⟩,⟨(R Z2055 u56 56),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2948 57),(R Z6256 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4504 u56 56) u120 120),Z7699,(R u80 (R u71 Z369 71) 80)⟩,⟨(R u27 Z1352 27),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u76 Z2283 76),(R (R Z5739 u102 102) u117 117),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3197 126),Z6518,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z641,(R (R Z4920 u84 84) u127 127),Z641,Z641⟩,⟨(R u80 Z1649 80),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2475 u64 64),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3441,Z6798,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5048 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1846 99),(R (R Z5563 u56 56) u120 120),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2669,(R Z5990 u28 28),Z2669,Z2669⟩,⟨Z3675,Z6959,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3886,(R Z7526 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5195 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6368,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z440,Z4559,(R Z7740 u28 28),Z440⟩,⟨(R Z1470 u30 30),(R Z5302 u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2318,(R (R Z5757 u107 107) u117 117),Z2318,Z2318⟩,⟨Z3231,(R Z6564 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z683,Z4966,Z683,Z683⟩,⟨(R u65 Z1704 65),(R Z5406 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2524 57),(R (R Z5834 u117 117) u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3505,Z6835,Z3505,Z3505⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5075 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1871,(R Z5589 u107 107),Z1871,Z1871⟩,⟨(R Z2716 u84 84),Z6032,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3725,Z7031,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3783,Z7164,(R u65 Z29 65)⟩,⟨Z986,(R (R Z5127 u84 84) u102 102),Z986,Z986⟩,⟨Z1937,Z5611,Z1937,Z1937⟩,⟨(R u126 Z2816 126),Z6124,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4243 u56 56) u120 120),(R Z7591 u28 28),(R u7 Z316 7)⟩,⟨Z1183,(R Z5246 u127 127),Z1183,Z1183⟩,⟨Z2180,(R (R Z5705 u56 56) u120 120),Z2180,Z2180⟩,⟨Z3071,Z6432,Z3071,Z3071⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z4639 u56 56) u120 120),Z7785,(R u80 (R u76 Z573 76) 80)⟩,⟨(R u27 Z1554 27),(R (R Z5352 u90 90) u102 102),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u126 Z2377 126),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3339,Z6688,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4999 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1759 u102 102),(R Z5521 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2602,(R (R Z5860 u56 56) u120 120),Z2602,Z2602⟩,⟨Z3572,Z6875,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,Z7320,(R u1 Z45 1)⟩,⟨Z1076,(R Z5151 u84 84),Z1076,Z1076⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5634 u117 117),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z2935 57),(R Z6196 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4392,(R Z7647 u28 28),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),(R (R Z5267 u102 102) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,(R Z5725 u102 102),Z2248,Z2248⟩,⟨Z3124,Z6484,Z3124,Z3124⟩⟩,⟨⟨Z606,(R (R Z4720 u117 117) u127 127),Z7838,Z606⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5373 u90 90) u107 107),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2425,(R (R Z5801 u107 107) u127 127),Z2425,Z2425⟩,⟨Z3386,Z6737,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5025 u107 107) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,Z5544,Z1829,Z1829⟩,⟨Z2646,Z5954,Z2646,Z2646⟩,⟨Z3620,Z6897,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z160,Z3874,(R Z7502 u28 28),Z160⟩,⟨Z1114,(R (R Z5174 u84 84) u117 117),Z1114,Z1114⟩,⟨(R Z2078 u102 102),(R Z5656 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z2953 121),Z6276,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4523 u102 102),Z7708,(R u1 Z392 1)⟩,⟨(R u27 Z1360 27),(R Z5288 u117 117),(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨(R u76 Z2287 76),(R (R (R Z5744 u56 56) u102 102) u120 120),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3201 126),Z6530,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z649,Z4929,Z649,Z649⟩,⟨(R u1 Z1666 1),(R Z5391 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2487 80),(R Z5819 u117 117),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3447,Z6807,Z3447,Z3447⟩⟩,⟨⟨Z869,(R (R Z5054 u56 56) u120 120),Z869,Z869⟩,⟨(R u99 Z1850 99),(R Z5571 u127 127),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2676,Z5998,Z2676,Z2676⟩,⟨Z3691,Z6976,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4079 u102 102),(R Z7530 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5200 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),(R Z5683 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6384,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z460,(R (R Z4579 u56 56) u120 120),(R Z7746 u28 28),Z460⟩,⟨Z1484,(R (R Z5309 u117 117) u127 127),Z1484,Z1484⟩,⟨Z2336,Z5763,Z2336,Z2336⟩,⟨(R u126 Z3302 126),Z6584,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 Z693 80),Z4979,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1723,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1723,Z1723⟩,⟨(R u121 Z2542 121),(R (R Z5840 u56 56) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3517,(R Z6840 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u27 Z926 27),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1888,(R Z5594 u117 117),Z1888,Z1888⟩,⟨Z2723,Z6048,Z2723,Z2723⟩,⟨Z3735,(R Z7097 u28 28),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35686 ok35686)
