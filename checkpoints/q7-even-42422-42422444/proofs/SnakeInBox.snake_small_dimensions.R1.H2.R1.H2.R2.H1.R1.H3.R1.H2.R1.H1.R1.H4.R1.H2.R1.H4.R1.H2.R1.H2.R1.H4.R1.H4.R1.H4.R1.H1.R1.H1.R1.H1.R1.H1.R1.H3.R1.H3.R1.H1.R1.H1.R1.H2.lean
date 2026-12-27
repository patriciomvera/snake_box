import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s16767 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94564040212524) (lf 57349) (lf 57349)) (node (lf 3959857203) (lf 6125057705276382412822) (lf 3959857203) (lf 3959857203)) (lf 2040009) (lf 9060483124)) (node (node (lf 1155211) (lf 139646433280052) (lf 1155211) (lf 1155211)) (node (lf 7084410014100092207262) (lf 101166210220070) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1007707) (lf 125351036780568)) (node (node (lf 86871553228934) (lf 1117021358502264918) (lf 86871553228934) (lf 86871553228934)) (lf 119310502109321) (lf 3350935) (lf 12482723892)) (node (node (lf 55528894275589) (lf 855785093397463048) (lf 55528894275589) (lf 55528894275589)) (lf 48933972287513) (lf 3473785) (lf 16643981398))) (node (node (node (lf 1335431) (lf 1053936877918961708) (lf 1335431) (lf 1335431)) (node (lf 34638307581975) (lf 7969885235038023893014) (lf 34638307581975) (lf 34638307581975)) (lf 17114685647) (lf 900825487650652224)) (node (node (lf 1695889) (lf 9371972910223507357750) (lf 1695889) (lf 1695889)) (node (lf 13356277955) (lf 8191327237512327004198) (lf 13356277955) (lf 13356277955)) (lf 3318163) (lf 6443139096)) (node (node (lf 86871821664394) (lf 1117021358502264928) (lf 86871821664394) (lf 86871821664394)) (lf 5302214727) (lf 3195211) (lf 12214550582)) (node (node (lf 819750800901554310) (lf 675616913140924428) (lf 819750800901554310) (lf 819750800901554310)) (lf 1826911) (lf 3506559) (lf 139653278580836))) (node (node (node (lf 10000343173) (lf 1116994970222805044) (lf 10000343173) (lf 10000343173)) (node (lf 34638576115755) (lf 972865486348222496) (lf 34638576115755) (lf 34638576115755)) (lf 1728691) (lf 125353386082390)) (node (node (lf 5435957257) (lf 109957605916744) (lf 5435957257) (lf 5435957257)) (node (lf 13490495621) (lf 972886383511928902) (lf 13490495621) (lf 13490495621)) (lf 3260687) (lf 128649974824984)) (node (node (lf 10671579287) (lf 666607514862911496) (lf 10671579287) (lf 10671579287)) (lf 5839167571) (lf 3473755) (lf 109964048269376)) (node (node (lf 6862972516324592599178) (lf 7969669061156398088212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1585320401457315920) (lf 9060483096) (lf 6040223784))) (node (node (node (lf 1630343) (lf 6845808692) (lf 1630343) (lf 1630343)) (node (lf 69823216705591) (lf 7969759141945038684196) (lf 69823216705591) (lf 69823216705591)) (lf 7986667575) (lf 12214255640)) (node (node (lf 12013756563) (lf 1117018059967332436) (lf 12013756563) (lf 12013756563)) (lf 40136939708425) (lf 3309863) (lf 17046683688)) (node (node (lf 2617548835) (lf 828750301493461000) (lf 2617548835) (lf 2617548835)) (lf 103367511432038939215151126) (lf 3359083) (lf 128656283091016)) (node (node (lf 3288719399) (lf 8191102047635353419796) (lf 3288719399) (lf 3288719399)) (lf 13134604257418382426180) (lf 15704342535) (lf 125351037157416)))) (node (node (node (node (lf 548869) (lf 8412535047308448284716) (lf 548869) (lf 548869)) (node (lf 12550856883) (lf 828753600967917590) (lf 12550856883) (lf 12550856883)) (lf 13355992207901063921706) (lf 837769595309211702)) (node (node (lf 1155085) (lf 8412553067204515938358) (lf 1155085) (lf 1155085)) (node (lf 35738356162593) (lf 882806693175001126) (lf 35738356162593) (lf 35738356162593)) (lf 2089087) (lf 1026915279751708696)) (node (node (lf 18143619768341) (lf 136347495694426) (lf 18143619768341) (lf 18143619768341)) (lf 1663051) (lf 3547567) (lf 704564)) (node (node (lf 94569074278532) (lf 972878683709308936) (lf 94569074278532) (lf 94569074278532)) (lf 66526963769369) (lf 3219847) (lf 835674))) (node (node (node (lf 1597587) (lf 9371972904725949218860) (lf 1597587) (lf 1597587)) (node (lf 105015777091735) (lf 828753601236353050) (lf 105015777091735) (lf 105015777091735)) (lf 974931) (lf 105562176798784)) (node (node (lf 1695879) (lf 9150639002936354357302) (lf 1695879) (lf 1695879)) (node (lf 13624729795) (lf 118759604551728) (lf 13624729795) (lf 13624729795)) (lf 3211529) (lf 6040502296)) (node (node (lf 2214846487) (lf 9372063007504822370404) (lf 2214846487) (lf 2214846487)) (lf 14966972619) (lf 3342673) (lf 128655075131446)) (node (node (lf 26940786647049) (lf 828753600296828940) (lf 26940786647049) (lf 26940786647049)) (lf 69825498701903) (lf 9060024331) (lf 136355146301546))) (node (node (node (lf 13221601413) (lf 109957203165236) (lf 13221601413) (lf 13221601413)) (node (lf 105015911211163) (lf 999900283084193824) (lf 105015911211163) (lf 105015911211163)) (lf 958549) (lf 139647037456474)) (node (node (lf 9731940489) (lf 1117002666804428872) (lf 9731940489) (lf 9731940489)) (node (lf 56630151028807) (lf 122058139484240) (lf 56630151028807) (lf 56630151028807)) (lf 3277077) (lf 12214255656)) (node (node (lf 14966579351) (lf 7969660047360073564168) (lf 14966579351) (lf 14966579351)) (lf 48933972254741) (lf 3440993) (lf 12885688384)) (node (node (lf 1417261) (lf 720657309608706068) (lf 1417261) (lf 1417261)) (lf 6913040483) (lf 139647037456408) (lf 139646432870440))) (node (node (node (lf 79791760533807327459983364) (lf 125351037190196) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 106115691405471) (lf 891813892295540772) (lf 106115691405471) (lf 106115691405471)) (lf 139654621749430) (lf 688152)) (node (node (lf 46732801155093) (lf 6845841494) (lf 46732801155093) (lf 46732801155093)) (lf 48933703852101) (lf 3178801) (lf 105564659515436)) (node (node (lf 12013838499) (lf 6125057697579801018376) (lf 12013838499) (lf 12013838499)) (lf 66526426882133) (lf 3195245) (lf 737364)) (node (node (lf 11745452199) (lf 972878684514615316) (lf 11745452199) (lf 11745452199)) (lf 15369789605) (lf 9060122664) (lf 139646433181736)))) (node (node (node (node (lf 548883) (lf 900814489246040108) (lf 548883) (lf 548883)) (node (lf 12550824083) (lf 882787994900496406) (lf 12550824083) (lf 12550824083)) (lf 7315742821) (lf 100064618561590)) (node (node (lf 11611021453) (lf 100062403919926) (lf 11611021453) (lf 11611021453)) (node (lf 106115691389089) (lf 972878685722574886) (lf 106115691389089) (lf 106115691389089)) (lf 17114783967) (lf 136347495333912)) (node (node (lf 48930482233367) (lf 1117021358502264922) (lf 48930482233367) (lf 48930482233367)) (lf 1053955576127045770) (lf 3342661) (lf 835636)) (node (node (lf 1026915284114751620) (lf 7305793433487435923464) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 2031833) (lf 3441021) (lf 15301640288))) (node (node (node (lf 1409359877) (lf 100061598367796) (lf 1409359877) (lf 1409359877)) (node (lf 9076653868811560468630) (lf 828753601639006240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 811091) (lf 109960223260744)) (node (node (lf 7600842271574581133446) (lf 102261427224634) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 15235375299) (lf 118753162035248) (lf 15235375299) (lf 15235375299)) (lf 3326217) (lf 139646433148952)) (node (node (lf 6375596059) (lf 972858891627593748) (lf 6375596059) (lf 6375596059)) (lf 1827023) (lf 3473749) (lf 12482936890)) (node (node (lf 58827831877675) (lf 101164465651724) (lf 58827831877675) (lf 58827831877675)) (lf 17047478430) (lf 9060024344) (lf 864785690750451752))) (node (node (node (lf 1105927) (lf 6443139124) (lf 1105927) (lf 1105927)) (node (lf 104466155389082) (lf 8191237162221244547104) (lf 104466155389082) (lf 104466155389082)) (lf 8121147495) (lf 128651921014880)) (node (node (lf 1543675923) (lf 9371999941716876279880) (lf 1543675923) (lf 1543675923)) (node (lf 98530627489893313900199942) (lf 7969885260326791331908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3277079) (lf 688168)) (node (node (lf 53330676293657) (lf 6124994647185017716744) (lf 53330676293657) (lf 53330676293657)) (lf 12544308434414017740820) (lf 3375461) (lf 136352327729216)) (node (node (lf 26941055082509) (lf 738671705970737172) (lf 26941055082509) (lf 26941055082509)) (lf 15369789635) (lf 12214919222) (lf 1053944574500093992))) (node (node (node (lf 900799099506311300) (lf 139646433181748) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 140200686117047) (lf 7305793448880598712356) (lf 140200686117047) (lf 140200686117047)) (lf 1693419988264583256) (lf 15301640216)) (node (node (lf 10000416900) (lf 128649974775894) (lf 10000416900) (lf 10000416900)) (lf 12101460469257547055112) (lf 3473717) (lf 11543461932)) (node (node (lf 15235080355) (lf 7969732104954111623176) (lf 15235080355) (lf 15235080355)) (lf 53332287348761) (lf 3391859) (lf 15704342612)) (node (node (lf 1433767) (lf 972858889278717972) (lf 1433767) (lf 1433767)) (lf 1612353544697692230) (lf 9060401192) (lf 1117018059967332392)))) (node (node (node (node (lf 1204357) (lf 1116987273641623596) (lf 1204357) (lf 1204357)) (node (lf 1387172460461703188) (lf 101165136740374) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 2089195) (lf 1144014369970962486)) (node (node (lf 1187979) (lf 1116992771199778870) (lf 1187979) (lf 1187979)) (node (lf 12953518240) (lf 7969876236634862157862) (lf 12953518240) (lf 12953518240)) (lf 3162371) (lf 109957605818392)) (node (node (lf 48929945329673) (lf 1117018059967332448) (lf 48929945329673) (lf 48929945329673)) (lf 13557596300) (lf 3260743) (lf 102266795671606)) (node (node (lf 88858040197222780681601030) (lf 7969885227341442498568) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 52232909840411) (lf 3383707) (lf 17046683744))) (node (node (node (lf 2483134469) (lf 1116992771199516724) (lf 2483134469) (lf 2483134469)) (node (lf 136352328261814) (lf 8191102054232423186464) (lf 136352328261814) (lf 136352328261814)) (lf 2023651) (lf 136348502523988)) (node (node (lf 3288473613) (lf 9150639005135377612858) (lf 3288473613) (lf 3288473613)) (node (lf 55531042054213) (lf 891820490707484740) (lf 55531042054213) (lf 55531042054213)) (lf 3326221) (lf 128649974775832)) (node (node (lf 10805829787) (lf 5534689829625983565832) (lf 10805829787) (lf 10805829787)) (lf 1513254010252492816) (lf 3490135) (lf 125356808634426)) (node (node (lf 102815948431523) (lf 5903633724897170210836) (lf 102815948431523) (lf 102815948431523)) (lf 53332690018385) (lf 105562176487448) (lf 1116987273641295912))) (node (node (node (lf 581639) (lf 139646433132596) (lf 581639) (lf 581639)) (node (lf 69823350956091) (lf 8191327234213792120864) (lf 69823350956091) (lf 69823350956091)) (lf 8523800663) (lf 1144050653854679160)) (node (node (lf 12013707411) (lf 136347495612500) (lf 12013707411) (lf 12013707411)) (node (lf 113263053914246) (lf 972886377069412422) (lf 113263053914246) (lf 113263053914246)) (lf 3211553) (lf 15301640232)) (node (node (lf 12886220958) (lf 675614716265152520) (lf 12886220958) (lf 12886220958)) (lf 48934106488855) (lf 3359079) (lf 13422510152)) (node (node (lf 11611226252) (lf 828753600833699860) (lf 11611226252) (lf 11611226252)) (lf 1053967672365564066) (lf 1106006) (lf 125351037141032))) (node (node (node (lf 106507) (lf 1053967664244621364) (lf 106507) (lf 106507)) (node (lf 105015911309471) (lf 7969885242734605287460) (lf 105015911309471) (lf 105015911309471)) (lf 16711884985) (lf 17046683672)) (node (node (lf 47830433718291) (lf 1144039658134208598) (lf 47830433718291) (lf 47830433718291)) (lf 110514274869385) (lf 3408183) (lf 128654404042796)) (node (node (lf 29140078370853) (lf 8191102041038283653128) (lf 29140078370853) (lf 29140078370853)) (lf 53332287332425) (lf 3375481) (lf 786518)) (node (node (lf 35737416572945) (lf 828750302432985110) (lf 35737416572945) (lf 35737416572945)) (lf 13208400238163494748198) (lf 100064618266676) (lf 819749693805723692))))) (node (node (node (node (node (lf 90117) (lf 1053936877918650412) (lf 90117) (lf 90117)) (node (lf 3557187619) (lf 738672805482364950) (lf 3557187619) (lf 3557187619)) (lf 16644866248) (lf 9060532276)) (node (node (lf 1269899) (lf 1117021358502264884) (lf 1269899) (lf 1269899)) (node (lf 9371810785588483047582) (lf 891803990382477350) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1007675) (lf 94561490010136)) (node (node (lf 100065692762246) (lf 1144050653250650198) (lf 100065692762246) (lf 100065692762246)) (lf 13490495625) (lf 3408193) (lf 12885426228)) (node (node (lf 88255274378863047984037892) (lf 882806691161735176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 66526426865689) (lf 3506553) (lf 17046683734))) (node (node (node (lf 1597575) (lf 94564845879340) (lf 1597575) (lf 1597575)) (node (lf 11437512784544503578646) (lf 972859988790345750) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 139653681889454) (lf 105562176667712)) (node (node (lf 1302667) (lf 1053942375477198902) (lf 1302667) (lf 1302667)) (node (lf 13624713411) (lf 972870983906361386) (lf 13624713411) (lf 13624713411)) (lf 3449251) (lf 125351037141016)) (node (node (lf 102265185853578) (lf 1144050653250650208) (lf 102265185853578) (lf 102265185853578)) (lf 6375989323) (lf 3178833) (lf 12214599734)) (node (node (lf 26940786663461) (lf 720652909414711308) (lf 26940786663461) (lf 26940786663461)) (lf 53332690034775) (lf 3539327) (lf 15704342630))) (node (node (node (lf 11074084997) (lf 900825483422728244) (lf 11074084997) (lf 11074084997)) (node (lf 34638576050203) (lf 891813892027105312) (lf 34638576050203) (lf 34638576050203)) (lf 135255098540210) (lf 9060532310)) (node (node (lf 3288604689) (lf 1026930672914825288) (lf 3288604689) (lf 3288604689)) (node (lf 15369543813) (lf 999907981276201030) (lf 15369543813) (lf 15369543813)) (lf 3293455) (lf 139646433280024)) (node (node (lf 12819095707) (lf 828743704423596040) (lf 12819095707) (lf 12819095707)) (lf 6107603027) (lf 3318163) (lf 12885590080)) (node (node (lf 8633859947400709554314) (lf 8191029990041315360788) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1585320401457315872) (lf 125353386082328) (lf 6442876968))) (node (node (node (lf 1122313) (lf 136347495612468) (lf 1122313) (lf 1122313)) (node (lf 96111964126363120197550110) (lf 101166076002340) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 17114800375) (lf 12482723864)) (node (node (lf 14161240211) (lf 1144039658134208596) (lf 14161240211) (lf 14161240211)) (lf 48933703852103) (lf 3408169) (lf 11543150636)) (node (node (lf 3422904355) (lf 7305631303900850290696) (lf 3422904355) (lf 3422904355)) (lf 1777753) (lf 3391851) (lf 136352864600136)) (node (node (lf 4228259887) (lf 972858889278455828) (lf 4228259887) (lf 4228259887)) (lf 13134604257418382426148) (lf 16644104312) (lf 6845808680)))) (node (node (node (node (lf 155655) (lf 819749697026965548) (lf 155655) (lf 155655)) (node (lf 12282388643) (lf 7305658333195195957270) (lf 12282388643) (lf 12282388643)) (lf 15772442795) (lf 864791193073483830)) (node (node (lf 9887652990688889487364) (lf 837769593094619190) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 175926223028272) (lf 891813892429758502) (lf 175926223028272) (lf 175926223028272)) (lf 1720444884832141406) (lf 5637570584)) (node (node (lf 13745439023113) (lf 1117018059967332442) (lf 13745439023113) (lf 13745439023113)) (lf 12175256455500754599946) (lf 3195205) (lf 737332)) (node (node (lf 125355869642914) (lf 999900281473581064) (lf 125355869642914) (lf 125355869642914)) (lf 66526426767385) (lf 3375485) (lf 15704342618))) (node (node (node (lf 1597603) (lf 9150638997438796218412) (lf 1597603) (lf 1597603)) (node (lf 7010591510958326464662) (lf 828752502127362080) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 974899) (lf 1116998269764829248)) (node (node (lf 1433759) (lf 864793389882146874) (lf 1433759) (lf 1433759)) (node (lf 14161600707) (lf 891820483057057840) (lf 14161600707) (lf 14161600707)) (lf 3227913) (lf 6443155480)) (node (node (lf 4228128799) (lf 1117021358502264934) (lf 4228128799) (lf 4228128799)) (lf 1695947) (lf 3375445) (lf 136351656640566)) (node (node (lf 1333088032240467976) (lf 7969759128750899150860) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 69825364451415) (lf 139647037456395) (lf 139653681234026))) (node (node (node (lf 11074183301) (lf 1117002666804314164) (lf 11074183301) (lf 11074183301)) (node (lf 102816351084699) (lf 7305793446681575456800) (lf 102816351084699) (lf 102816351084699)) (lf 958517) (lf 125353386082400)) (node (node (lf 10805715085) (lf 1144024264971305032) (lf 10805715085) (lf 10805715085)) (node (lf 56630687899719) (lf 999917876880851032) (lf 56630687899719) (lf 56630687899719)) (lf 3162391) (lf 12482723880)) (node (node (lf 14966841503) (lf 8191020976244990836744) (lf 14966841503) (lf 14966841503)) (lf 12544308436063486623812) (lf 3490145) (lf 125357211287616)) (node (node (lf 26941055131685) (lf 7969714097152671875092) (lf 26941055131685) (lf 26941055131685)) (lf 7181475939) (lf 11543085063) (lf 1026920777309929512))) (node (node (node (lf 79791760605864921497911300) (lf 6845841460) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 140200686117051) (lf 101166076264484) (lf 140200686117051) (lf 140200686117051)) (lf 2039929) (lf 704536)) (node (node (lf 10182981044251920580612) (lf 136347495645270) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 44535120437257) (lf 3375413) (lf 109962706092076)) (node (node (lf 15235063971) (lf 828752500516749320) (lf 15235063971) (lf 15235063971)) (lf 48934106603545) (lf 3285391) (lf 786516)) (node (node (lf 12819226795) (lf 891794095449096212) (lf 12819226795) (lf 12819226795)) (lf 15369543845) (lf 100064618266664) (lf 6845890600)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94563772039212) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837769598262853778) (lf 891795194289455126) (lf 837769598262853778) (lf 837769598262853778)) (lf 7315742765) (lf 100064618610742)) (node (node (lf 11610988677) (lf 1144014369366638646) (lf 11610988677) (lf 11610988677)) (node (lf 12953567416) (lf 999900283486847014) (lf 12953567416) (lf 12953567416)) (lf 17114783935) (lf 105558753935384)) (node (node (lf 48929945346057) (lf 1144042956669141082) (lf 48929945346057) (lf 48929945346057)) (lf 13624713357) (lf 3162439) (lf 15704342580)) (node (node (lf 125355869642884) (lf 882780299124572168) (lf 125355869642884) (lf 125355869642884)) (lf 16644776136) (lf 3473789) (lf 835680))) (node (node (node (lf 2483101701) (lf 100062001020980) (lf 2483101701) (lf 2483101701)) (node (lf 136902151184567) (lf 7305658338692754096160) (lf 136902151184567) (lf 136902151184567)) (lf 811059) (lf 109960223309896)) (node (node (lf 1187857) (lf 1053944574500356154) (lf 1187857) (lf 1187857)) (node (lf 8338874188302428700867) (lf 999917870841004080) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 3178765) (lf 6443188248)) (node (node (lf 4228112407) (lf 90168208261156) (lf 4228112407) (lf 4228112407)) (lf 53331750412361) (lf 3490133) (lf 12482953274)) (node (node (lf 90067113590792198824411146) (lf 7969885229540465754124) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 139652943691934) (lf 9060122648) (lf 94563771711528))) (node (node (node (lf 73735) (lf 125351037141044) (lf 73735) (lf 73735)) (node (lf 102816283967642) (lf 891800692518862880) (lf 102816283967642) (lf 102816283967642)) (lf 8121147479) (lf 136348502524000)) (node (node (lf 1812111379) (lf 6040502356) (lf 1812111379) (lf 1812111379)) (node (lf 927851487757353094) (lf 972885277557784644) (lf 927851487757353094) (lf 927851487757353094)) (lf 3293463) (lf 704552)) (node (node (lf 53330676293649) (lf 675614714117668872) (lf 53330676293649) (lf 53330676293649)) (lf 12544308436063486509076) (lf 3391845) (lf 139650862661696)) (node (node (lf 95119232770189) (lf 7969732111551181389844) (lf 95119232770189) (lf 95119232770189)) (lf 15369789603) (lf 12886007872) (lf 1116994970222805032))) (node (node (node (lf 109960357789828) (lf 6845890612) (lf 109960357789828) (lf 109960357789828)) (node (lf 140200686117039) (lf 882795692287361060) (lf 140200686117039) (lf 140200686117039)) (lf 206716307144792) (lf 835608)) (node (node (lf 10000416900) (lf 136347495694422) (lf 10000416900) (lf 10000416900)) (lf 12101460473106039078920) (lf 3506485) (lf 11543511084)) (node (node (lf 12013887651) (lf 828753600028393480) (lf 12013887651) (lf 12013887651)) (lf 66526426882121) (lf 3424627) (lf 16643981396)) (node (node (lf 1564847) (lf 999880487445594132) (lf 1564847) (lf 1564847)) (lf 1612353544697692198) (lf 9060483112) (lf 1144039658134208552)))) (node (node (node (node (lf 1335429) (lf 1144008871808499756) (lf 1335429) (lf 1335429)) (node (lf 11363716796102272647188) (lf 972878684648833046) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 1925327) (lf 102263641784378)) (node (node (lf 1187975) (lf 100062404018230) (lf 1187975) (lf 1187975)) (node (lf 4765294659) (lf 891803991053746214) (lf 4765294659) (lf 4765294659)) (lf 3187075) (lf 1117002666804314136)) (node (node (lf 48930482233353) (lf 1144039658134208608) (lf 48930482233353) (lf 48930482233353)) (lf 5436465227) (lf 3424585) (lf 109963377180726)) (node (node (lf 95668720124038) (lf 8191246156226359771144) (lf 95668720124038) (lf 95668720124038)) (lf 12765696389844703002698) (lf 3408255) (lf 15301656676))) (node (node (node (lf 4630618117) (lf 1144014369366392884) (lf 4630618117) (lf 4630618117)) (node (lf 16644513974) (lf 882793492458635296) (lf 16644513974) (lf 16644513974)) (lf 2023635) (lf 139647037456468)) (node (node (lf 5435957261) (lf 1026926274868314176) (lf 5435957261) (lf 5435957261)) (node (lf 11953868501719538221060) (lf 107764488208452) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 3162383) (lf 136347495694360)) (node (node (lf 10805829783) (lf 5903624711100845686792) (lf 10805829783) (lf 10805829783)) (lf 1513262256791076880) (lf 3359067) (lf 128655343566906)) (node (node (lf 129205167038635) (lf 6124994653782087483412) (lf 129205167038635) (lf 129205167038635)) (lf 53332690018337) (lf 109960223064088) (lf 1144008871808172072))) (node (node (node (lf 1122439) (lf 6040502324) (lf 1122439) (lf 1122439)) (node (lf 69823350956087) (lf 828753601907441700) (lf 69823350956087) (lf 69823350956087)) (lf 8523800631) (lf 327704)) (node (node (lf 14161191059) (lf 136347495645268) (lf 14161191059) (lf 14161191059)) (node (lf 1646665) (lf 999907975236288582) (lf 1646665) (lf 1646665)) (lf 3277089) (lf 835624)) (node (node (lf 105563922088080) (lf 7969669054559328321544) (lf 105563922088080) (lf 105563922088080)) (lf 47834326425623) (lf 3408231) (lf 13422559304)) (node (node (lf 95119165653132) (lf 7231871355800711905300) (lf 95119165653132) (lf 95119165653132)) (lf 1876069) (lf 704523) (lf 136347495596072))) (node (node (node (lf 221195) (lf 1117018059967332404) (lf 221195) (lf 221195)) (node (lf 140200551866551) (lf 972867685371740196) (lf 140200551866551) (lf 140200551866551)) (lf 136905708208312) (lf 94560953106456)) (node (node (lf 47832447000599) (lf 128649974825046) (lf 47832447000599) (lf 47832447000599)) (lf 14564270279) (lf 3424567) (lf 136350985551916)) (node (node (lf 55528357437477) (lf 101164196954120) (lf 55528357437477) (lf 55528357437477)) (lf 66526963769429) (lf 3408249) (lf 15301640278)) (node (node (lf 11215908654132681310224) (lf 7305631311597431685142) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 2040037) (lf 105562176487476) (lf 900814488306352172))))) (node (node (node (node (node (lf 155653) (lf 1116987273641361452) (lf 155653) (lf 155653)) (node (lf 3557187603) (lf 7969732112650693017622) (lf 3557187603) (lf 3557187603)) (lf 1925227) (lf 136348502523956)) (node (node (lf 1400971) (lf 1144042956669141044) (lf 1400971) (lf 1400971)) (node (lf 9371806279240076607646) (lf 972868784883105830) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1007725) (lf 94563637493784)) (node (node (lf 100066162565254) (lf 125351037239386) (lf 100066162565254) (lf 100066162565254)) (lf 14564270217) (lf 3440961) (lf 13422362676)) (node (node (lf 125905692565667) (lf 891813890416492552) (lf 125905692565667) (lf 125905692565667)) (lf 66526963769417) (lf 3539321) (lf 786522))) (node (node (node (lf 1335435) (lf 1053936877919010860) (lf 1335435) (lf 1335435)) (node (lf 11437512780695877238806) (lf 999881586957221910) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1007735) (lf 105559559241735)) (node (node (lf 1302663) (lf 1116992771199909942) (lf 1302663) (lf 1302663)) (node (lf 14161584323) (lf 108863999754288) (lf 14161584323) (lf 14161584323)) (lf 3383707) (lf 128649974677528)) (node (node (lf 837756402512576650) (lf 1144039658134224996) (lf 837756402512576650) (lf 837756402512576650)) (lf 6375989319) (lf 3211601) (lf 125356540198966)) (node (node (lf 22542605918217) (lf 7305631306099873546252) (lf 22542605918217) (lf 22542605918217)) (lf 69825498701915) (lf 9059893259) (lf 16643981414))) (node (node (node (lf 13221568645) (lf 105559156588596) (lf 13221568645) (lf 13221568645)) (node (lf 11585104751532957909034) (lf 101165807829024) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 991349) (lf 136348502523990)) (node (node (lf 5436088337) (lf 1117002666804412488) (lf 5436088337) (lf 5436088337)) (node (lf 1026930679425286276) (lf 111063023091786) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 3195157) (lf 11543085096)) (node (node (lf 14966579355) (lf 7305577260705321746440) (lf 14966579355) (lf 14966579355)) (lf 6107619411) (lf 3375457) (lf 12885606464)) (node (node (lf 8633913991695816810634) (lf 828750302298767380) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 12986944728738332016672) (lf 9060532248) (lf 128649974415400))) (node (node (node (lf 40134926082057) (lf 139646433148980) (lf 40134926082057) (lf 40134926082057)) (node (lf 106115691405495) (lf 891802890870849572) (lf 106115691405495) (lf 106115691405495)) (lf 16712130743) (lf 12885426200)) (node (node (lf 1220629) (lf 1117021358502264916) (lf 1220629) (lf 1220629)) (lf 44535120453641) (lf 3457321) (lf 100067101294636)) (node (node (lf 11208532131) (lf 7969714090555602108424) (lf 11208532131) (lf 11208532131)) (lf 53332287348821) (lf 3441003) (lf 139651399532616)) (node (node (lf 4228243499) (lf 891813891221798932) (lf 4228243499) (lf 4228243499)) (lf 13134604253569890156580) (lf 17046757502) (lf 136347495612456)))) (node (node (node (node (lf 548871) (lf 9371765739143089799212) (lf 548871) (lf 548871)) (node (lf 12282388627) (lf 7969741119849947774998) (lf 12282388627) (lf 12282388627)) (lf 15772246187) (lf 900819990092513334)) (node (node (lf 1206973497100812292) (lf 9150422830154240180278) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 175926223028256) (lf 909828290939273254) (lf 175926223028256) (lf 175926223028256)) (lf 1720444884832141374) (lf 5771788312)) (node (node (lf 48929945346069) (lf 1144039658134208602) (lf 48929945346069) (lf 48929945346069)) (lf 12175328513094792527882) (lf 3227973) (lf 786484)) (node (node (lf 1026915284114751620) (lf 7969849198544423469064) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 16644776136) (lf 3391869) (lf 16643981402))) (node (node (node (lf 7158066364012550996100) (lf 900819985864507444) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9076653869361651925142) (lf 7305649331493499338784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1007699) (lf 1144019867529101376)) (node (node (lf 1695903) (lf 102261427191866) (lf 1695903) (lf 1695903)) (node (lf 15235342531) (lf 972885277557686320) (lf 15235342531) (lf 15235342531)) (lf 3260681) (lf 125351037157400)) (node (node (lf 6375612447) (lf 9372063010803357253738) (lf 6375612447) (lf 6375612447)) (lf 14966972615) (lf 3391829) (lf 139650191573046)) (node (node (lf 1333091880732491784) (lf 101164465389580) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 17047478478) (lf 1105944) (lf 94561490010152))) (node (node (node (lf 13221666949) (lf 1144024264971190324) (lf 13221666949) (lf 13221666949)) (node (lf 104466155454634) (lf 882793493264105504) (lf 104466155454634) (lf 104466155454634)) (lf 2023543) (lf 9060532320)) (node (node (lf 10805715081) (lf 1117002666804510792) (lf 10805715081) (lf 10805715081)) (node (lf 56630687883331) (lf 7969885257028256448574) (lf 56630687883331) (lf 56630687883331)) (lf 3211543) (lf 12885426216)) (node (node (lf 1318945) (lf 5903633718300100444168) (lf 1318945) (lf 1318945)) (lf 12544308436063486623764) (lf 3514795) (lf 12885737536)) (node (node (lf 26941055131661) (lf 8191075026037589147668) (lf 26941055131661) (lf 26941055131661)) (lf 7181492323) (lf 1105972) (lf 1144014369366392872))) (node (node (node (lf 79174032212100) (lf 128649974726708) (lf 79174032212100) (lf 79174032212100)) (node (lf 106115691372719) (lf 972878685588357156) (lf 106115691372719) (lf 106115691372719)) (lf 1693419988264583256) (lf 737304)) (node (node (lf 10000416900) (lf 125351037239382) (lf 10000416900) (lf 10000416900)) (lf 48933166948361) (lf 3391797) (lf 11543412780)) (node (node (lf 11476983971) (lf 7305649318299359805448) (lf 11476983971) (lf 11476983971)) (lf 53332287348809) (lf 3482023) (lf 15301640276)) (node (node (lf 1433771) (lf 7969885233938512265236) (lf 1433771) (lf 1433771)) (lf 125909249589412) (lf 105562176487464) (lf 136347495694376)))) (node (node (node (node (lf 1106053) (lf 1026915279752036396) (lf 1106053) (lf 1106053)) (node (lf 29140480991253) (lf 82468741185558) (lf 29140480991253) (lf 29140480991253)) (lf 7315693613) (lf 100064887095350)) (node (node (lf 774698310208405636) (lf 100062001283126) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106115624272032) (lf 7305793449980110340134) (lf 106115624272032) (lf 106115624272032)) (lf 17114587327) (lf 109956800512024)) (node (node (lf 18143619751945) (lf 1144050653250650202) (lf 18143619751945) (lf 18143619751945)) (lf 1663117) (lf 3211591) (lf 16643981364)) (node (node (lf 56628003282983) (lf 7969876220142187741192) (lf 56628003282983) (lf 56628003282983)) (lf 16644776136) (lf 3539325) (lf 15704342624))) (node (node (node (lf 4630585349) (lf 1026920777309929524) (lf 4630585349) (lf 4630585349)) (node (lf 12886417590) (lf 747685504442744864) (lf 12886417590) (lf 12886417590)) (lf 679987) (lf 9060401236)) (node (node (lf 1140957193) (lf 1144016568389943354) (lf 1140957193) (lf 1140957193)) (node (lf 1613893) (lf 891817192172601406) (lf 1613893) (lf 1613893)) (lf 3195149) (lf 139646433181720)) (node (node (lf 6375596055) (lf 101166076616740) (lf 6375596055) (lf 6375596055)) (lf 53331750363153) (lf 3539285) (lf 12482986042)) (node (node (lf 102816082665643) (lf 972854491232206860) (lf 102816082665643) (lf 102816082665643)) (lf 139652943691934) (lf 100064618266648) (lf 94564040146984))) (node (node (node (lf 188423) (lf 6845792308) (lf 188423) (lf 188423)) (node (lf 1564735) (lf 7969885240535582031904) (lf 1564735) (lf 1564735)) (lf 8121147447) (lf 139647037456480)) (node (node (lf 1812127763) (lf 6443155540) (lf 1812127763) (lf 1812127763)) (node (lf 109964519030918) (lf 999906875724660804) (lf 109964519030918) (lf 109964519030918)) (lf 3244315) (lf 737320)) (node (node (lf 10625756950164884619280) (lf 828744803935240200) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 52232775721031) (lf 3424613) (lf 13422461000)) (node (node (lf 11611226276) (lf 8191093040436098662420) (lf 11611226276) (lf 11611226276)) (lf 15772442819) (lf 1106004) (lf 5772050472))) (node (node (node (lf 109960827576454) (lf 136347495694388) (lf 109960827576454) (lf 109960827576454)) (node (lf 140200686117023) (lf 7969876235535350530084) (lf 140200686117023) (lf 140200686117023)) (lf 16712130745) (lf 15704342552)) (node (node (lf 1220740) (lf 125351171489878) (lf 1220740) (lf 1220740)) (lf 119310502125765) (lf 3522869) (lf 125355869110316)) (node (node (lf 15235113123) (lf 7305658325498614562824) (lf 15235113123) (lf 15235113123)) (lf 48934106505241) (lf 3506547) (lf 17046683732)) (node (node (lf 26941189365801) (lf 8191327227616722354196) (lf 26941189365801) (lf 26941189365801)) (lf 13208400238163494748198) (lf 139647037456424) (lf 139646433280040)))) (node (node (node (node (lf 1597573) (lf 1026915279752052780) (lf 1597573) (lf 1597573)) (node (lf 1387172460461588500) (lf 999900282413105174) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 2089167) (lf 102263641866298)) (node (node (lf 1302673) (lf 1053942375477149750) (lf 1302673) (lf 1302673)) (node (lf 5033730115) (lf 7969885243834116915238) (lf 5033730115) (lf 5033730115)) (lf 3195139) (lf 5772050456)) (node (node (lf 1269787) (lf 128649974825056) (lf 1269787) (lf 1269787)) (lf 5436465223) (lf 3457353) (lf 12214501430)) (node (node (lf 100066766635142) (lf 972852292208951304) (lf 100066766635142) (lf 100066766635142)) (lf 12765696389844703002650) (lf 3441023) (lf 128658162139236))) (node (node (node (lf 4630683653) (lf 900822184887795764) (lf 4630683653) (lf 4630683653)) (node (lf 136352328261814) (lf 891800691847594016) (lf 136352328261814) (lf 136352328261814)) (lf 2023603) (lf 9060434006)) (node (node (lf 2214731785) (lf 105559962157120) (lf 2214731785) (lf 2214731785)) (node (lf 11953940559313576148996) (lf 972885284000301124) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 3211535) (lf 139646433230872)) (node (node (lf 12819112095) (lf 6051198663690790535176) (lf 12819112095) (lf 12819112095)) (lf 12396644407632502259728) (lf 3391835) (lf 136351925076026)) (node (node (lf 129205167055019) (lf 828744804740546580) (lf 129205167055019) (lf 129205167055019)) (lf 53332689952801) (lf 9060384792) (lf 100059182432296))) (node (node (node (lf 1237127) (lf 6443155508) (lf 1237127) (lf 1237127)) (node (lf 69823350956079) (lf 7305658340891777351716) (lf 69823350956079) (lf 69823350956079)) (lf 7986798679) (lf 11543085080)) (node (node (lf 10403111059) (lf 136347495694420) (lf 10403111059) (lf 10403111059)) (node (lf 44535120453701) (lf 8191327255104513048646) (lf 44535120453701) (lf 44535120453701)) (lf 3195173) (lf 15704342568)) (node (node (lf 105563922088080) (lf 8191029983444245594120) (lf 105563922088080) (lf 105563922088080)) (lf 52232641372183) (lf 3424615) (lf 125357748158536)) (node (node (lf 11611177100) (lf 747678907372978196) (lf 11611177100) (lf 11611177100)) (lf 59930162520133) (lf 737291) (lf 139646433132584))) (node (node (node (lf 352267) (lf 1144039658134208564) (lf 352267) (lf 352267)) (node (lf 140200551866527) (lf 8191327236412815376420) (lf 140200551866527) (lf 140200551866527)) (lf 1040507) (lf 3489988632)) (node (node (lf 84022336846697872777953286) (lf 136347495743574) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 119310502125705) (lf 3391803) (lf 139649520484396)) (node (node (lf 55528894308389) (lf 891787497708060680) (lf 55528894308389) (lf 55528894308389)) (lf 53332287332377) (lf 3424633) (lf 835670)) (node (node (lf 1466419) (lf 7969714098252183502870) (lf 1466419) (lf 1466419)) (lf 1876169) (lf 9060401204) (lf 94563637559340))))) (node (node (node (node (node (lf 286725) (lf 1144008871808237612) (lf 286725) (lf 286725)) (node (lf 3959873587) (lf 747680004737122326) (lf 3959873587) (lf 3959873587)) (lf 13355992207901063921738) (lf 139647037456436)) (node (node (lf 1663115) (lf 1144050653250650164) (lf 1663115) (lf 1663115)) (node (lf 1581121) (lf 855785095410728998) (lf 1581121) (lf 1581121)) (lf 208915397509228) (lf 94563771711512)) (node (node (lf 819742003734659206) (lf 6845890650) (lf 819742003734659206) (lf 819742003734659206)) (lf 972888033719779464) (lf 3522881) (lf 688180)) (node (node (lf 125905692565637) (lf 101164197216264) (lf 125905692565637) (lf 125905692565637)) (lf 53332287234073) (lf 3187075) (lf 15301640282))) (node (node (node (lf 1335443) (lf 9150611975841031946284) (lf 1335443) (lf 1335443)) (node (lf 105015777091751) (lf 8191327228716233981974) (lf 105015777091751) (lf 105015777091751)) (lf 974947) (lf 105562176749632)) (node (node (lf 1433735) (lf 1144014369366786102) (lf 1433735) (lf 1433735)) (node (lf 15235326147) (lf 12348686384) (lf 15235326147) (lf 15235326147)) (lf 3178761) (lf 136347495596056)) (node (node (lf 2214846491) (lf 9150639028225121796196) (lf 2214846491) (lf 2214846491)) (lf 13893198023) (lf 3244369) (lf 12214648886)) (node (node (lf 26940786663433) (lf 7969732107153134878732) (lf 26940786663433) (lf 26940786663433)) (lf 69825498701911) (lf 1105931) (lf 17046683750))) (node (node (node (lf 11074117765) (lf 1053947873035026484) (lf 11074117765) (lf 11074117765)) (node (lf 105015911276715) (lf 972878685319921696) (lf 105015911276715) (lf 105015911276715)) (lf 958565) (lf 139647037456470)) (node (node (lf 5436219409) (lf 109957605933128) (lf 5436219409) (lf 5436219409)) (node (lf 56629748359235) (lf 118759604551760) (lf 56629748359235) (lf 56629748359235)) (lf 3227925) (lf 426024)) (node (node (lf 12819095703) (lf 666607517010395144) (lf 12819095703) (lf 12819095703)) (lf 14161559698) (lf 3408225) (lf 12885639232)) (node (node (lf 8633913991695749628042) (lf 7305631310497920057364) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1585320401054597152) (lf 136348502523928) (lf 136347495333928))) (node (node (node (lf 79790579942186610048679940) (lf 6443188276) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 106115691405487) (lf 972867685371478052) (lf 106115691405487) (lf 106115691405487)) (lf 17114783927) (lf 13422362648)) (node (node (lf 46732801122323) (lf 125351037190230) (lf 46732801122323) (lf 46732801122323)) (lf 48933166964745) (lf 3260715) (lf 102266124582956)) (node (node (lf 11476967587) (lf 8191075019440519381000) (lf 11476967587) (lf 11476967587)) (lf 48934106603593) (lf 3457387) (lf 704596)) (node (node (lf 4228243495) (lf 101165002522644) (lf 4228243495) (lf 4228243495)) (lf 13134604257418382180388) (lf 94567328481320) (lf 136347495645224)))) (node (node (node (node (lf 286739) (lf 900814489111822380) (lf 286739) (lf 286739)) (node (lf 12550824099) (lf 8191102048734865047574) (lf 12550824099) (lf 12550824099)) (lf 129207784521898) (lf 100064618528822)) (node (node (lf 1206988890464952330) (lf 1026920777310175286) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 175926222913568) (lf 101166210482214) (lf 175926222913568) (lf 175926222913568)) (lf 14093884496544902398014) (lf 125351036878872)) (node (node (lf 18143619768329) (lf 139646433280090) (lf 18143619768329) (lf 18143619768329)) (lf 15772246211) (lf 3260741) (lf 15301640244)) (node (node (lf 125355399856260) (lf 8191210127429340741640) (lf 125355399856260) (lf 125355399856260)) (lf 1777864) (lf 3416479) (lf 17046683738))) (node (node (node (lf 872488965) (lf 100061329932340) (lf 872488965) (lf 872488965)) (node (lf 9076653869361651826838) (lf 7969732118148251156512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1007667) (lf 109960223178824)) (node (node (lf 1695919) (lf 1026922976333479994) (lf 1695919) (lf 1695919)) (node (lf 14161633475) (lf 972886377069330480) (lf 14161633475) (lf 14161633475)) (lf 3293449) (lf 128649974693912)) (node (node (lf 2080595991) (lf 675621316220600340) (lf 2080595991) (lf 2080595991)) (lf 1695943) (lf 3424597) (lf 109963645616186)) (node (node (lf 1400875) (lf 972854491231944716) (lf 1400875) (lf 1400875)) (lf 14966964382) (lf 196619) (lf 819749693805658152))) (node (node (node (lf 13221798021) (lf 5772050484) (lf 13221798021) (lf 13221798021)) (node (lf 104466155454618) (lf 7969876233336327274528) (lf 104466155454618) (lf 104466155454618)) (lf 8523817079) (lf 9328967776)) (node (node (lf 87970662154376) (lf 1144024264971436104) (lf 87970662154376) (lf 87970662154376)) (node (lf 56630687948871) (lf 891820483728162884) (lf 56630687948871) (lf 56630687948871)) (lf 3227927) (lf 13422362664)) (node (node (lf 35736342749209) (lf 6051207670890045292552) (lf 35736342749209) (lf 35736342749209)) (lf 102762974708232082422267924) (lf 3539297) (lf 128655746220096)) (node (node (lf 24741897609229) (lf 6125057704176870785044) (lf 24741897609229) (lf 24741897609229)) (lf 15772459235) (lf 425995) (lf 102260621656104))) (node (node (node (lf 900799099506311300) (lf 136347495645236) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106115691372703) (lf 999900283352629284) (lf 106115691372703) (lf 106115691372703)) (lf 206716307161204) (lf 786456)) (node (node (lf 1220754) (lf 6845890646) (lf 1220754) (lf 1220754)) (lf 48933703852041) (lf 3424565) (lf 11543429164)) (node (node (lf 12013854883) (lf 738665111048454152) (lf 12013854883) (lf 12013854883)) (lf 66526963769431) (lf 3359091) (lf 835668)) (node (node (lf 12819226791) (lf 8191246162823429537812) (lf 12819226791) (lf 12819226791)) (lf 56631493189671) (lf 109960223064104) (lf 125351171489832)))) (node (node (node (node (lf 1138821) (lf 94564845781036) (lf 1138821) (lf 1138821)) (node (lf 1387172460461703204) (lf 972859988790083606) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1639370194860933164) (lf 1116992772206690358)) (node (node (lf 81605370723245044590002182) (lf 100062403936310) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953567392) (lf 882796791798988838) (lf 12953567392) (lf 12953567392)) (lf 140204243140798) (lf 109956934729752)) (node (node (lf 48930482233365) (lf 125351171489888) (lf 48930482233365) (lf 48930482233365)) (lf 1613965) (lf 3227975) (lf 17046683700)) (node (node (lf 56628540153895) (lf 891787498379329544) (lf 56628540153895) (lf 56628540153895)) (lf 52232909905995) (lf 3359103) (lf 16643981408))) (node (node (node (lf 1409392645) (lf 1053942375476805684) (lf 1409392645) (lf 1409392645)) (node (lf 136352328261814) (lf 7969741125347505913888) (lf 136352328261814) (lf 136352328261814)) (lf 111830139851395718072385586) (lf 9060483156)) (node (node (lf 2214731789) (lf 1026922976467779642) (lf 2214731789) (lf 2214731789)) (node (lf 46734143692867) (lf 972881985465417790) (lf 46734143692867) (lf 46734143692867)) (lf 3244301) (lf 125351037239320)) (node (node (lf 6375858207) (lf 7969624018563054534664) (lf 6375858207) (lf 6375858207)) (lf 12396644407632502259728) (lf 3359063) (lf 12483035194)) (node (node (lf 129204361732267) (lf 8191327223218675843084) (lf 129204361732267) (lf 129204361732267)) (lf 139652943691934) (lf 102263641554968) (lf 94564442800168))) (node (node (node (lf 319495) (lf 136347495596084) (lf 319495) (lf 319495)) (node (lf 35738356244527) (lf 8191246169420499304480) (lf 35738356244527) (lf 35738356244527)) (lf 8523800679) (lf 139647037456486)) (node (node (lf 10134659219) (lf 128649974693972) (lf 10134659219) (lf 10134659219)) (node (lf 113263121064070) (lf 8191327254005001420868) (lf 113263121064070) (lf 113263121064070)) (lf 3178785) (lf 786472)) (node (node (lf 10805821584) (lf 7305586267904576503816) (lf 10805821584) (lf 10805821584)) (lf 52232775720983) (lf 3457381) (lf 13422477384)) (node (node (lf 95119165653132) (lf 747678905225494548) (lf 95119165653132) (lf 95119165653132)) (lf 15772442787) (lf 688139) (lf 6443139112))) (node (node (node (lf 109960827576452) (lf 139646433230900) (lf 109960827576452) (lf 109960827576452)) (node (lf 105015911309487) (lf 891802891542118436) (lf 105015911309487) (lf 105015911309487)) (lf 136905775325369) (lf 16643981336)) (node (node (lf 1237015) (lf 1117018059967332438) (lf 1237015) (lf 1237015)) (lf 13490512069) (lf 3359031) (lf 11543560236)) (node (node (lf 1351717) (lf 7969741112153366380552) (lf 1351717) (lf 1351717)) (lf 66526426882073) (lf 3252619) (lf 737366)) (node (node (lf 35737416605737) (lf 6125039690877872898070) (lf 35737416605737) (lf 35737416605737)) (lf 1612353544697462822) (lf 94567060471852) (lf 1144050653250650152)))) (node (node (node (node (lf 1204359) (lf 94564845797420) (lf 1204359) (lf 1204359)) (node (lf 1499191) (lf 7969876227838769135638) (lf 1499191) (lf 1499191)) (lf 2089135) (lf 1144016568994218042)) (node (node (lf 1433745) (lf 1026920777444524086) (lf 1433745) (lf 1433745)) (node (lf 5033746499) (lf 972868784883367974) (lf 5033746499) (lf 5033746499)) (lf 3293443) (lf 6040485912)) (node (node (lf 10404224882845061103626) (lf 139646433280096) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 6376005711) (lf 3162443) (lf 12214517814)) (node (node (lf 100067236438150) (lf 8191327221019652587528) (lf 100067236438150) (lf 100067236438150)) (lf 12765696388194831515674) (lf 3473791) (lf 136354743648356))) (node (node (node (lf 9463472261) (lf 102260621656116) (lf 9463472261) (lf 9463472261)) (node (lf 16644571321) (lf 87966299324448) (lf 16644571321) (lf 16644571321)) (lf 1859763) (lf 9060483158)) (node (node (lf 3288473609) (lf 109956934828104) (lf 3288473609) (lf 3288473609)) (node (lf 15369543875) (lf 108863999836230) (lf 15369543875) (lf 15369543875)) (lf 3244303) (lf 125351171489816)) (node (node (lf 14966595743) (lf 6124985639985762959368) (lf 14966595743) (lf 14966595743)) (lf 1513262256791027728) (lf 3440987) (lf 139650460008506)) (node (node (lf 129205167022243) (lf 7305586274501646270484) (lf 129205167022243) (lf 129205167022243)) (lf 53332287299617) (lf 9060401176) (lf 5771788328))) (node (node (node (lf 1368199) (lf 125351037157428) (lf 1368199) (lf 1368199)) (node (lf 69823350956063) (lf 7969741127546529169444) (lf 69823350956063) (lf 69823350956063)) (lf 7986798647) (lf 426008)) (node (node (lf 14161207443) (lf 125351171489876) (lf 14161207443) (lf 14161207443)) (node (lf 48933166964805) (lf 999917870841004112) (lf 48933166964805) (lf 48933166964805)) (lf 3162407) (lf 16643981352)) (node (node (lf 12886220944) (lf 6125039683181291503624) (lf 12886220944) (lf 12886220944)) (lf 103367511432038939215151174) (lf 3457383) (lf 13422608456)) (node (node (lf 3288719403) (lf 7969741118750436147220) (lf 3288719403) (lf 3288719403)) (lf 59930162274341) (lf 1106016) (lf 6443155496))) (node (node (node (lf 614411) (lf 128649974825012) (lf 614411) (lf 614411)) (node (lf 140200551833759) (lf 828755801064947750) (lf 140200551833759) (lf 140200551833759)) (lf 1007723) (lf 105557411561496)) (node (node (lf 84023517438318590189256710) (lf 139646433280086) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 14564270277) (lf 3277119) (lf 12214255668)) (node (node (lf 55528894341157) (lf 972852292208689160) (lf 55528894341157) (lf 55528894341157)) (lf 66526426865737) (lf 3449251) (lf 15704342614)) (node (node (lf 3691421747) (lf 8191075027137100775446) (lf 3691421747) (lf 3691421747)) (lf 16711983305) (lf 9328836660) (lf 94563771777068))))))
set_option maxRecDepth 524288 in
private def p16767 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10da153c14702090a9615382a5088504c609884ae89cf010457f40d781ae0402267c4a9096a0232117c2fb05ad08ae115843d045d098e27384cf04c512ee06084ba800f078c003456b80f22dc20b8c47d02e100160948004801f01e4007456788fa2d022aec47d166101ae029806a80d3014c034440988fe1022203c47f080d0e6e240839a87cb111c1f2411f80f6047a0ccc0570331022e03c808a861b01fc18642d180b20b4207fc05501fd0c2e03f830a811b01e4046408f80f2023a10dc44b043508662258218843b112c10e434f88920d3a1a9c44906a50d462248350869b11241a642178896085a237c44508dd122e23e848a848b120c122439f89020e7a1cec481073911ce2228472869711241a5448d88fa12321f3c44707cd0f8622383e087c7111c1f1406d80ba01b229dc57f0a7515562bf855c8a3715fc28d454d8afe155228fc58f0ae9131e2bb84c6895f161c25740138b0e004a284c5870a3d141e284850689eb142427a454b8a9a152a29cc54d0a7114ce2a685328ac315b42b3455f8ada157a28ec56d0a39155e2b685568933166424c45598b321582294c5990ab1140628085288a23140428844db8ad6136a20bc589082d142e2c4850a89bb162426e44878b2a121a2bac58d090d15be2c984868ad3164424344378aea10da24cc56f086d105e2b48416802712640094b8983d6106413581c69673112c59c4b6d89022db2247c47d091d2c960428b248343017c0d0419d80be06720cfc05f033d071e04281c6838302140e041c3810a070a083c05d020d01d602d8074812b020404a410180ba0402038c05b00e1038e04180e28243020c09042d580c20b5216bc06105ad2c3e1548b0e95fb011457e4ae380be2b8a5c3c3d500592d1605f8b44970b04ec0824b838a460cea16cc06105b1138609f83b4807301e405c81d10072022a24fc013093e13825c0c3bf066d2dfe0f8819b80be066a5bec13b01610ede04e80a1076d071604281c496f7016c0218070969f02ac5a74b49807e016c5a44b0d80862c0203bc04500ed15c61de833a899315ac26445438a460cf2290c5890a4113fe0f984228623021c18844bb85d60cda24dc1ed0845025e04b849b09751286250809689ab0ef457a44d38956149a257c4bb012d07ee2c78571086d019e02981a50066019a007c02f0115001608780bd034e07840024007851207ea002c053000a150c2708199001e001c586400580a612bc2698004899f15ac27f44c3899e135224ec013012e130c24e4b7981ae2dda081c05d02052dde02e8149020114362bb850c96eb062c0c7816703b112f625e809695eb025c19e8af509752dce5b1828e96e3014c05a808b00d22dbe25584b696db0d141d1839c96d70e8c48d41b380fa06ca5abc44516ad13f62c784fc96d311e411f4b678a52140425c4b65809603b25b1c57d0a092d863898b5f8cea03a43b8449f8a86127a5aec46f16b7121c2bd858f0b1913962b684e496b3017406b810296af113c2374b558b3614f62c7853c8afb15fc2be452d8b1e14b25a9c44b04020862247c459074e123a59cc201042d165e2cc85971671145e064851696a302842114b4f815a108a58ec04316392d360a38229020912ae2bb84aa820b01740824b4580ae069c5a24b4b8896085c59b846e968b00c403344b58b1212d2577c437090e2bbc2b74517810200fc04a44bf897e025a07ec5770a2d0016033800501f901b6020806c8983130404b44cf8aee133a260c4c109a203f2265c5870995137e04b8b45094d136626c84de8a27161c28944c38b1212f2250c4a109852d26064806c961b03f403384cb09b3161c25344c589b216242624563810e2c32250c199094213820c9c58f0ac5062e0c5801b0325048e0418122968f0c040394125810603740924b458b0e12ea5a1c09f050901ce02d80729683113c2468ae995d211b259fc06105420b5259ec01d00560622575c457094b12342cb84a50b17162c2434171889e2baa0b7c16f02e2110a59dc19714192ce62278b12966f15ec276c58f09d9126e24d852306712cd622e82cb06bd2cce232823308f52cc622d848e965f054414644f78b3213da589c47d091d15ce2cb859909d513be10c8487162613ba29dc573086d14be2bf852e89f7166429d44a3894613ec1114b2d8a5614de2cc85369657093c128820f03852c9e5938442965315fc2774b27804e00a41ec4b2582ea07b40e14b2388c20dc407d83608a930f042be857f0a912c860b4816704a52c7e135824e963b016c18280729637021c19382a906212c6604e80a1075d2c5e05080ad02ad0b4e03082d280df016c066806e89a315ac2684b15890e1554589c57f0b212c460b4816b08852c3e030832705a52c3619483109617118c1d64b0988f20e52583c331016127be4fa89c306b227ba582c13f075d2c0e18d833a9603033457fc05b00d92bf6066805b060201ba0afc09b014a056a0acc15f013a056257dc46308f52be6055815a95ef016c181807095eb161c29143b1827e055a1d6c3b1015a0eb2579c487051616342c7850295e3121c29d8aef8b32162a0e2c1ed03892bb6222846f07c615ec2a9c58f0aa52bae237848d15d315e4573c5990b2d11c6222845306ee11c2071c0e302412b96222845508e12b8e0b681e903412b8624083a3068a0e6a236c44508d9) (ReplayFast.packedGroup 6 0x29404d815d00b625940308999181a0b2c3144a0f80c2017c172899b140b171454e4a0180c2016c4cf82e515b9266e030805d05ca28840878a5492f30d041a5496987f606940c78a788bdf10042f7459183fe1642321c359140118ce52e81a9150518be1ff86328be3068c0d2897e8b872f5c10b454f948a153c30085c28bdb02a405283b48b87016c4ce85b1002a00842e181a5180229ea2e1c3fb0b85153e1fd862f184a08d4052809b02ba25e45128a4500b60054010818f0be21804321899d00be01740d285f30bda17a460983c513fa151c2a7810b09da141c10c828d03fa0954118464380ba016c320ca0512e2043c5174601880216ea2f8c0150042063c32086430be20dc42f9860102fa192a320c05f00ba016c4bb8a0d021e28da317cc25148a017c02e805b002a0084119862f0c8225dc50683fb031e297c54281a91805170e2d985b100be0054010818f0b8605f452f464380be017402d86428c83018402f805d002a00842dd83ff031e17c432085b10b66170c0be8a0106b22972320c0150042063c02f805d06e2184c2f986010c9603ec0be8a008be30054010818f00be017402d85bf0be217f4320817d0c8725a40898a008c5f30941198a0f1336190a2ddc5bb15b618fc1c3862e95b70dc41ba86308b7717042dd836d0b7d289605480a5183d283e522805b133a3094522805d144608cc60181a7156125e65228adf00ba25e4512499b8b8a0dc44c7c6130c9a065c2f945c58b6217142da497980c225e41ac8ada92bb018402e805b133e25741ac899a92f32914612805b0c7e25e4507899f131e188c2df80a50136016c0a8815d12cd263e02e805b12ba08cc2df860f0222263c1488966941f29146128979141e08cc3214a0f8c7e188c50785bf014a026c02e815102ba27fa507ca450c4618fc052809b02ba16fc0a8811314b125e602e805f00b62a844bc8a0f022616fa612ca4500b630844c58a45184201740308acb1586287417383591847100431746438c86183c0cb85f0984302a4052847b183f118c1da4c1b937a306c4a1805d00b630760848954983701744de805b12c126f660d810f022a26f260dc9c5021627e2314c62902a2193260cc01f002a03c260bc10b143130560878a489593017402d895d182a259a522ca45015202941da8ac8982b04244a5498f80ba016c4ae8221131d304e2f981510bd92ea6052809b02ad2b2623c8ac88a8b2ea42a24c118516141c2d14c0f8c6216ec0a88620981b18fc0a88622948b11e45224c0b82ae0a5a2e2c1970b89177e2d681510bbd30261358296980f17542d64bff80be017413d82090461291620080a50136018455f8bff02ba2914602c5c50b760b2c2df4bff80b6261c02f8a8f00ba28645ff8c03034e2a9a601c5b10be203ec2f54a63834e069453146338c1a065c3194a4580ba016c50c8987021e291259ac0150042063a2b6c45d0ada2cd2600c3fb031d2ffe02f805d04e208aa596c34117fa2cb45914bfd81d216825fdc30500e92fe600d81a097ef05040804bf585360b7c1684bed8ef60dbc3c84587866e161c293403f807e2fb25a3c045168d2fce05680a102b92fc6050809f092a108a5f7c2b108852fb6064807097d715bc2b084068a8315842a04be98ab213aa5f3c10104612f96387867101d21db22eac5cd01d21752020c04100e52f36219821a87c30f2c1f04429885210ac5e64be388ce09c424b439b874a0e6a5f0c3eb06310f9e0bd83e697bf10041c74437886e14cc1a54bdd84322f6e27a858508d9076e0408017010a00940c781da97b30f8c5ebc55709e12f560ff821897a70f2c1f14bd186860d325e7c34106d60d325e6c34d179708645e4c4f50a692f1e00b802503112f16040808503b52f0e2b0840897372e6c2044bc1810202140ec44a3894616725dec4f517792efe29d859c8a5f14bc2b44bbd8b0a11ba5ddc1e902da066a575c47d08262baa0bac17302ea110a56bc1650335004e02b81610025294603f8323095d293e52783b9077e2942527cad7077a293a5dcc45709192ede55e82eb158d2d5619782d68383059c0e045978b2e15e21cecb5507392ed611a847a97670e641854a1f85de0bac50f4bb189a60ce22c6c03d0b19130e0f781a0823f0344097811f098603fa5d7c09103b114165948504975b09945d5c20904992ea6573848a974f0f241f145a186820d941a640f58786152c2d040ef81ea00640774ba584aa123a0f5c1eb05052e8e225856e8a7f06ec129439f80f601fc1cf83430a7e14be297834c9743113c2364b9f8a1614925cec41f01612d8e5b1828c973715842b74b9984aa0a325cbc1bb04992e560b381c2972715f42b24b9196b611b25b6cb6d0a7e15f4236439f86860e7a5c3c081019602c2556c01903110bd615082f505a52aae5568aaf05da2aaa556c2e105ce2ab257bc04515ed0f5e253806a855b0f5c5c342ab855a0aac22144d982c2019c26c8198971f0c7c2574b8b805e0bac5c54b8d80322bfa5bec05d16f92e2e267806896e30a0c104825284d309a40584b0782962c1a5a0c32d05b12c1e0f98b0696630cb416b4599879e103a2cac2a10b270cb4169433f8a020cfa2c8c21709da140c145458f877e05522c6c34901d502560e480948b130a8416c4587895601aa2bfc2a105a515de0218afe8aeb0fac162456d8a72)) (q (ReplayFast.packedGroup 6 0x19e607486788c5f0df434b40f3865603ca1e0ca5d0af50d7e1a1839a86970d2c1af82dd0781184e1d588ee849703a433240f381e60c4415882af0936092c21e8493049d092e2218247092d06e61d28bda81e70c4401481210272050404e824b003a03cc15182b1055e27240dc831503ba2ba41fd83fd088601c424d8467046e0e3430989f311822374350838b0c5d184e4c686130c5e19ba4c6c98d13e2199c592cbb713112ba61888ad5803a063a4e4c1b906560c440148ad513922e2424d49c9849e10f44e44ad58492048409c82968b2f165c23645358a6a13d45ea4acd8586061c1f64ac58afa2d5a529c53b0ac9293e222844910ad29360f681c6949704e40584a458a3e15ec5ab46138c261a641b386aa946703a43374a2d86a628665e4821c93e727cc317866883d3054432f416d82da07a40e34a0188c6125a464c37906f60d94464469786f20d9434b49f38c261a9c1b7869c93e30df4317434d869a10d410c49e596b611ca4e4c497093526361b1898d07720efc5278349139926364c68ad5077629324d2c44f08aa20ea442c47d08fe22124c6c34913e60eec4e4469186f60df434845878182161a2e0c0c10b81260621f824e92d302ec046495981762e2a003c0c3000d15ae017856a82e311140b845bb863616ea05bc037016d037606e8bf692af096c2ae400f816a003a4aac14501c5102e2058b24865b0cc40f680b085eb0cb417a4945887a093231fc0e9179d18de0bd8415174d138e2a984e28c6b009c00c818e83e307c40cf416582ca0672319c331029612541d9462f937a2622309c9bd12aa26f408889608b830bbc5c0419982c2079c0cc418d82ce063219ac44f066916ee14e830a8b5318cc0d389568b4b16942d486e302fa1bd22d4c17902f61c3a2d2c6c50db205fc36345158376075214dc2e9007602ec18e829b0b4a2fd428a80fd0a16149c15d837d066d1696174803b01760dac1b882bb173e0cda2bac36b06e20ddc46e44c180ea01cc050801d05a5057e0af863706de18d20afc37b06d218fa033c1ff15dd008e02e802302be019c26082e705ca288a260c05d00b6256c171895880cf27c4033443b86860d2a19acae90915057e16d815f1612019a110c18907d9057e4a2815f021616b20f0c0210b8d057e4a2815f00460434566415f866a057c02d8965133a16a42e0415f80ce008c4a280d1066a016c4ce831d02be017c02d897700a20a444bf898d03c2031c11081330b4a130219ac05b128a04245d48964830710ec220823080cf251402d806703060cd4085810d13110cd60c1802300ba016c4aa82e71435060e4a2806700b6008c02e818312aa0b9460b418380460b6c2ec835d0c5d019e02d806700ba255401189e500ce016c011898700be01744c583350042194c2ba8613045609540c145758042194c02d898b00ba255402f8973044226040c1cbdb092a1952033c067017e008c1728aa680cf008c172806100be060c5228a8f00ce280453541838952060c2ba894500460b9425a8031062602344d84575928a008c172805d1432034402f8a8f094e00c416d8ac500fe0a7c009857514d5137609a835d01fd060e01182e105ca2aea011cba900450256148815e8047018459b8a3d128a2cdc2dd806101ca25a402f8a33168a12a426e84b50062294c02f80611466069c05f82db0136008c00a82eb149615d41628a2d07b605840468183012a269259bc5bb128a04542d64957834a29922d4c3bd0b5102de05b808c8b77251402d806100ba255c16d85bb13320e4c0108997166e2ea44b14b3782120ef42e049c781da271a4f2c35d0b7d25164f2894513e30b6c58449e789ea08724f2c9e51832279a4f2c9e500b60b9460c894293cb018460c89e493d7114c236494788de2cdc10c4945983201844a2894713da0bbc4f5494785ce0b944f8494580c2016c4a3894498030b945634bff85de2afa26cc1a509b12f6e2cb8b56970712bc5c14b3588ce2ffa56fcbdb16a5292e52582e514992b6e2158218959b0d642df494792920b8c4a34a83879610441f14a5d89da0872522cabf146f0b8455d4575804600542ba4a0187d62cd22d4c5a905de0b6c01080a9014a0e4c1d78a0092d3018402e89fb0216271a2f6c44f091516a601085a9070a0db432245a980c20cd402d896913310cd616e82e505c60b6c02d83350c5e2652250c29f06150cd616d8021071a008c00a82db058a0fac17282e306660cd402d8a0112e217b424a805f00b625dc0b0805d12b601444c681330442079c4bf81a30b521282512c57b141f13b410b499b82fa2ce24b4c2db0c5f00841c94629814a026c0ae85b08c03153c4c245478a5a151c1e145ef806a01a415e850b09510f9e20a83e68b63017402d8c1a80432f7c010454f85ca0bac55c402187f6153c2d8860100be0054010818f0bde297c0d48a848bdf06942f5c1a714cd153e2a785ee8b8b03a41a945b18a9e1804052809b00b616c40ae89650802303a2d8c05d00b6256c5998c031666017c02d8977002a008431785ea8a9f016c300854f00be017400a8021140230842d88b330b8a256c4bb8c0307f617ae0c78971034625fa2e2cb3300c2017c02e82e5141e288454e82910b8a2b3403282210bd516c6052809b00c2017c00a802102ba18a4172899b153a25a42d8462985b6018402d8999180a) (ReplayFast.packedGroup 6 0x1ad604f8b508d6311144f84379901e0de2353c6b10d4d1ace106802c8d6306a40d189728d57195432483a30c8d1a565cc86b307561aaa317c62f0d291aa635a83a30d611a9e5408a6312f50a9610982a481b7013407840d981b2036c221454781d2151a234c4690885040611f8100855f11bc5ab82ae8d4b29142f642698926110a133c26704d11a7634e836907061aa234fc6a506d20e0c357469d8d3e0ddc469437986f21a9a343c37f07161a72342c68506d20e0c343468590260ddc34246a591ae0ddc352480f901e0dfc1b48810901f204c1b9880e918b0ae41f04215842a0d42353c8d90d4e0dd4462487982fe21e25f3c09f013a0a0a5eec2b315e50e7622c83ab068a0e74245459186861642423c84707c5165e227859697a7054407d89f8979f01944b54b6d86de2db25e6cb67066d2f260a88965021627f25b8ca0116e20eba40bc17f102d03d607a8b12902f205c4034bc38216285a2a2c54507852e661d283a70d512e4e1e58408972305f45c843e188fe0f8233ec17b0cf92e465ed8bd717a5170e2e18bd2965f15bc1e58bc28a0b2cbc10cc50504312e260cb83f296e30cc4500432986520eba575c32b179e0c4246ec1511731231e15582d8917f111c5c4469591ba22fc1b886948d332bac463836b0d312db62298b6c95d70d9c1c086aa91bb0db41c3869c844f089c12641eb84a607ac12748cd804e00ac1a348c98a3e166c24548a984d62baa1a6c38306991aee23f88a886f30de41be838111991a6e0fb828a86f31aec34d83790d4d2196579824c84ef219446482770d4e15d446c486591ba30344324b2b874e2cb246ec8d511ba0dcc4604865919a0d9c479422b889e115422888a682030404115485b90b621c41d1886490b70e9c1d2885a96530e241b7868c93cb11144f24b1f810602141284b1586622c12579c20f042200b2575c251010a2baa277c44b09dd2bc658f8ac495db120423f891095d709ac59581ed04a1102e126840b08852b161358496941f113c5ee4957982212324a2c26504122f9a495c179042d244e1d585ec91cf03945ee48e3874e237e1b7833491772c440c448a988fa1204489489d841209ec127488f841209ec126487f82f22f6a2a3c3650a8d21e65ab886d95da15ec2198a0e908f10ac2e143c1878211ca41bc79d082a1be2415c3a511cd20565948bcc90070e9460147d9874a255a3e2c17f02fa1ee227dc3ab074a23ca203c1ff17b90d7e2228b908563113c157c4510f4d09de1c283890ccd088620884130de903ce10482770499019e033877101e6088427d835f01e6101c033832b06220abc15887c508960c244018a0104aa112c23f8b5b117620543ec841303ee2bca401cb5b11c622ec46f888f102a096c57547c58412119422144fb89f60cac1888029084602ac13381ed0242094234bc4130a3d101e607835f00ce03cc20345498a922e822c8c34511b10d7e3838067981e25141af84fb175211240338a0104aa03cc34b874f0df21ca42d286dd03ee164234bc7c5108d019e1af8ba9128a03cc40184490f3a1a5c49588a9122220ac1e4845f09020d0c20a80668d2f0d7c4a280f30d2e114422988fa8d2f1a5c3ce4825882a147a34bcba906121a5c3c5891d104a2b1444e480390da21e4401888310fe20dc562c481082a2fd227dc0f309f526361a088ea928b303c18480f308922d6c5f544fb84d62514195841f16e20c421f0cb1507c10d7e60784fb061203cc3d5847d08921e543c586f90f3a0d7c20a8af08a8313d45c944fb81e60884184898d082215045e483cb082211242d28c0507c6154427d8ac49793112460b45418e1a1c5c38585411791263623f84490f221e843c3898d0de92b163788ac50f0d305e3d08ac50df9304e02782c4981f03cc1104c0388ae122a5f7c3ab11d92f2e0bd8aec972710ac10b434d81d20d325b8c02b038513ee27d835e931b104c4c64ac582fe2e2240cc121103108861108ac490332dc4128435397960d4a40bc17d0f7514e61d3848a880f0c2429c88151032205c20883cb17de2e4c2034beb88fe112437a879b08262faa499c1ff08be12623e2c80310f210540c587c502f607dc4998af28b430dec43945398eda104c0bf83cb07c6300c3b7434b8a9614e4299845906820e9c1a545358a6a1682606c36906fe231a5e4cbc90e2130161e5841107c61e4c601c5510ab22f225fbc0e90ccd28965128ae497eb117c2238b5c97d70f345f54bef88a211ba5edc1ff042d2f3e1578bee93cf279c2434221805600741104bc9879a101a151c20904ca093a110c2b105460882214c17d0fed0d36214834c976f05f45d34b1f887a2c7a5d4c27b173f119c24b4ae988962e422a3c3a70a8e168248ccae9123103ce0798b8b862a07625b8c12116e125164a28496971311fc1e5841116e72c541f14a2583fe28925adc47f079610445f5488996a608640ff888891cf0e9c4734621804618825a2c1ff04352cde5b9846c95d30d9447b445b88b6096c2464ae18052007407849f188fe0f3422881fb13e103ce0798adb949a00ac562c32b06212916562859c8ae715cc246422d81ba08b21a6c46d0af613b4296834c93e711f452249f18af611ba4e4c51f0ad215ec5948adb08dd1a5e3d4837b08da15ec29e8696931b2bc41af45418a820d7a477c4eb042d1a5e3c58ae10efd))) (q (q (ReplayFast.packedGroup 6 0x78605480a5076a18f4052809b052a16fa0afc15f0bb102fe30781ff0c4602fc282415f8be6057c3028607074e00820afcc1902be17cc030805f00ba112c147846103fe03ec0f08021074e18ec1a080e917fa24bc4df89bb0a5612641f7865683c3057c14780fb015202941da85f300ba18740f08a1c851f30640af80f1015202941da85f301360a3c30e829582ae01745648295139a043c4e14295821604544ff428f8be600842fb828f08f218a2147c0a5013608cc32541e1843e08ea0ccc4590946123a0afc28f0be503c605480a5076a004c2f9805d00b63064078815f03320784147c5c70c6200820f0c37112c1066623d864482bf017402d815f0b7e0e244b0415f80ba016c1b789610c622b2a078c5f301e206640af81e104730e9c19a41e182be3064052809b00ba016c2df81571319057e0af81998be603c40cc8239074e0dc40f0419981e2306405480a5076a066411cc6450046308a0ccc5f300c201741d3802112ba289c4f7810b0b8d03c660c86070c8e17cc052809b00ba016c2e48371131a0574078865913d615ec2968bfd0c7503c632385f3004208cc14785f6814f0d5c1aa83bb13f5025e030805d143a2b2c1ac8ac280271934009815f00260664322405186e2171a009c2950026014404b8021014e03c423386170be6029404d805d047103c614a8013012e02a405283b5004201442f9809b0b8e05740a8823f1491029e00980970042191204bc295002601442f980a7014a025c322846308ca0a0c2fb864704b603c423a8ab681e3118c14a85f3014a026c00f801508ee03c40ae85b10c6108e62e3815d04722f4a04bc0970026178a166c06100ba2b041ae8a1a812f0a54009809700a10a3e1d3865700be017431385f4812f11942f983a708c61864052809b00ba0574318815101f627e423b89fc80a317cc315802108c618b41d3862280270a540288623052a01442dc85fb002617cc235844d074e18b4233860b047207fc473862880a3177c009844d0be611b42c28507051e160c2a583c7018e014414681e3026e0c7c2d38023012d04062c285070b06152c0a983c501f3031c14740bf8c46096c3074013852a16b40098489013602940ae846b0152017402d83b5017e08e450e8c15131502fe00980a5052a11ac02f801f0b2e0954080401388d60a5400980bf047203e431485be81f3004c05f844d01ca17f4203860e817f119c3234013852a026c052815d0be61134054806100be017402d836108ce195c31683b50c0e16ac2e48151004627fc51c8a5712ce2cdc07c82cd0216069c05f801307810d8614a809b014a05742d6846b0472007c00a80ed0b610a5622685f309160fdc21a82950ba217a432386490b920d142388b6d0af615e42c1811d09da14dc2a58b2306c20f0c30c810905462d4c30f45e98ba210d419a848a8ba3057c2454295891617cc0af843509261134233846d0b06152c23583c3029a08ec14a449f82422bc221ac3f70be6122c31e843506de0e242df443588ce1134236857b09da17446038bd487ef17f42f98435093e122c1b7844d08da16042bc855f09ee0fdc31c84670bf2180c226822508660fca1fbc44d0c06119c2fc835d0bd20dbc23685810abe0fda21ac49f08ce17e42fe806100be017431c8435141603ec2d944358be6122c24f863908ce17e42fe836f089a11b42bc84f70c7e10d41ad82248c7f17f4226848b0be60dbc24f84670bf211b42bc8537164616ca31cc4670bf2180c2f4c1970bd1127e2f985fd0c0e0e9c46f848b8be6122c30285fd0042118c1d386068917193424584670c2e191424f863900ba007c00a85c701e20e4407d80e91381122e2f9864d0cb2187431c86450916166c296863f0b8d122e226848a8c9b0084231863c8c97055c2d8463d8be61aac1d383a50c7918c62e483a70b7d17d659d85f48c4f018402f83a706ba0d5c32b85f5032e2a7230ec659074e19122fbc60f074e18621ebc48304021262009c03300260f5a2f9c5f30bee194c01184010c6117de011863107fa192c2fb864d08a22984237857b0b02157c31383c90c3a263c1f9461d8326194420c865502e2095412c861d14c708245cb4a61814a026c530865502e209546054a618bee1934011863107fa192c1e48451014a026c20c86510326156c1f9898f04e2302a0c9c4110aa6064c5d389bd935e05dc0d781d48bef1934011863107fa192c1e484510bee10545e5449f82be066631c83650ca505860b0849f033126be2088b929357103456d41cf88fa073a4d3c2eb006a01a2412c4471049220e5b1846e84eb10745ce427384ea09cc05842198432220a4b0c9e91312042c50d483d84b220f24a1c09f15f107ae09e81ea8ae709642b98b38916b26f44b08c1d1285203e0d8880f17d210220e7c481090622d20a5c14b049d072e0e58aa3135e073c53341cb934e072c0e889aa934f269c0e68a60936f29f44db81d11565293e0228072948b07dc0d64969807625a24f8c027155926364b289cb1292043c4e0497b81a203fa4b2c90912b604544fe49098212042c4b246b38d662012475c4fb11d60e9c48448db888210fc5ee48d78896293a469c1ef0335220e12c828c8b2316444c688da902700c4034481182f22f3a353c6a712d6298c52d480f82f22ce23eec7dd08761fa2359c8410362220a105c20b0d65) (ReplayFast.packedGroup 6 0x18b65f7891a8c570e941d188ca8c5309ac12644bf902e1f240bd817d100d01f603e81df097d189e1b68345074615b2311c7510f2e054433b46218902120c41f428f888e0a3a30fc1450245187622289c88c3703345bd461994da2aa40d18a908c2f1e641bd87748c231e1c0be86d48c1f0f3412b460d822224e21f0c3e10ee90a2e14586768c1708042e1c17d0b8518260f381e514fd181e30387948a731d040a8875a894323ac48a434b86ce0d2a04dc0c50135116622c8538814f1194053414186421282083c0b5020d04960a08124886f112421b45c38822170a300c10d121104be222844b10dd035609780d48b9b07b42068b948a0b173428282e705c60b7c4c945cd8b9a180417682e9132d180656782ef132117362e68ad08873180455f42ab887210fc15541ef83de067a303c67502a21d3a302c451082a0d7a301cb7503b908b6233889d041209ec11645fd888a27ca2fdc3c904ad17362e68ad88bf3111c22488c286e70dcc34345f78c5e1a6446086a106ea235210dc2010435043e5188a09021e25ca297c4490a5d17d622a85f3888a2d722f6c17d06ad07ee241820703f50856296844b042a07ea076c03b057603b40464357889615bc243855709ea0d5a1f1c41502fe154c276835786ae0f8a2f4c3851741179e1b789ea855b0ab42074155825205522f2c0e90e85152620888c486670e1419983a90a9116362288b4a809b013457082c486230c4418c44c5822e02a4262858c8bc70c8c5d945df893613fc12642ab85560b522a2c3a50a89176647589228aeb05f42ba821c8bab010c0394051882201422bacbd707c90df62ba82cd0aea23cc2ba837d11b1174e47483a7120d17460a283288b9b141417589988b93119411644c7898e03aa2e3c1bb081d16fe18f8137095d16f60628b8e8b730b6c587406b806a0bac03545b785ca01aa2dac16f033516ce1e783ec8a230a8428845b1825a29422d6c495076d16ae05082d289ab04b426a45a786360cda2cbc0bd023601a20bac175038d163e18d829d0619135618f84d48ac304ac0f184ae80df0064037406b818201aa29bc0c7067914d617c80768a230bdc16a45058a0a26541728ad28a0b0b74170899c88ef11fc23b44f98cd219bc1bd867689b32b9445044a38226046408d89b88917197437680e90dc511de24084831165026e18e809a88e30ce42928521061910d618d8bb0884f2ec40344407865e0b621fccb6706710fde129814304990fbe339876f01d21c421f0c6790e2d0f1632d86d702a21b32030c2c5005601821e1c01b00560b121e0c44716b508661008218877700ac0148212876b10445c84087810a021c2cc4389863a0ce21b0c455177a2f6a1adc17d0dbd0d5e2198216812f105404b432783762eb2166c3830ecd0a9604881dc826704cc4bd42958182269a147c41107c10a2e3b980e90e29098e34a86a90d79095e22f8b88848b04fc09c8af0848309ac149409782fe025a11cc96f05ce29da112c0cd02ad052e0a2814a8447113c20a887883c30e942f641d784c2081c12241b384e6125a0c8c7f10f8e05fc3dc416382f205ec43d415f82be20d40bc880882bf05f40bd87f882bb010c45d40d581aa03fa083c02f00d104060a4810481e300ac01482a481db144425c40df8f2619cc0a8874c817f1d943ad83a50eb102a6062858e8047008c0cf80df0156041a053c19f01560412052c32705520b6204dc2e31701025e04b8427108d025e436846e812b0c6c19c4061809e064202fcbbf16250176120816304c606ca02dc3cb0aae15844de83e280a3111c597402382de0672010c0850102075c2f3401f86420a7c168401586920aea009c3f904720892002c5d9017e004c2f9806100ba001400a801f00422bec1d08497012a029c04a8021043e17cc030805f012e0ef401180fb06ba2812011c05d1445007e2f98023003e001407d85ac80470dbc028401f802a001410f805d0476286a00ac005017e0e442e6801501f6004c01083a1092e095423081ff044613e427685d517a900562f985bd0b66301c29a4005800a029405483ae800b02fc2f98005074600545f18610802b16b42f9801502a2174a00ac005013602940ae85ad00c2016c00f801500460d744b1810b138d008e002809b014a057405f85ad004601745b489f8804717cc1b880a5013603b401185f917c617ec0ae8151012d03b600980ed158a2f8c30440ed8be60dc4052809b00ba016c00f801502ba03b44c6409780c2017408040238be60dc41668013014a026c030805d00b6008c04b815d12ca03c43158151020327f41ae8a5481e3114c56f409780ba016c5f184970c2e0a44229896515bd008e0118a0104aa025c0788b3308021832078c4010c41025e10085f3014a026c02e805b050e14140ae8bc8800b02fc2f980a50136008404b85c70b6616d41b789eb17c62cd42bd858502ba16e42db84ed0a0e040459c839100be01744ae8aa1144e296400284d904ae0a2a04bc0bf002617cc052809b00ba0dc4078809712ba289c0878a5902ba0a4424b40f180420e4205fc0f102be078405f423986b612620f0c3630be608e42f240bf82be03c41b180130bfa078407280bf0c8e113c052805f003e2e8456f857b0c3613b44a28bd50c1d02fe32385f306c6017c02e86230b7e283c5d080bf03fa1614118850711b9)) (q (ReplayFast.packedGroup 6 0x15ec30b84470e7e1dd439681fb0f1d0f761ee85a18e26075c20c871687bb0f740eb84190dfa10640eb817f0e5a07fc2c687a689fb025c40641d796ae075c46d805b0b0110c60be86dc83af075c394871316ae15ec276843087bb025c37c426783762e5c31d8baf04cd075e5ab857b08fa111c28f88db16ae15ec27e84ed07ba16841b0834d02ee075428a81af03ae1b2a2d0c72116ae15e457381e10e450f765ab857915ce16042af88310f8216840f083dd10a1168641585fb0b410f765ab857b0a5a15e457385810abe078421d88730f860f7412b47c190d617ec3e048319066078441848db96ae15ec23e84470a3e0f6c20a86e50dc616941b04861874e1dda3f4c02902410e6e23e84810fd10c26184839a8c3b1efc3ff863710c10f562fe83e10c3a1094217894682e705cc526430f87aa0c3a313c4810c4d135606284d48cbb112c32e41b584d606d414b8245083a1a1a46cc23b0525235658c80048d570824355408b8176022a06dc6ab044e08b206cc0d901b5232e1388292919326942f946ab8d56093a113cbbb044d23161a086d291870dfc21d4021810217ac010416f919a05ba010c1cb004122965a483189133024413a48358b5225d40d1897c819f033c13a45598ab22a0a3edc3f7024106c60d885608ecf279441a85f28ce71f6c3b383450ed10f2e0bd889083270f2c0c986728fdb0a9c082813b052d1f9648c88e08fb70d0c1a0877688c3118444c845d1149118622f846111f90d96480892106ca23921b7c36f0fda1f941b287da9173120c23f88b88b6f040424b4033806616da41ac45108aa20d2141c24d07ee0a0a460c0af03412196432893691671dec165879a91430dd456042b388820aca2ecc47d1191174e2e985d89123111c5b9440f96d62432187c30f081d174e2e9890f074623fa2ecc5d3123d128647585d909420e8c481486590ca26d243cc93d034624fa43bca23143e256a436c97f15620b94557410b944e042c4fa486787a60fb2432c2ef05ca26ca349c69310c918fe31f89728be30eb42f841139522044c50447bb953a2a6416e8a9e8f6f1ee43db87b311c61eea432cac11802262231fca8b05ca2a3a2f8c0bf1595130e26182968bd718fc2f885eb12e118fe542863f14bd21764b88a7b05ca29e2325c85d034e192a42ec9df0216283242dca6905ca29aa030c3eb00c11af655581a715320b8454e4653813e02ac0ab454f8a9e0bac1728a948a9f194c54d44398872153c51b89868d271a4c4c382e313091a4e1738bfe856710fc159454f8a9e0b744c14549888e152233fc87f0db907ee29681fa88630d3436e435188620d422f2c03f12e513e620989e487eb0f341fa4377807e07721b4c66906d219aa166c3fd04ed08f6166846b09f208f2166c23d06ee0b322a9c18507d908f611e8729047a1154236857b09da1c4c5af8bd4869b05f45ed423d847a198411e86ff047a0d3438e423d8aa608f22b1c56300cd092e12585e50d250fd616583f4872b067400d8072847b056422a846d0b02157c235823d01de0e544f48a4707de183c1e2455387fa154a322c3fd0725154e22a846d0af613b42a98be517aa1c3a2a9c55308d608f435e815903d219122a9c74b08aa11b42bd84ed0aa62a0c381817d17aa179433f46bd882211fc22a8ae88cab2fdc38245c986821ac22dec2790d790f5e22583d68287050c32a456188fe2e6a119c2330b91058602b816080bf11f402f405188fe0142061c0c30ac1079609685bc80bb079402e46a1963e1a82427c6070822211e3a5867102a21e420f4c1e90e1920ae59487c28c5b20ac31641478292051c24b483788aa114444f47cd87a20c42309c4510f99174e2e983a50c2516862d08854906b226c1bd88908443088441b481788fe104c2b447cd88a6115444b47c984e613fa205c14508151a8e3e68a250f910e2e1c5837f0d4514760a4823086df14741b74809931227a408a8a468d1b2eec56b81d48c5b18b4482436f8faa0dbc3eb463983aa18e40ec468b8d1a1a2c1bb884e8d1b0da41c1868c8f330cc45f144a588fa1292137c26f01611d4613386a08e9b04f45a1815683f70d0c0fd405b8822016a0ccc0fb03311af61048145049d1aae06e82308ab315442ac89ae8d532c5424b440b92aa0484108840a865b17e43ae84190cde195c2b4854d0e0a1b3c0be8ba70ebd0016002832c8c5f001431742ad800a0ab20d9c00503651a86002886484e700141394275800a09d234cc00511b5099e0028266841700141054695800a2bca343c005170d19d60028b0681630014058402d800a00b2339c55b04ad19be20887608cbb05f41e481ff126623ba0fdc1fb07ba10ea32cc37b13c9195e32b847d0ec9195e20c847f0ec1195612481228ca70b8454b452f868214ba328ca7d133e0694550464d93ae25040d289d08c972f0c4f14649834a281a323c31d05a119161c88a468c7f06a44bb42f187920bc21d5c7850ef20eac3cc462f8106292a063c85b0c5e219a05cc0b91362031c4d640b9817202ec553463d813201c22d5c2a105f216aa2d8c3bd0b61022e18d833716ce022a1bec37d09f114761b4837b0fbd036e5b280db07d90bc62ab851d0abe0f9417881a507e918ee19585c68c73011c0c7463183760762196c085065904c603d81308b630c6c06285b10a8518be43b83ab10b9) (ReplayFast.packedGroup 6 0x27c0508687135203344b9831f0ae20a7c006800f096e12cc07e8509003e0e8c185400d951e15c4059809f039207440e68a5b14fe2e54202847080032a3c549831f0ae200045458055135201ac51880cd12e62a040178079151a003404581f50b0d01e60668973005e2a04547831f0ae202cc19b85870a4a1a9c25a800f039207342c4406b80f20164547857109aa2a3c18f85711502078c0ef8a8714fe043c293852501fa148425a806b151a0a7c00f85e306ba28a45048249024901ae059809f081a00e452d8b950392023a031c063029a15c404e84ab089101560008a8b152601ac546829f019628c454080c912e601645478a930ae204c402a8a8882630c7c01a84bb0b0e149c29285b10352143429081df057a15642c74055951a01fc0658a3115020164547857100aa05cc53f40558092032454780550066074c06ec3eb031900ce4b986a70066296a035c06b00ab12c4280805480d72a3c18f8571016601ac19e40558ae22a3c18f805480d7032c51880c912e60164547831f0ae202cc29180dd1502077c53f80c912e62a3c04883130b9a2a24353806a80032a4c0008131151a2a040ef8a7f081a2c6a098ca8f063e043c292852115022a3c0f181df150e29fc0988511151104c62dd8399028628a2087c571151e0156059833680032a3c549831f000226a406480cb150201544b9805314622a3c18f85710166148c06ec13502620374087413580a6149c29184ab03ca000c03440558ae214dc5474001951e2a4c18f8571016601e40008a0900aa04d457a4001951e2a4c18f80b3000228c4066897300a6150c09880dd81ba28a2006c973005e014c5408079151e0c7c2b880b3013e022c19b85870392073429186a714fe04c42df81c114520924543400180f22a3c549831f0ae2027c2a1850903ca00040068a81014a2a34045830d039207440e6840514b62e5453f45438ae22a3c05985428ae32a3c05082db0ae22a4417482e3151215fc54545718ae20b6c5aa45718c7e2a2c5408059151e0c740668a31019226a403c86050966030c54385710c6718cc5494571950203244d48a8f019a28c430284b90a020c7405985708c7310345f8460580722c7452d45c1839a296c2c4c5cd14fd14ce06b8a088947043c08a8b7913b11126083810f022a106e06b89d8879f148c2e043b3967a27c41a3439b8caa1d521a8c53306a105ce0ef84d482db05b420f81730f322f8c52681c5046205240b382970d0e0772193c0e914590b665f281b905150a8e5aa85048467128c2f541bf85b6130459f82d50052040c43b41bd888e11220c8cbad081a2eb40df8209049a0c9c0c48419037a0a8c13282330322099420d8bad037a0a8c31782968323037420d809d076e048414b80290d0e033416c83190806062c17f83b306fa17ac0c8839b0f6e174c30284a087670c3c0c88bed06de128c47b41918bd626dc3db418988322eb40de81bf04120c9c151826504660f3c0c8824d08360ff414b81390c5e1a1c066818907da16241d982cd0c8a17ac3db89b7017e08e443281d110d906260c48541809e0c620c8c40d1759058e0c8854102c61f1440245418fe2058c4134487890e15042f9454782a2151a133c413101d089e10482270d55083e12a8a6282d706ec0ea863902d6083c133423990ba08e417782e312d9005e00b863c8c5b033457b45c78376206229fc83d1085061e0c381850059103e280838886070c0c527430f881e18b447c42838a7e10fc2e34269879e06ec566830f0d421a540f9853f07ee0a0c07182688c87112c4f3460d8af22b9c0f044bb863612ea1c4c2dd0711180601a8069052a02f451a45f5919a2c42207c62d081d16a608181050032027457f44a38bea128c2d481a3106a0d644a845a992da0d644a744a38b5206a40d3864285372634251829b0c02045c4a6429b8946183449d41118222284c50a89a105362842318ca7d1566068c5504111822218c231dc36b06e21f5a2fac5f506b2280c32489528c6328fc4d18a3b053628f20f5c1eb049d0a0604f809d05022dc230bcb4903b917d641a8a64841b0834593432595160c945494423881a108a2d0c255052509365dd88d30499154e1d288608a2b061c04981dc87a70f4c2a940f586da03d2161c19b119a16d2105c2bf0586082a224c4490896214a10ac415042913f60be88be845708ac33d817d0d0508ce104826504660a8a22ac799075e2f8a1eec41507b9113e34381d887bb05fc44843cb90ea1a4442b421588fa0852115c17f0cf908560bf84470ad2205444841d780562b520e7c415079506e60eb823d0832075c0dc823d039e08ac237857915ce0f7410a872d06c205dc28a421583ae08ac237857915ce113c10a857915ce078422d8720842b17f423e846f0af61c8c3c287930ed60d841e4834307be0852227c74703c21d221eec1d70e2e1c0c1ee86ff0fb21c2a1eec45b10650a0e0dd8282837306e40eb8223883208f20dcc44f07ba075c11186e50dd21bcc378825b0371088e23e841504462322227c44f08aa13f44d243dd88de15ec37e8097104a120443841fb88d6100a0dac1d5036a07720ebc1d703f6075c208847f0e46196438e41fb882211fc2fa41d787ba16840eb872908620d820ebc4191782073c0dd8631061e2ebc049841b0ea1073e0e781d70e5a11542fa81d708de)))) (q (q (q (ReplayFast.packedGroup 6 0x48430f801900521a82019c0ef13b2000c121811e805f0cc424a84fe801f2a2c50480ef13b2034400184dd01aa04cc5498a29150e0004007401581de276406880030002146426884dd01aa04cc5498a29150e003e0418674801725cc31f80ef13b200c40068a8d15160c840018a8f0182109a004c02f151200540058b3f002a00244d48a8b001e00fc31f400f801a2a3414f84ab01fa2a3c06280ef13b2000c323800f102625ca005c00b151e0ef4062800d151a149c581402f802a00244d4800b151e0ef40068a8d000601f42f2401580162a3c1de80c5001a2a3419180ef13b2000c16d802f151600cc544803d053a01f419b89730a4e0bf42868015152100ce01782f7151500be16d80091352002c54783bd018a0034546829f00662a2417f8a9106aa191c07e802e80670034546829f00162a3c1de80c50646000c03e833712e6149c00780fd0c8d00be293803a801f002c1aa835d001e2a42005c00d151a002c18d8a8e801700bc54980330c662a1c095802f15222a4c0068a8d00fe03bc4ec8001001625cc01880bd0b2e014c256860909b6001404583bf151d002e07789d9152600043198a87006e002c0358609000a051451480d302922824095802f1522000c54783bf098a012454480791515002e0178a91152603bc4ec800b00b22a2c03c8a890692018a035c633150e00bc548812b001a2a3403f84af09ae000c0548a8e80a7014c035403380662a3a035c4df0b2d018e0068a8d053a03bc4ec803d00060aec28784c901d500de0628a8e80672a4416d82e905c62a242ca8a8a805f2a4c0178033006e0024031863e800f001c06184e880c700fc4d4403795262a3c0178a8b000603bc4ec803712e600c405e8069096214040068a8d06420ce201bc0370066000403b4037801a2a340178a8b053e00cc54480370a4a2a3c0628094806f142c07789d9007a00da01cc50b006f0af41ed832d075900ce17f8a89005e2a2c0018a8f018a0c144b9806b052900be0068a8d00060bd45448a8f018a0e3c16d82fd12e610d414a400f801e2822006ca8f001a0294545400d80060034544801112e60a542588501018200341c48a8880230024017400d862626a4004ca8f017603bc4ec803700060034548800915120ba41a4896901da12dc00884c6801300345488a8f017603bc4ec803700660a840318a8d0636023400484b905b6140401c833a80c700cc2dc800100f603bc4ec80370006018a019c00d15222a3c07789d9006e2a2c1718032801b003454780bb01de276401b8089011e2a2c17e8b0f151a0c6c04684b90a020cec0588afd05ea28c41de8a9281630bf404dcb0f0631023e54780ef13b200dc18e808f15120b74004408f801a00041808076801b03bc4ec8037000625cc0318a8f000625cc4ac800d1511022e0018149027e28240aa8a3080fb0a5426984ba80f714d44b9403b862600ea024c12902aa0d6402484d680f30be42ca406d8d160f2a031c107016a133a030c3310161012628984cb05a2004407f403b8b4e2a3201cc3b90b262a4a01ac13f0449000e0018a310002055c0018a31027a0a4c0ac4033863a0022006c5110c7d002605d83f90119000e000800912e6000c504810909ce2762001c00912e6000400689d9022e000c548400f8002000e5c68b4715122ddc549800f05b60bf45478325018a0ef4001802f969226a2007c00100e900360048973000201b2004c11501de2762001cbcd12d10006547802f15160c7400789a9001a2a440048973019628c454080010ae200cc2cb8003006a16b4543403580a6030c1e74033951e01ec017c02f151200041508b40805f0034548800912e6003c4d480cb1462046c54783bf000215c401a86010962140425d8a8d05522d02007c00912e60034548809d005e003c544809f150200244b98571151e041c2b584a7039207440e6850914b629fc5ca8405081a163c546400f950200244b98571001e15ac0e481d1039a296c53f804f01b900be08981190835003e0048973001a2a44089811913b2027406b4009819226a454780091512003454880cd14620efc2b880b312d20cfc25c4009801216ac5454009951e0c740668a31019226a40068a910ae2027404d85270a4a03f425a80b713b2003c00482d106b214ca007c0c900c226a2006ca8f0166003454580491352003c544803b0712149425a8060801f2a0402489a9151e0034545831d0ae202cc0078a5b07f200e2007c00f060200042b883b707d60cb2007c04913522a3c0068a8b000225cc017803314622a3c18e857101660fe4050809f1502003c0e481cd14fe05640e0824109c100ce5408a5b00662dbc01c402f935225cc0178063096e0186059808c809300345458001151e03240658079006a2a24024807d00660bfc048806080fb2a3c006807b95160c742b880b3176100d60648973151615c4059803500d2129c25884ab0a022a3c0658a3115020c7402c85710166025454685d1145201ec09380c300fa2a1c31c8a7e80f328c4251897280d7103c258400d801a000202ac0951519003617d8b3080032a3c0508a9300020ee4548800d045e2a2a006ca93001a2a3404e809f01422a3c1de8a310d0e26a45408055039207442e04055813a027c0508a8f077a28c434389a9019a25cc18f857101660fe4007400d951e0ef45188a81013a) (ReplayFast.packedGroup 6 0x40c0828a01004e27c405580c703421942007c0031666003c00887ed003f03bc011865f0e1a0dc4599829b0106031c08580cc80231004008400f81de000c32f8b3302022c641d880490535000e200800301de029c0118b330bee003c00f89d300820fbc1cd82cb032e29e407a8a5e803f05e424589e30352068c4a4839513bd003e1fd818a80070fec001802f08ea17d420080ef001e075c609818f008e026c00f40cd875a267c4a4895b04c603ec020401f80462ccc31a810303ae304c2fb80a702ca007c1d680fd0067199c1cd864b1291007e282832c801f2d242ea83ff0085000e30b8bc501de2ccc0018101075a2c2c58c83b1001e029c011829704660cbc139400f82de130a001cb3300060ffc2fb800f0bd6029a001c0a700462ccc066801f08c600cc56281f10842000c119401f814e2ccc07b80d302fa0c3c0f8801e81ef2f9402083e108fa19cc32e83ee819b029c59981f1019a0352069c02313aa274c131836b06e21daa066cbe500820ed45b040a7805e196c0118b3301de02f431d86c90d8e1b5c36880fb165a2cac4e083a10dc22d34500405381f603dc0298641145e139c084818b1382274c07d80528047008c369409594f229d416e8a7a8047100401140418cc21c7407486fe804719ac3ab877d16660194011871f032e01045278075098216a404f80cd033e1eec08b810d13ed01060728b33008206740cf802702060252020c977022e04344af8b8512a1008e3ab877d005e2ccc02080ef00ca25241c38475112a065c49f819f00460256329829a80831d5c527803f00ea01042ea84c10b52027c066819f01a602540cb81a3112a0e1c4e9409593ba277c17489da80932d242bb81dc808707740218b74805f012404a83fb005e217c1e487bf166620bc2ff8afb014e18742a8852904ad029e07f808f83261c4a017c401012a01240478b33005e1ef436781070cbd00be59980a7012a0124599802f0dfd041e07d82cb06ea06fc5108b5913d9025620085f7080202540478afb0be227a40208b2481ff0a4c14c816b0e9902561fd80ff08021d7459f8b3315f60254024810705260a640ed813d0e9a055c0b586b4820f062c08386ad0fc2204440e410783160b2c450800514d103fe02483c9056a023c2ba8401012a1b3c59f869281eb0b5416b802b118101261fd847b0e22023c57d8b3301ea07240c580ff114e249402481ff082a24d427740ff88fa03fc44d891703fe105427740ff8392062c10a88f50fde0e9c0bc8b0b14dd03d623d844d15f603fc3f587f50fc60e9c200829905261b3c0a6825501e903fe388808f15f62ccc07f8615112e229c44f889b101605f4087888b02d6228c54181070aa1043e10d84eb020f2b9c2d0848e81ff1c44047847b089a2bec07f817d14ba2d142cd84f10aae2a0c083864f123e208c48e816b0e6e098424641078e2203fc0be808f168a13c42ab8a8314ba166c57d8107021e0dc4361871101fe05f40478a5d0b362d14278855715061164087c47b087a2bec47f881f11f6043c2e9855c821f09541308b971159041e5368635011e2d944f440ff88f62bec48b88f5124a0e9c07f8b0b159503fe47a891706da10043ae408f811e0fba04ac62d0531023e04a808f166607c400081970da1029e0f78292812b023c23d80ff012a1b1c32f836b01f600bc0538a1a812b023c59980e90cb6065c04a40ff8e1203a4335408f96661c741fd840108f6113459986c90e4e1c7c392871b05960d9c15c808f0a6225e207ec16505aa1af44ad899f06ba266207cc453110503b644e888f1752051446a40eb8d3a1a7c24080eb17da104434585f30bda0da422983830fa903ae23582cc81bb2d4c39b40d787461e3a06ac64d10f206a40d389ce81a704445208a170212278a068c4790d4d032e15c832681932ce439b40c587920f72061c3c9069a05f45ec40c182fa08742ba835109e502f636880e90d8d02ee107828c816f0c0c452406388a2018a05ac61308c10216205861e8103020444c4021810a0082059c445090d021e043826881630fac18b81dc815309545d540a590b625aa04ac1f10001023e15c82f0811b28641a7408b9196119c13882270011022624089e481072bec1488a0080ff08fc116407d832206e203dcba9181208f203cc4130bf901be1f582b3030d01ae1e6826680d3115c4ab406388ae1174481405587a20fb2029c15f0f7a1ebc0bf87ca809312fc3f9882902f221f2002c22b000900ee14d866680730df44f4403782ee1562019c2a70b6d00c60a980f9078d00be0cb800080531e041658762803f27544f081a51295005634f83648023175430b400f95c60752006c2350001002e12c8170801309c43cc8be308ce107c20c8297027e05b422740058d121a3c0bc86808007101c1dd88c68003000c008897300020b6c07789d900622a3c060806909621404006805480032a3c0068a8d00022a2414e80ef13b200444b9803100060304175829500fa17bc25384a907b6142401c832d0b7618ac5494001967e00245188005027600040ab4005951600245188001141200141ae83b1152500160058a09001a2a345458015003e003c266852102820014549839914520024518813905b601bc090400595160034546829f0642282400784cd0a420c3420280091462000409f800514fe00bc54380331452)) (q (ReplayFast.packedGroup 6 0x15ec276852d11122f444294081810e09ac20c88a90102020c090802703da070a040c087083203ac454848903f60b6c06e8481028a2f8c040408784d606d414b8103083a2c1431a849e810306e441b822106bd00d6075861308da15ec276803b006a1cec20986e680771c4c20986e2806b080401a892b08261b7201ac6f90dde1bb42e486f68043122c27c8b60801f003c1d585530f05002e005808b07d600840e980d68043002c5c585988017008404583eb010e002c20f8035022615ec2768177007607f410b87130e2219cc358403b88ce00ec0408aeb063100ee23381168017021c1588025011605dc089857b09da0264029857915ce00ec00581e101e902660108087022615ec276808b02ee0ff41fd802501da082435a80eb16f602641c683ad0146031c10e80e5047e202413140a3847e2b2a043c021011606141fe83fb010e03b4104824d04ee0e3435a83ad09422dec4cf8aa10dbe069c559408787f61c541fd873d07f61e5c100844b07f61e941fe87630f520f343c686270f01008604380a30e220094010808a81470094045808701460fec0bb845108de15ec0b282370002029c276871916721bfa053c361032e1b1a051c02507f6022c0b280a6810f0094043808b02ca0fec0128237047a028a057c839032e1f1a053c23701470004037c06f0dbd02664a18bf30c5e056c0f58279049d022e0ee83fd062e0fb4155831707a60ff401f83fb07261414367827716fe17aa037c7a5032e1caa005c6a50e1a0e94422800b107d00ee089857b09da1c5c019cb390e7d009601d808b004a2ebc04889ab17c20772012c03b17820ff428a802507f6029c03880b105260a5c1e9865316fa2c245bf8277054600ca012c03b07fa00941fd80af01420cbc28a8071016200d40378b17072609dc14b8505045200ca037c293087209543b181710ec9012e3fb83850d4500ee1fd823b00de009401d804b03da0ff41498299028604f414282470506177c19780b10872186c1bb406f80762eec1fd83fd004a1b3c38d806f0526000412a81970f4a05c4467406f87f608ea025c1ed0656108a01dc3fd16aa00940ec83150b322d3c01d812103aa0fec5e088d900de07cc12982848077076401283150b322d3c0ea83e907f623640f982850422094c0718468806703bc01940258832107c5e083fb083a03f4139826b092603dc5d7402182ee1df4012888b167213d42c28021113500960bb877d004a22ac59c84f50b0a22f4010c5e7004100960bb8bdb09d62b9c012841908b61e9a012c23d00430fec3d24013832e11740ff8bdb09e213ac2af84f70025005e1fd864508ce012c00b83e90766110a00bc03b08aa107c1fe8277002e2d5401080350a0a17ac3674021862e00ec20f83fd04ee005c0108467083203b40e280cf0396053416186a90bd6095437d87b301f21ec2010c025178e066c010401787fa005c04c83fd007e00ec20c827501421f3401d8275014202641fe803f08320fb459e831081330ff4527404b87fa119c220843f0096057403b83ed0132082a025c3fd08ce028c1f584411176011c59e803b04ee107c2da804b04ea028420c8310806700cc36740a387fa09dc220843f08ce107c2da811900972f1c010403b88ce0ff45aa841f0146027413f8b9f027e05241618231030610fc03b811b07d6012c282803a823710fc08cc20b07d901de5bd807707d9045e13f851d173d012e02588ba822b044c2bd84450a3e17f4240878e822711bc228845308e62d5c075841911fd02ce0598425085e2d2a079c17d1059025e10488bf0ec206ec1fb80f30b8d001e04b80068223025c0b0410f812e1272086c0971705042e04b84bc821322d433b40fd81fa2362083c419091203743c585490ed1041623c8438808700fc02140f782ea23340e340dd8f1e10643c780dd01ee0cb4200890b12222bb43f384110bda21ba081c2451811040620981b081ff09ac4548085810a2b1206ec0dd0eb103f6045800881bb03741fe87870372119c138841f083203f4004868d0d5503f604488010f6a13f441040fb8012062a06ec0fb01ee0374434862110d6114420c8713082217ca06ec0fd115e22c422880dd01e903f610087870daa05f42c6878881f711ac20c807f047903de1fe875881eb11bc2bd84ed16721cd206ec17d0f9d035e206831880730e4401c40d382a21daa041c1230242006404140cd847e0182064c44b090608041eb843715de13ac1ef8b3880c303bc0ac862300c102de16482cf0ead02ae1d486a4811706241328209052e2c5c04585de812f17742e785d70b5e03a41cf836b0bb5022604b80ab082a022438540ab9652025c38640a784da09ba04dc0dd0e19020e35087e904a101d60f4870280c30a2c4e2405381921c32020caa5156a0a24521403583362b5c433402f8792073a011c1b917d9007e09f8060802305a40b387db1641003e1d583a701ad000e00f80231666004408080030cbe1c341b8800f014e00d4017809d0aee2bfc03a801b07fe1bfc0ce871100a62cea017c011003e0ca405b401f9666004408080030cbe03bc58a829a802303bc01180030cbe1c341b88b33002216a400f802f07461c2a017c9f5144e042452c401f8046197c3868371014e2ccc3298083161a2c040638bf90c610046011802f0006197c3868371001e029c599801f169a) (ReplayFast.packedGroup 6 0x2d3c5b0815714ba2d4c14b817d04ca1f4205dc46b011602c411f83d502b203bc1ed8411109e2d844e240b1816202ce20c800f0e1a044c2bc8ae703c21c5a058c1130b02026402d8712815f078400740a9801e044c37786fd014f15e457389128133044c2bd800f0902026420a83e30d16279204cc00f022615ec296868509162f44376409786b61c5204ac3fb122d023e1a28459073a166c08e853d06120a0a044c0251252221c208847f0112155c5d1408988521014541892c810f02540438a7305be29da043c2e305d229c2028c0bd0cb5007628283070019006600d8019003a01441098347088501ee39880e90e01014600d801d07b1012e028800d01160dcc025800b08e616042af8087110a01ec4f2408786e611cc2c0855f0af613b404586bb13ca021c394867f0df1021e20986c50dee183c372407b801601ea025c0510016014404385b3167a0b54235808b02ee00341b9861308da1604272857b09da07c4044808f0096025c440883b032e153c0d5409797b61cb2047c00f001a0dcc309860d08d902263868bdb0e45021e00683730116184c236857915ce15ec29684ed056a003c21d876b010e023c044809710b22f6c4494097801a0dcc309846d056a15ec296800f087618343b5408f8116078440d408982f21c1a043c00f011607843ee40518372021c0288724810f003404381b90716008c044857b09da2f945ea872481132e8426c406d870e003202ec2b90019003e385805d07f61e1c04486d502fa1e14007866d02a201b43c7847d012e0864321821d0e6a104420a84ed0f16023c3784097812e19b2047c503017501b6036805c811301741fd8089020e1e1a044c00f0f1e1e14390866d03fe096c0cc877680bb0174007c00f0e8d01763c2878d0132029c0548735001e01743c7808f022615e4573878701121bc45318ba50eed02a605384190f1e0ff400685e90b061da41a58776814f003c097823d022615ec053800b002e1aec28f878b08261bc2053c0990e6a003c02e86bb022615ec097851f0f0e10443c5409981321c2a051c4f50b0a044a04cc099167213d42c281130f1902663c6861107fa022c006878f070a09642b3400f80061e34011878f001e000c3c680230d4a1e3a001cbdf0005025e0748768811f06e43c3407f82fa032a036c10707f61e1a007c489001d017e0bd8a4480bb11ac03f806d00a3087c0dc874b00a2087c1114051843e06e43d0825b02e1010e174800d8ebe195c05881c90086115c02f8287001a0f340478849015e1d742fc841100a20f042c585d9094a0e5c3678499026e064c02e408f801a1b3c05784fd0eb90036006876080bf017c04b800d0e25017e04783fb0eba0264367855b00be22fc30780f28133023c1fd875d088e025c00686570a3e104438940978d9e017c047871b012e156c2fd8098812f017c38d808f09da0d3404c405f8086115c006808f07f61d742fc83c9012e1c4c208856100be12940d780a8812f023c36783fb0eba13f43b0405f8a7e1292021c08f0132028c426844b001a234432b8411008615ba006c00d014d010e2ab8bb70d9d00363ac8705011e0fec058800d178205ac3ae8755011e000c1b183c908ae0d0c064872e801b010c006874080871b3c058805f0e82023c1fd800303aa010c5dd80d080bf1b3c02f8705011e0fec3ae817d0eae0a1c33381590a7228bc1b8875a80bf023c1fd875d0e0a05f404782870cce056429c847914550036367828700be087c0cb81650019017e38d808f07f61d741e484570162028c04783fb0eba05dc31a85f9050e1c1404b872f0eaa1d6405f825904020d0c02f40b18d9e02bc3ae80b10ff6195c01740b1811e0fec32b875d018a1baa057c3fb011d029e3b280a3811e0fec196409987f61d72047c763011e02642228657022615ec28f876108261baa04cc09900161d7204cc08f0ec6111432b81130afa19bc2b4408f8ec6044c20c87630eca1d64306875a8117022c20c808f08fe020c2188712811f022c20c8027022615ec27684450026147c20887130dba05f44cd82170e7607f413d80da8117106404580270016005a045c419004e044c2bc876d0f3a1e6c1e684510e1e1e1c1a183d701da1ce2043c1b90e1d020e242847f01661c4a036c1b90e49009e011823c8027004c2338023044500561e483cd124d004e23188d700260054013800b10f5009e23187c708ce1e9441c8419011d0056231880508ce1e9405787c710c6113400a854d0aaa18dc43d841907fa1c4c1fa884a802b118c4028419102e1c4a009c46708c61cac00984630f4a005446b83fd0b221e5c3c081ff0f1a1d8c24083a30ada0f3420c87a88027118c3cf80270026118c36f401388c61e94036842d02fa0f2446b801308c60ed420c890080db197424280c2804f118c233872a802b118c13b8467002a06e41fe8bec802b118c01384190029009e231827707fa11fc231836f00da1f940be841106ad008e0118025004d01ee38984130f5a1c4c388860f0ff100d6209892b0e25009e20c80eb004e11dc0118017006a2792013c41901fe106420f843d010622a431481c3004e0484122814b00f5020e2338477006a1d9a040c331092d008e20c8081091207ec16d80dd090211140118113001215ec110851e8047020424481fb05b603740dc8837037211ac01182d908da))) (q (q (ReplayFast.packedGroup 6 0x2e00580c3082a0094045400b87fa0e3413b80050016008c16a800f006e00a405d4037806e0eb456e403980122612011cb3d004500de051805307460152006c2f3001900c6163800c805b0b74006402785c60032010c2e50019007e173800c80330bac006401785da003200ac0650019004e1c0800c80230b7c006400985de0032002c01308022d5400983fb002200640028419092a019c2008009002a11e400b800d0316293c01c401788f2003421c85170631005600984630022005c5da4013800a004400b81ef006d00160028013092d001600280170022005423184791769005600b8011046d001620c8013003e004400c8981004202740a3813f000a00541fe80d900ee02f2002c00908022d540028afa802b002400a402181020eba00fc017028a106400f8491005a0fec030401f803e0514248802c803f005c00883fb046d005e008801908320024454826b00260212008c4190012005c0088401002b00c400f80c280230e3c5aa8009002e00340c580110606169404340118316169411c40098832002423180248013002c0048019037a2f0400881d503ba0a940d7831701260c5401d869903fa2d54200801480130024024800b0042030a004c027009200240ac8401001a002c5aa803d0cc6197c32d82010c16016c35b86bf008e1ab201ec40116aa00240ac800d0016012c1c3804d00ea00f438882cb0e110136200800d001600245aa804b070e0564027873300c6211c02688b680c71b2c200800d070e01fc398404f870e0564100805b007a013c16588b30b861b4a027c2011166170c36d404b82b21c3439b82010096016c02788ed0b861f7a02dc8470b860f12025c7eb0c160252024c027001200c4200800d16aa0564303804900962474478804f86ea0136165803c809700c41c387a3007a0b2c3bf404980621ae436086af008f0b2c1b6803d948611e452a4021804222fa01dc03b029609d201dc49704fa09d200ac031001e120405d80c3002a02d40578a53135d00b609080e301c22c9a00fc0b3117d006600f846300760fec20c8019050210040068b5500e200f40164005801a0fec23c8bfb0872062c006804d060622d400280a4807b03c4162403b8006007a01cc5a5014900b60828504803f07c4016801f006f08dc0378000805b106405d803101560f34016807d010600ec058845f040e104c46b80790812159429d8341013500b6018844b01760f34016803d020200e2016c08b01760f34016806b009500b605d887f09e2157c12b40118016076c31a81d70022158c01680930a81009605f801f803e0094201401f809e007c0188037008e06dc346804901de029c06a8098809f007c018804703a6016c02780d680b7011c0e980250c05011e00f8031178200940ec81d5008e0c5431a82ac806f007c0188025175e024404b80d6803f0094061801f175e00dc152401f803e02b46058255083a0094061805b0176167c03180a91626022204bc2c10c05007e2028bc10f920a5c04b81ed0936007c00981b2812f00945e084050f920a4c14b81d503b2011c0eb86a10476055c07d8b4e806f06bc01b40218042025a061c0210f3d02260108088802b008400a406f804201ba05fc021019902f6010810880c300840304029804200a205dc0210f4902ce01081628163008435940af80421642055c021117102a601084a0814f008414540a3804213ea04dc02110c5026601086de8117008437d40838042210203ec021107101e6010885680ab008448140538042248a025c021111900f601087d280770084402403980421ee201ac0210f0100ce0108772806300843d4402788ce09ec5cf85bd0412093c0058955041a0482011c2bf00a9008603e800b004602cc0104023804e008c018817900722f94051821c8063008c01c86f48047008c013817900421064089857b09da00c4029857915ce02bc019403180421064011803107fa003c006802702f2044c2bd84ed042e10ac21985810abe139429680350ea61e9c3ba81f7118606b417083f0806b044c30680a70ef100c601081890095008e01880230226160c1fe800d0dfa1bcc376834b0ddd00c601083fd083211ac1bc82af0b0a141c2c1854b0042101401c86fd0dd2172c37985fd015600c40b8841704ba097c0854021806a01f4089857b09da009c01d803d02f2020c10e802507fa00341b98020807b01f40458035004a02a201dc03500fa0094089857b0b06022c2228713007601e43fe870d07fa00341a587fe80771c4c4428697100d00d604c807d0116009c04d800b0226161428385830a9615e4573857b0a5a13b41fe800d001e0dfc4618bd1007a0adc01d80e70162104c01a874f0bc21eac3ca820300621a6c199825d04be043a058c6fd0de6200c37b409b80fa002c04c86ed08261dc204cc08b022901f604580390f4200e43c88b570af22b9c057402780fa026c0588099002e009a058c41901330264370409b801601f204cc00f0da21b5c1d2837b066901f601c86d880970ff40254039811602c4089857915ce15ec27680bb007201f4007809914ba026c0be81e10dc1026604581130af22b9c1f081e1017900e604580b10372026401c824b07c205c412a825914c601ea05eca330ed500e6077846b047e00e203dc07b0cc502ee04580b10372044c2bd84ed0b02026405d805b0d6a) (ReplayFast.packedGroup 4 0x16944e84011805219a432d865f000e00940bc821d09e2155c338805d07cd002e025804f000e005c0bc802900a6004c00f8341011a0174004c0250099001e1f78051000a00941f08be508fa00ba000c029071e00a400c803f000e002c02480110172016c013800915ee1444316809f076e0184561802b0082067c00e831f077204b400081e700aa0432004c02700862ae401982d6800f002c01280290092016c5548b5503e20044560831d001201640168abd15ee0114316801b00c2063c5238ab70c32001a00cc01100130024010851100722b02004c019008600244c14019957a00644c44033804e0cbc55c4021804e00844c4401d956a009c55b401b803601cc00e402b948e009c521401d814200ac169801d004a0f0a001c0030065018e00180de80172bec005406180062f9a02dc46500150156001862480a7000c3a1404f80061b32026c0030e95012e0018664809311ec0054047800608d200fc0030e890036009805d0019005e00187028023002c200838f158e005c0088abe802f005c2608986802f0e3c5638017167e2aea008c01f0022261c5278aba807b004c036876a807700a41c7403782b2000e001800a806b017406040338e86034c33440298802002a012c3fb001703bc053800b07220df449880330a5e00d2011c2050221)) (q (ReplayFast.packedGroup 3 0x432d80050dc2002c01480e908ae0f2402e80130b8a14c429585570abe2b9c1f283f107e60604018835300461232000c6c7000200943874001802200a400b865f002a000400c87fd10aa003431b4019800200a432f8015002e017437183e7001b138c02f40018e2200a40008017001a095412c870700ba0a3c3898a630e01003601484570792005c5dc859d0aaa0fc405b83f3032a015c2d185070a36197c00a8069051a07e40a8814f021a00343834011800a1c5a003c0070915002e10f8001808e0002003c011000e0724012802900161b4400986d90d8e169402e88c50119002e0e480250316002c00380ef03ee) (q (ReplayFast.packedGroup 2 0x3044e580130cb5000e0028003001100160038025000a000400187910eda1e842a3877a800f00943388003800e002c22b8669001e1dac0018545005200f2005c007000a1dd2003c001001a001433c845700020034074800b02fa012c003857300f628cc45f8b5f001e023c335400d8002002c01480348017) (ReplayFast.packedGroup 0 0x520094001879b0076000c3b7805d00020fbc077803700c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16767 : (runProg 6 (evenMask 217) (s16767,get4 s16767 0) p16767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h76 h78 h84 h88 h90 h102 h104 h107 h110 h115 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u110 (R u102 Z2382 102) 110) 126)
  have u112 := (R u126 (R u110 (R u102 Z2388 102) 110) 126)
  have u106 := (R u126 (R u110 (R u102 Z2391 102) 110) 126)
  have u119 := (R (R u120 (R (R (R Z2928 u88 88) u104 104) u118 118) 120) u128 128)
  have u116 := (R (R u120 (R (R (R Z2930 u88 88) u104 104) u118 118) 120) u128 128)
  have u52 := (R u116 Z2666 116)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s16767 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5200 u90 90) u109 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u57 Z1242 57),Z7202,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u120 (R u116 Z2709 116) 120),(R (R Z4286 u90 90) u112 112)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5411 u90 90) u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1600,(R (R Z7578 u28 28) u88 88),Z1600,Z1600⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4762 u76 76) u84 84)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5812 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,Z1859,Z3613,(R (R (R Z4938 u14 14) u78 78) u90 90)⟩,⟨⟨Z884,(R Z6839 u28 28),Z884,Z884⟩,Z2257,Z3862,(R (R (R Z5027 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5288 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1358,Z7274,Z1358,Z1358⟩,(R u119 Z2865 119),Z4422⟩,⟨⟨(R u71 Z322 71),Z5498,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1689 65),Z7627,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3326,(R (R (R Z4861 u76 76) u106 106) u112 112)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5848 u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,(R u7 Z1990 7),Z3663,(R (R (R Z4958 u14 14) u78 78) u109 109)⟩,⟨⟨(R Z969 u115 115),(R Z6906 u88 88),(R Z969 u115 115),(R Z969 u115 115)⟩,Z2401,Z3885,(R (R Z5046 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5338 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1458,(R Z7440 u88 88),Z1458,Z1458⟩,(R u121 Z2963 121),(R Z4598 u107 107)⟩,⟨⟨(R u7 Z341 7),(R (R Z5665 u106 106) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u102 Z1751 102),(R Z7750 u28 28),(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z3386,(R (R Z4894 u76 76) u115 115)⟩,⟨⟨(R u71 Z742 71),(R Z6737 u88 88),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u57 Z2086 57),Z3738,(R (R Z4979 u14 14) u78 78)⟩,⟨⟨Z1070,Z7049,Z1070,Z1070⟩,(R (R Z2475 u46 46) u64 64),(R (R Z4022 u76 76) u112 112),(R (R (R Z5080 u84 84) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5385 u90 90) u107 107) u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1566,Z7508,Z1566,Z1566⟩,(R u57 Z3034 57),(R (R (R Z4736 u14 14) u76 76) u78 78)⟩,⟨⟨(R u65 Z430 65),(R Z5777 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1822,Z3505,(R (R (R Z4920 u14 14) u78 78) u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z6783 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2212,Z3801,(R (R Z4998 u14 14) u78 78)⟩,⟨⟨(R u7 Z1135 7),Z7104,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2581 u52 52),(R (R Z4105 u14 14) u78 78),(R (R Z5159 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5216,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 Z1274 121),(R Z7217 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2741 u55 55),Z4314⟩,⟨⟨Z247,Z5425,Z247,Z247⟩,⟨Z1614,(R Z7589 u28 28),Z1614,Z1614⟩,Z3211,(R Z4778 u76 76)⟩,⟨⟨Z547,(R (R Z5821 u109 109) u112 112),Z547,Z547⟩,Z1871,Z3620,(R (R (R (R Z4943 u14 14) u78 78) u90 90) u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6844 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2261,Z3868,(R (R (R (R Z5031 u14 14) u78 78) u109 109) u115 115)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5302,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1373,(R Z7322 u28 28),Z1373,Z1373⟩,(R u57 Z2940 57),(R Z4450 u115 115)⟩,⟨⟨(R u71 Z329 71),Z5504,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u65 Z1698 65),(R (R Z7693 u28 28) u88 88),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3352,(R (R (R Z4868 u76 76) u107 107) u109 109)⟩,⟨⟨(R u7 Z710 7),Z5862,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2018 71),Z3696,(R (R Z4962 u14 14) u78 78)⟩,⟨⟨Z982,(R Z6961 u28 28),Z982,Z982⟩,Z2409,(R Z3903 u84 84),(R (R Z5052 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5355 u90 90) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1487,(R Z7450 u28 28),Z1487,Z1487⟩,(R u62 (R u57 Z2971 57) 62),(R Z4646 u109 109)⟩,⟨⟨(R u71 Z361 71),(R Z5678 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1771,(R (R Z7760 u28 28) u104 104),Z1771,Z1771⟩,Z3417,(R (R (R Z4906 u14 14) u78 78) u84 84)⟩,⟨⟨(R u71 Z749 71),Z6744,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2151,Z3760,(R (R (R Z4984 u14 14) u78 78) u112 112)⟩,⟨⟨Z1076,(R Z7077 u104 104),Z1076,Z1076⟩,(R u57 Z2509 57),(R Z4046 u76 76),(R (R Z5087 u84 84) u90 90)⟩⟩,⟨⟨⟨Z163,(R (R Z5391 u90 90) u109 109),Z163,Z163⟩,⟨Z1582,(R Z7524 u28 28),Z1582,Z1582⟩,(R (R Z3069 u107 107) u115 115),(R (R (R (R Z4741 u14 14) u76 76) u78 78) u106 106)⟩,⟨⟨Z456,(R (R (R Z5791 u107 107) u109 109) u115 115),Z456,Z456⟩,Z1829,Z3545,(R (R Z4924 u14 14) u78 78)⟩,⟨⟨(R u65 Z845 65),Z6793,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2245,Z3811,(R (R (R (R Z5013 u14 14) u78 78) u106 106) u109 109)⟩,⟨⟨(R u71 Z1167 71),(R Z7133 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u116 Z2590 116),(R (R Z4126 u84 84) u90 90),(R (R Z5171 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5249 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1280 121),(R Z7240 u88 88),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u62 Z2777 62),(R Z4338 u109 109)⟩,⟨⟨(R u102 Z289 102),(R (R Z5468 u106 106) u115 115),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1638,(R Z7593 u28 28),Z1638,Z1638⟩,(R u119 Z3254 119),(R (R Z4797 u76 76) u90 90)⟩,⟨⟨Z553,(R Z5833 u109 109),Z553,Z553⟩,(R Z1923 u109 109),Z3641,(R (R (R (R Z4947 u14 14) u78 78) u90 90) u115 115)⟩,⟨⟨(R Z915 u90 90),Z6856,(R Z915 u90 90),(R Z915 u90 90)⟩,(R (R (R (R Z2291 u76 76) u106 106) u107 107) u112 112),Z3876,(R (R (R Z5036 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5319 u90 90) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1393,(R Z7413 u28 28),Z1393,Z1393⟩,(R u57 Z2945 57),(R Z4486 u112 112)⟩,⟨⟨(R u71 Z333 71),(R (R Z5561 u109 109) u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u65 Z1704 65),(R (R Z7723 u88 88) u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3359,(R (R Z4875 u76 76) u107 107)⟩,⟨⟨(R u7 Z720 7),Z6155,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u119 (R u71 Z2023 71) 119),Z3712,(R (R (R Z4969 u14 14) u78 78) u106 106)⟩,⟨⟨Z1032,(R (R Z6996 u28 28) u104 104),Z1032,Z1032⟩,(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R Z3978 u76 76) u84 84),(R Z5060 u84 84)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5375 u90 90) u106 106) u112 112),Z88,Z88⟩,⟨(R (R Z1497 u94 94) u125 125),Z7465,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u57 Z3020 57),(R Z4658 u112 112)⟩,⟨⟨(R u1 Z389 1),Z5704,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1787,Z7799,Z1787,Z1787⟩,Z3427,(R (R (R (R Z4911 u14 14) u78 78) u84 84) u106 106)⟩,⟨⟨Z777,Z6751,Z777,Z777⟩,(R Z2161 u46 46),Z3775,(R (R Z4989 u14 14) u78 78)⟩,⟨⟨Z1088,(R Z7084 u88 88),Z1088,Z1088⟩,(R u121 Z2541 121),(R (R Z4062 u14 14) u78 78),(R Z5111 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5396 u90 90) u109 109),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1586,Z7539,Z1586,Z1586⟩,(R (R Z3094 u28 28) u64 64),(R (R (R Z4745 u14 14) u76 76) u78 78)⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z5798 u107 107) u112 112),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,(R Z1842 u52 52),Z3568,(R (R (R Z4929 u14 14) u78 78) u109 109)⟩,⟨⟨(R u65 Z853 65),Z6802,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2249,Z3835,(R (R (R Z5017 u14 14) u78 78) u106 106)⟩,⟨⟨(R u119 (R u71 Z1174 71) 119),(R Z7163 u104 104),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,(R (R Z2634 u52 52) u55 55),(R (R Z4154 u84 84) u107 107),(R Z5181 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5275 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z7252 u28 28) u104 104),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u120 (R u119 Z2853 119) 120),Z4366⟩,⟨⟨(R u71 Z318 71),(R Z5479 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),Z7608,(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,Z3317,(R (R Z4842 u76 76) u112 112)⟩,⟨⟨Z561,(R Z5841 u112 112),Z561,Z561⟩,(R (R (R u102 Z1973 102) u104 104) u118 118),Z3647,(R (R Z4952 u14 14) u78 78)⟩,⟨⟨Z938,Z6865,Z938,Z938⟩,Z2310,Z3881,(R (R (R Z5041 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5325 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1443 u76 76) u90 90),Z7420,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u121 Z2955 121),(R Z4582 u106 106)⟩,⟨⟨(R u7 Z337 7),Z5582,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1726,(R Z7741 u28 28),Z1726,Z1726⟩,Z3380,(R (R Z4885 u76 76) u112 112)⟩,⟨⟨(R u71 Z733 71),Z6731,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z2053 u38 38) u56 56),Z3722,(R (R Z4973 u14 14) u78 78)⟩,⟨⟨Z1054,Z7038,Z1054,Z1054⟩,Z2459,(R Z3998 u76 76),(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5381 u90 90) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1557,Z7483,Z1557,Z1557⟩,(R u57 Z3030 57),Z4730⟩,⟨⟨(R u65 Z421 65),(R (R Z5759 u106 106) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z7823 u104 104),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,Z3470,(R (R (R Z4915 u14 14) u78 78) u84 84)⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),(R Z6759 u104 104),(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,Z2198,Z3784,(R (R (R Z4994 u14 14) u78 78) u109 109)⟩,⟨⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z7097 u28 28),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,(R Z2556 u115 115),(R (R (R Z4086 u14 14) u78 78) u107 107),(R (R Z5151 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5404 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1591,Z7548,Z1591,Z1591⟩,(R u116 Z3117 116),(R (R (R Z4750 u14 14) u76 76) u78 78)⟩,⟨⟨Z497,(R Z5806 u107 107),Z497,Z497⟩,Z1848,Z3574,(R (R Z4933 u14 14) u78 78)⟩,⟨⟨Z875,Z6815,Z875,Z875⟩,Z2253,Z3858,(R (R (R (R Z5022 u14 14) u78 78) u107 107) u112 112)⟩,⟨⟨Z1199,(R Z7192 u28 28),Z1199,Z1199⟩,(R Z2639 u55 55),(R Z4254 u90 90),(R Z5193 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5204 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u57 Z1244 57),(R Z7204 u88 88),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u116 (R (R Z2716 u84 84) u115 115) 116),(R (R Z4294 u90 90) u115 115)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5413 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1604,(R Z7581 u88 88),Z1604,Z1604⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5816 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,(R u116 Z1860 116),Z3615,(R (R (R Z4939 u14 14) u78 78) u90 90)⟩,⟨⟨Z887,(R Z6840 u28 28),Z887,Z887⟩,Z2258,Z3863,(R (R (R Z5028 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5293 u112 112) u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1364 u28 28),(R Z7283 u104 104),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u119 (R Z2877 u115 115) 119),(R Z4434 u107 107)⟩,⟨⟨(R u71 Z324 71),(R Z5499 u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u65 Z1692 65),(R Z7639 u88 88),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3333,(R (R Z4862 u76 76) u106 106)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z5852 u112 112),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,(R u7 Z1992 7),Z3689,(R (R (R Z4959 u14 14) u78 78) u112 112)⟩,⟨⟨Z971,(R Z6935 u88 88),Z971,Z971⟩,Z2402,Z3886,(R (R (R Z5047 u14 14) u78 78) u115 115)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5340 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1461,(R Z7446 u28 28),Z1461,Z1461⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4602 u107 107) u115 115)⟩,⟨⟨(R u7 Z342 7),(R Z5666 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u102 Z1757 102),(R Z7751 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z3388,(R (R Z4897 u76 76) u115 115)⟩,⟨⟨(R u71 Z745 71),(R Z6738 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u57 Z2089 57),Z3756,(R (R (R Z4981 u14 14) u78 78) u106 106)⟩,⟨⟨Z1072,Z7050,Z1072,Z1072⟩,(R (R Z2477 u46 46) u64 64),(R Z4026 u76 76),(R (R (R Z5081 u84 84) u90 90) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5388 u90 90) u107 107),Z141,Z141⟩,⟨Z1574,(R (R Z7512 u28 28) u88 88),Z1574,Z1574⟩,(R u121 Z3045 121),(R (R (R Z4737 u14 14) u76 76) u78 78)⟩,⟨⟨(R u65 Z431 65),(R Z5778 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1823,Z3509,(R (R (R Z4921 u14 14) u78 78) u90 90)⟩,⟨⟨(R u1 Z828 1),Z6786,(R u1 Z828 1),(R u1 Z828 1)⟩,Z2242,Z3803,(R (R Z5000 u14 14) u78 78)⟩,⟨⟨(R u7 Z1137 7),(R Z7124 u88 88),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2582 u52 52),(R (R Z4114 u14 14) u78 78),(R (R (R Z5160 u84 84) u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5217 u115 115),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u121 Z1276 121),Z7220,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u119 Z2758 119),Z4318⟩,⟨⟨(R Z268 u14 14),(R Z5426 u115 115),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7590 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z3232 u55 55) u64 64),(R (R (R Z4789 u76 76) u90 90) u106 106)⟩,⟨⟨Z548,(R Z5826 u109 109),Z548,Z548⟩,(R Z1893 u38 38),Z3633,(R (R (R (R Z4944 u14 14) u78 78) u90 90) u109 109)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6845 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2262,Z3873,(R (R (R Z5032 u14 14) u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5308,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1388,(R Z7401 u28 28),Z1388,Z1388⟩,(R u57 Z2941 57),Z4462⟩,⟨⟨(R u71 Z330 71),(R Z5516 u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z1700 65),(R Z7705 u88 88),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3353,(R (R (R Z4869 u76 76) u107 107) u112 112)⟩,⟨⟨(R u7 Z713 7),(R Z5864 u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u119 (R u71 Z2019 71) 119),Z3707,(R (R Z4964 u14 14) u78 78)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z6978,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,Z2413,Z3971,(R (R Z5053 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5361 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1490,Z7461,Z1490,Z1490⟩,(R u62 (R u57 Z2972 57) 62),(R Z4650 u112 112)⟩,⟨⟨(R u71 Z362 71),(R Z5679 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1773,(R Z7763 u28 28),Z1773,Z1773⟩,Z3422,(R (R (R Z4907 u14 14) u78 78) u84 84)⟩,⟨⟨(R u71 Z751 71),Z6745,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z2157 u46 46),Z3762,(R (R Z4985 u14 14) u78 78)⟩,⟨⟨Z1077,Z7078,Z1077,Z1077⟩,(R u57 Z2512 57),(R (R Z4053 u14 14) u78 78),(R Z5096 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5392 u90 90) u109 109) u115 115),Z164,Z164⟩,⟨Z1583,(R (R Z7526 u28 28) u104 104),Z1583,Z1583⟩,Z3071,(R (R (R (R Z4742 u14 14) u76 76) u78 78) u107 107)⟩,⟨⟨(R Z462 u14 14),(R (R Z5794 u107 107) u109 109),(R Z462 u14 14),(R Z462 u14 14)⟩,Z1831,Z3563,(R (R Z4925 u14 14) u78 78)⟩,⟨⟨(R u65 Z847 65),(R Z6796 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2246,Z3823,(R (R (R (R Z5014 u14 14) u78 78) u106 106) u112 112)⟩,⟨⟨(R u71 Z1169 71),(R Z7153 u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u116 Z2602 116),(R Z4130 u84 84),(R (R (R Z5173 u84 84) u112 112) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5268 u106 106) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1282 u90 90),(R Z7241 u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u62 Z2781 62),(R Z4342 u112 112)⟩,⟨⟨(R u102 Z292 102),(R Z5472 u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z7594 u28 28),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,(R u119 Z3255 119),(R (R Z4828 u76 76) u106 106)⟩,⟨⟨Z555,(R Z5834 u109 109),Z555,Z555⟩,(R u102 Z1957 102),Z3642,(R (R (R Z4948 u14 14) u78 78) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6858 u104 104),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R (R (R Z2293 u76 76) u107 107) u112 112),Z3877,(R (R (R (R Z5037 u14 14) u78 78) u112 112) u115 115)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5320 u90 90) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1427,Z7416,Z1427,Z1427⟩,(R u57 Z2946 57),(R Z4494 u115 115)⟩,⟨⟨Z334,(R Z5562 u109 109),Z334,Z334⟩,⟨Z1706,(R Z7727 u88 88),Z1706,Z1706⟩,Z3372,(R (R (R Z4876 u76 76) u109 109) u112 112)⟩,⟨⟨(R u7 Z722 7),(R Z6359 u88 88),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2035,Z3713,(R (R (R Z4970 u14 14) u78 78) u107 107)⟩,⟨⟨Z1044,Z7018,Z1044,Z1044⟩,(R (R Z2451 u109 109) u112 112),(R (R Z3986 u76 76) u90 90),(R (R Z5064 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5376 u90 90) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7469 u104 104),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u57 Z3021 57),(R Z4666 u112 112)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5753 u106 106) u107 107) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1813 u107 107),(R Z7808 u104 104),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z3428,(R (R (R (R Z4912 u14 14) u78 78) u84 84) u107 107)⟩,⟨⟨Z778,(R Z6753 u88 88),Z778,Z778⟩,(R Z2162 u46 46),Z3776,(R (R Z4990 u14 14) u78 78)⟩,⟨⟨Z1108,Z7091,Z1108,Z1108⟩,(R u121 Z2542 121),(R (R Z4070 u14 14) u78 78),(R Z5113 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z5398 u90 90) u112 112) u115 115),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1588,(R Z7541 u104 104),Z1588,Z1588⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R (R Z4746 u14 14) u76 76) u78 78) u115 115)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z5800 u107 107) u112 112),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,(R Z1844 u52 52),Z3569,(R (R (R Z4930 u14 14) u78 78) u112 112)⟩,⟨⟨(R u65 Z854 65),(R Z6808 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2250,Z3837,(R (R (R Z5019 u14 14) u78 78) u106 106)⟩,⟨⟨(R u119 (R u71 Z1175 71) 119),(R Z7164 u104 104),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,(R (R Z2635 u52 52) u55 55),(R (R Z4162 u84 84) u112 112),(R Z5182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5276 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1312 u28 28),(R Z7253 u28 28),(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u120 (R u119 Z2854 119) 120),(R Z4386 u107 107)⟩,⟨⟨(R u71 Z319 71),(R (R Z5489 u112 112) u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u1 Z1663 1),(R Z7613 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3318,(R Z4847 u76 76)⟩,⟨⟨Z564,(R Z5842 u112 112),Z564,Z564⟩,(R u7 Z1981 7),Z3654,(R (R Z4954 u14 14) u78 78)⟩,⟨⟨(R (R Z966 u84 84) u115 115),Z6866,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,(R Z2316 u46 46),Z3882,(R (R (R Z5042 u14 14) u78 78) u115 115)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5326 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z7436 u88 88),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u121 Z2956 121),(R Z4586 u106 106)⟩,⟨⟨(R u7 Z338 7),(R Z5611 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1734 u38 38),(R (R Z7743 u28 28) u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z3382,(R (R Z4887 u76 76) u112 112)⟩,⟨⟨(R u71 Z736 71),Z6733,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z2054 u38 38) u56 56),Z3733,(R (R Z4975 u14 14) u78 78)⟩,⟨⟨Z1058,Z7040,Z1058,Z1058⟩,Z2461,(R Z4002 u76 76),(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1560,(R Z7491 u28 28),Z1560,Z1560⟩,(R u57 Z3031 57),(R (R (R (R Z4733 u14 14) u76 76) u78 78) u84 84)⟩,⟨⟨(R u65 Z422 65),(R (R Z5766 u106 106) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1818,(R Z7824 u104 104),Z1818,Z1818⟩,Z3472,(R (R (R (R Z4916 u14 14) u78 78) u84 84) u115 115)⟩,⟨⟨(R (R Z808 u78 78) u112 112),Z6760,(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,Z2204,Z3786,(R (R (R Z4995 u14 14) u78 78) u112 112)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z7099,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2560,(R (R (R Z4087 u14 14) u78 78) u107 107),(R (R Z5155 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5406 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1592,(R Z7557 u104 104),Z1592,Z1592⟩,(R (R Z3120 u122 122) u128 128),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨Z503,(R (R Z5807 u107 107) u115 115),Z503,Z503⟩,(R u116 Z1852 116),Z3575,(R (R Z4935 u14 14) u78 78)⟩,⟨⟨Z877,(R (R Z6829 u28 28) u88 88),Z877,Z877⟩,Z2254,Z3859,(R (R (R Z5023 u14 14) u78 78) u107 107)⟩,⟨⟨(R Z1207 u56 56),Z7195,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u120 (R u116 Z2703 116) 120),(R Z4262 u90 90),(R Z5196 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5206 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u57 Z1245 57),Z7211,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2719,(R Z4306 u90 90)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5414 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1605,(R Z7584 u88 88),Z1605,Z1605⟩,(R u62 Z3181 62),(R (R Z4774 u76 76) u106 106)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5817 u109 109) u112 112),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,(R u116 Z1864 116),Z3616,(R (R (R Z4940 u14 14) u78 78) u90 90)⟩,⟨⟨Z897,(R Z6841 u28 28),Z897,Z897⟩,Z2259,Z3864,(R (R (R (R Z5029 u14 14) u78 78) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5294 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1365 u28 28),(R Z7284 u104 104),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u57 Z2938 57),(R Z4441 u112 112)⟩,⟨⟨(R u71 Z327 71),(R Z5501 u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u65 Z1694 65),(R (R Z7690 u28 28) u88 88),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3341,(R (R Z4864 u76 76) u106 106)⟩,⟨⟨(R Z651 u109 109),(R Z5856 u115 115),(R Z651 u109 109),(R Z651 u109 109)⟩,(R u7 Z1995 7),Z3690,(R (R Z4960 u14 14) u78 78)⟩,⟨⟨Z973,Z6939,Z973,Z973⟩,Z2404,(R Z3895 u76 76),(R (R (R Z5049 u14 14) u78 78) u115 115)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5344 u90 90) u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1469 u30 30),(R (R Z7448 u28 28) u104 104),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4614 u107 107)⟩,⟨⟨(R u7 Z343 7),(R Z5670 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1762 u106 106),(R (R Z7754 u28 28) u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z3413,(R (R (R Z4904 u14 14) u78 78) u84 84)⟩,⟨⟨(R u71 Z746 71),Z6741,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u57 Z2095 57),Z3758,(R (R (R Z4982 u14 14) u78 78) u107 107)⟩,⟨⟨Z1073,(R Z7072 u28 28),Z1073,Z1073⟩,(R Z2479 u64 64),(R (R Z4030 u76 76) u115 115),(R (R Z5084 u84 84) u90 90)⟩⟩,⟨⟨⟨Z161,(R (R Z5389 u90 90) u107 107),Z161,Z161⟩,⟨Z1580,(R Z7515 u88 88),Z1580,Z1580⟩,(R u121 Z3048 121),(R (R (R Z4738 u14 14) u76 76) u78 78)⟩,⟨⟨Z440,(R Z5784 u106 106),Z440,Z440⟩,Z1825,Z3512,(R (R Z4922 u14 14) u78 78)⟩,⟨⟨(R u65 Z840 65),Z6789,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2243,Z3805,(R (R Z5001 u14 14) u78 78)⟩,⟨⟨(R u7 Z1143 7),(R Z7130 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2584 u52 52),(R (R Z4118 u14 14) u78 78),(R (R Z5163 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5221,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u121 Z1277 121),Z7223,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u119 Z2761 119),Z4322⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z5429,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7591 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R Z3233 u55 55) u64 64),(R (R (R Z4790 u76 76) u90 90) u107 107)⟩,⟨⟨Z550,(R Z5827 u109 109),Z550,Z550⟩,(R Z1894 u38 38),Z3635,(R (R (R (R Z4945 u14 14) u78 78) u90 90) u112 112)⟩,⟨⟨(R Z913 u84 84),Z6852,(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R (R Z2289 u106 106) u107 107) u112 112),Z3874,(R (R (R Z5034 u14 14) u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5315 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1390,Z7404,Z1390,Z1390⟩,(R u57 Z2943 57),Z4466⟩,⟨⟨(R u71 Z331 71),(R (R Z5554 u107 107) u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1701 65),(R Z7708 u88 88),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3355,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R u7 Z714 7),Z5871,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2021 71),Z3708,(R (R Z4965 u14 14) u78 78)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z6982 u28 28) u88 88),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z3974 u14 14) u76 76) u78 78),(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5362 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7463 u104 104),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z3018,(R (R Z4654 u112 112) u115 115)⟩,⟨⟨(R u71 Z365 71),(R Z5691 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1779,Z7778,Z1779,Z1779⟩,Z3424,(R (R (R Z4908 u14 14) u78 78) u84 84)⟩,⟨⟨Z758,Z6749,Z758,Z758⟩,(R Z2159 u46 46),Z3763,(R (R (R Z4986 u14 14) u78 78) u115 115)⟩,⟨⟨Z1079,Z7079,Z1079,Z1079⟩,(R u57 Z2518 57),(R (R (R Z4058 u14 14) u78 78) u90 90),(R Z5101 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5393 u90 90) u109 109),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1584,(R Z7527 u28 28),Z1584,Z1584⟩,(R (R Z3092 u52 52) u64 64),(R (R (R (R Z4743 u14 14) u76 76) u78 78) u109 109)⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z5796 u107 107) u112 112),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,Z1833,Z3564,(R (R (R Z4927 u14 14) u78 78) u106 106)⟩,⟨⟨(R u65 Z849 65),Z6799,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2247,Z3830,(R (R (R Z5015 u14 14) u78 78) u106 106)⟩,⟨⟨(R u119 (R u71 Z1171 71) 119),Z7154,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,(R (R Z2611 u118 118) u122 122),(R Z4138 u84 84),(R (R Z5176 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5271 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1296,(R (R Z7243 u88 88) u104 104),Z1296,Z1296⟩,(R u62 Z2790 62),(R Z4352 u115 115)⟩,⟨⟨(R Z294 u78 78),(R (R Z5474 u107 107) u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1655 u94 94) u128 128),Z7605,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u119 Z3257 119),(R (R Z4839 u76 76) u106 106)⟩,⟨⟨Z557,(R Z5837 u109 109),Z557,Z557⟩,(R u110 (R u102 Z1959 102) 110),Z3644,(R (R (R Z4950 u14 14) u78 78) u90 90)⟩,⟨⟨Z924,Z6859,Z924,Z924⟩,(R (R (R Z2294 u76 76) u106 106) u112 112),Z3879,(R (R (R Z5038 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5321 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z7418 u104 104),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u57 Z2947 57),(R (R Z4554 u106 106) u107 107)⟩,⟨⟨(R u7 Z335 7),(R Z5565 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1712,(R Z7734 u28 28),Z1712,Z1712⟩,Z3373,(R (R Z4882 u76 76) u109 109)⟩,⟨⟨(R u7 Z723 7),(R Z6363 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2048,Z3715,(R (R (R Z4971 u14 14) u78 78) u109 109)⟩,⟨⟨Z1051,(R Z7027 u104 104),Z1051,Z1051⟩,(R (R Z2452 u107 107) u112 112),(R Z3990 u76 76),(R (R Z5065 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5377 u90 90) u106 106) u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1553,Z7470,Z1553,Z1553⟩,(R u57 Z3022 57),(R Z4670 u112 112)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5754 u106 106) u107 107) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z7809 u104 104),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,Z3445,(R (R (R (R Z4913 u14 14) u78 78) u84 84) u109 109)⟩,⟨⟨(R Z780 u14 14),(R Z6754 u28 28),(R Z780 u14 14),(R Z780 u14 14)⟩,Z2194,Z3778,(R (R (R Z4992 u14 14) u78 78) u106 106)⟩,⟨⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z7092,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,(R u121 Z2550 121),(R (R (R Z4082 u14 14) u78 78) u106 106),(R (R (R Z5148 u84 84) u106 106) u107 107)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5401 u90 90) u112 112),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1589,Z7542,Z1589,Z1589⟩,(R u116 Z3106 116),(R (R (R Z4747 u14 14) u76 76) u78 78)⟩,⟨⟨(R (R (R (R Z492 u76 76) u78 78) u90 90) u106 106),(R (R Z5802 u107 107) u115 115),(R (R (R (R Z492 u76 76) u78 78) u90 90) u106 106),(R (R (R (R Z492 u76 76) u78 78) u90 90) u106 106)⟩,Z1846,Z3570,(R (R Z4931 u14 14) u78 78)⟩,⟨⟨(R u65 Z856 65),Z6811,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2251,Z3840,(R (R (R Z5020 u14 14) u78 78) u106 106)⟩,⟨⟨Z1183,Z7167,Z1183,Z1183⟩,(R Z2637 u52 52),(R Z4186 u84 84),(R (R Z5186 u84 84) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5279 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z7254 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u120 (R u119 Z2859 119) 120),(R Z4394 u112 112)⟩,⟨⟨(R u71 Z320 71),(R Z5490 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u1 Z1666 1),Z7614,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3319,(R (R (R Z4859 u76 76) u106 106) u107 107)⟩,⟨⟨Z599,(R (R Z5843 u112 112) u115 115),Z599,Z599⟩,(R u7 Z1984 7),Z3656,(R (R (R Z4956 u14 14) u78 78) u106 106)⟩,⟨⟨(R (R Z967 u84 84) u115 115),(R Z6874 u104 104),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,(R Z2318 u46 46),Z3883,(R (R Z5043 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5328 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z7437 u88 88),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u121 Z2957 121),(R (R Z4590 u107 107) u109 109)⟩,⟨⟨(R u7 Z339 7),(R (R Z5633 u112 112) u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1735 u38 38),(R Z7744 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z3384,(R (R Z4888 u76 76) u112 112)⟩,⟨⟨(R u71 Z739 71),Z6734,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z2055 u56 56),Z3735,(R (R Z4977 u14 14) u78 78)⟩,⟨⟨Z1064,(R Z7043 u28 28),Z1064,Z1064⟩,Z2463,(R (R Z4010 u76 76) u106 106),(R (R Z5073 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5383 u90 90) u107 107) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1562,Z7494,Z1562,Z1562⟩,(R u57 Z3032 57),(R (R (R Z4734 u14 14) u76 76) u78 78)⟩,⟨⟨(R u65 Z424 65),(R (R Z5772 u106 106) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1819,Z7827,Z1819,Z1819⟩,Z3489,(R (R (R Z4917 u14 14) u78 78) u84 84)⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z6761,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,Z2207,Z3787,(R (R Z4996 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z7102 u104 104),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,Z2566,(R (R (R Z4091 u14 14) u78 78) u109 109),(R (R Z5156 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5407 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1595,Z7561,Z1595,Z1595⟩,(R u62 (R u57 Z3125 57) 62),(R (R (R Z4752 u76 76) u84 84) u90 90)⟩,⟨⟨Z514,(R (R Z5809 u107 107) u115 115),Z514,Z514⟩,Z1853,Z3591,(R (R Z4936 u14 14) u78 78)⟩,⟨⟨Z879,(R Z6832 u88 88),Z879,Z879⟩,Z2255,Z3860,(R (R (R (R Z5024 u14 14) u78 78) u107 107) u115 115)⟩,⟨⟨Z1235,Z7198,Z1235,Z1235⟩,(R u120 (R u116 Z2704 116) 120),(R (R Z4278 u90 90) u107 107),(R (R Z5198 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5207 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 Z1248 57),(R Z7216 u88 88),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2740 u55 55),(R Z4310 u90 90)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5417 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1606,(R Z7588 u28 28),Z1606,Z1606⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5818 u109 109) u112 112) u115 115),(R Z545 u107 107),(R Z545 u107 107)⟩,(R Z1866 u104 104),Z3619,(R (R (R (R Z4942 u14 14) u78 78) u90 90) u106 106)⟩,⟨⟨Z909,(R (R Z6843 u28 28) u104 104),Z909,Z909⟩,Z2260,Z3866,(R (R (R Z5030 u14 14) u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5301,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1372,Z7287,Z1372,Z1372⟩,(R u57 Z2939 57),(R Z4442 u112 112)⟩,⟨⟨(R u71 Z328 71),(R Z5502 u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u65 Z1695 65),(R (R (R Z7692 u28 28) u88 88) u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3351,(R (R Z4866 u76 76) u106 106)⟩,⟨⟨(R u7 Z707 7),Z5858,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u71 Z2016 71),Z3691,(R (R (R Z4961 u14 14) u78 78) u115 115)⟩,⟨⟨Z976,Z6955,Z976,Z976⟩,Z2407,(R (R Z3899 u14 14) u78 78),(R (R (R Z5050 u14 14) u78 78) u115 115)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5348 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1484,(R Z7449 u28 28),Z1484,Z1484⟩,(R u62 (R u57 Z2970 57) 62),(R Z4618 u107 107)⟩,⟨⟨(R u7 Z344 7),(R (R Z5673 u107 107) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1768,(R (R Z7759 u28 28) u104 104),Z1768,Z1768⟩,Z3415,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90)⟩,⟨⟨(R u71 Z748 71),(R Z6743 u104 104),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R (R Z2131 u106 106) u107 107) u109 109),Z3759,(R (R (R Z4983 u14 14) u78 78) u109 109)⟩,⟨⟨Z1075,Z7075,Z1075,Z1075⟩,(R (R Z2480 u46 46) u64 64),(R Z4042 u76 76),(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5390 u90 90) u109 109) u112 112),Z162,Z162⟩,⟨Z1581,(R Z7518 u88 88),Z1581,Z1581⟩,(R u121 Z3057 121),(R (R (R Z4739 u14 14) u76 76) u78 78)⟩,⟨⟨Z450,(R (R Z5790 u107 107) u109 109),Z450,Z450⟩,Z1827,Z3522,(R (R Z4923 u14 14) u78 78)⟩,⟨⟨(R u65 Z843 65),Z6790,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2244,Z3806,(R (R (R (R Z5012 u14 14) u78 78) u106 106) u107 107)⟩,⟨⟨(R u7 Z1146 7),(R (R Z7132 u28 28) u104 104),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2586 u52 52),(R Z4124 u84 84),(R (R Z5170 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5248 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1279 121),Z7224,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2770 u118 118) u125 125),(R Z4334 u107 107)⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z5467 u106 106),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z7592 u28 28) u104 104),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z3234 u64 64),(R (R Z4793 u76 76) u90 90)⟩,⟨⟨Z551,(R (R Z5831 u109 109) u115 115),Z551,Z551⟩,(R u102 Z1903 102),Z3637,(R (R (R Z4946 u14 14) u78 78) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6853,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R (R (R Z2290 u76 76) u106 106) u107 107) u112 112),Z3875,(R (R (R Z5035 u14 14) u78 78) u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5318 u90 90) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1392,Z7407,Z1392,Z1392⟩,(R u57 Z2944 57),(R Z4478 u107 107)⟩,⟨⟨(R u71 Z332 71),(R Z5560 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1703 65),(R Z7714 u88 88),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3357,(R (R Z4872 u76 76) u107 107)⟩,⟨⟨(R u7 Z716 7),Z6103,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u119 (R u71 Z2022 71) 119),Z3710,(R (R Z4967 u14 14) u78 78)⟩,⟨⟨Z1023,(R Z6988 u88 88),Z1023,Z1023⟩,(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z3975 u14 14) u76 76) u78 78),(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7464,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u57 Z3019 57),(R (R Z4656 u112 112) u115 115)⟩,⟨⟨(R (R Z386 u88 88) u104 104),(R Z5701 u115 115),(R (R Z386 u88 88) u104 104),(R (R Z386 u88 88) u104 104)⟩,⟨Z1782,(R Z7798 u104 104),Z1782,Z1782⟩,Z3425,(R (R (R Z4909 u14 14) u78 78) u84 84)⟩,⟨⟨Z764,Z6750,Z764,Z764⟩,Z2160,Z3764,(R (R Z4987 u14 14) u78 78)⟩,⟨⟨Z1082,Z7082,Z1082,Z1082⟩,(R u121 Z2538 121),(R (R (R Z4059 u14 14) u78 78) u90 90),(R (R Z5107 u84 84) u109 109)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5395 u90 90) u109 109),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1585,(R Z7528 u28 28),Z1585,Z1585⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R (R Z4744 u14 14) u76 76) u78 78) u112 112)⟩,⟨⟨(R (R (R (R Z489 u76 76) u78 78) u90 90) u106 106),(R (R (R Z5797 u107 107) u112 112) u115 115),(R (R (R (R Z489 u76 76) u78 78) u90 90) u106 106),(R (R (R (R Z489 u76 76) u78 78) u90 90) u106 106)⟩,Z1836,Z3566,(R (R (R Z4928 u14 14) u78 78) u107 107)⟩,⟨⟨(R u65 Z851 65),(R Z6801 u104 104),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2248,Z3833,(R (R (R (R Z5016 u14 14) u78 78) u106 106) u115 115)⟩,⟨⟨(R u71 Z1172 71),Z7155,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2629,(R Z4142 u84 84),(R (R Z5178 u84 84) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5272 u106 106) u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z7244 u88 88),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R (R Z2795 u38 38) u56 56),Z4362⟩,⟨⟨(R u7 Z317 7),(R (R Z5476 u107 107) u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R Z7607 u104 104),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,(R (R Z3260 u125 125) u128 128),(R (R Z4840 u76 76) u107 107)⟩,⟨⟨Z559,(R (R Z5838 u112 112) u115 115),Z559,Z559⟩,(R u110 (R u102 Z1968 102) 110),Z3645,(R (R (R Z4951 u14 14) u78 78) u90 90)⟩,⟨⟨Z926,(R Z6864 u104 104),Z926,Z926⟩,Z2306,Z3880,(R (R (R Z5040 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5323 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z7419,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u57 Z2948 57),(R (R Z4562 u106 106) u112 112)⟩,⟨⟨(R u7 Z336 7),(R Z5572 u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1714,(R Z7737 u28 28),Z1714,Z1714⟩,Z3375,(R (R Z4883 u76 76) u112 112)⟩,⟨⟨(R u7 Z725 7),Z6727,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z2052 u38 38),Z3716,(R (R (R Z4972 u14 14) u78 78) u112 112)⟩,⟨⟨Z1053,Z7031,Z1053,Z1053⟩,(R (R Z2453 u107 107) u109 109),(R Z3994 u76 76),(R (R Z5066 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5380 u90 90) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1555,Z7471,Z1555,Z1555⟩,(R u57 Z3029 57),(R Z4706 u115 115)⟩,⟨⟨(R u65 Z415 65),(R (R Z5757 u106 106) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1816 u107 107) u115 115),Z7812,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,Z3469,(R (R (R (R Z4914 u14 14) u78 78) u84 84) u112 112)⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),Z6757,(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,Z2196,Z3780,(R (R (R Z4993 u14 14) u78 78) u107 107)⟩,⟨⟨(R (R Z1125 u88 88) u118 118),(R Z7096 u88 88),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,(R u121 Z2551 121),(R (R (R Z4083 u14 14) u78 78) u106 106),(R (R (R Z5150 u84 84) u106 106) u112 112)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5402 u90 90) u112 112),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1590,(R Z7547 u104 104),Z1590,Z1590⟩,Z3107,(R (R (R Z4749 u14 14) u76 76) u78 78)⟩,⟨⟨Z493,(R Z5805 u107 107),Z493,Z493⟩,(R u116 Z1847 116),Z3572,(R (R (R Z4932 u14 14) u78 78) u115 115)⟩,⟨⟨Z864,Z6814,Z864,Z864⟩,Z2252,Z3854,(R (R (R (R Z5021 u14 14) u78 78) u107 107) u109 109)⟩,⟨⟨Z1193,Z7189,Z1193,Z1193⟩,(R (R Z2638 u52 52) u55 55),(R Z4226 u112 112),(R Z5192 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5280 u107 107) u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1341,Z7268,Z1341,Z1341⟩,(R u120 (R u119 Z2860 119) 120),Z4418⟩,⟨⟨(R u71 Z321 71),(R Z5494 u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u1 Z1672 1),(R Z7623 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3325,(R (R (R Z4860 u76 76) u106 106) u109 109)⟩,⟨⟨(R Z620 u14 14),(R (R Z5846 u112 112) u115 115),(R Z620 u14 14),(R Z620 u14 14)⟩,(R u7 Z1986 7),Z3661,(R (R (R Z4957 u14 14) u78 78) u107 107)⟩,⟨⟨(R (R Z968 u84 84) u115 115),Z6878,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,(R Z2320 u46 46),Z3884,(R (R Z5045 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5332 u90 90) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z7439 u88 88) u104 104),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u121 Z2962 121),(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R u7 Z340 7),(R (R Z5663 u106 106) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u102 Z1744 102),(R (R Z7749 u28 28) u104 104),(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z3385,(R (R Z4889 u76 76) u115 115)⟩,⟨⟨(R u71 Z740 71),Z6735,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z2056 u38 38) u56 56),Z3737,(R (R Z4978 u14 14) u78 78)⟩,⟨⟨Z1067,Z7046,Z1067,Z1067⟩,Z2472,(R (R Z4014 u76 76) u107 107),(R (R (R Z5079 u84 84) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5384 u90 90) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1563,Z7497,Z1563,Z1563⟩,(R u57 Z3033 57),(R (R (R (R Z4735 u14 14) u76 76) u78 78) u90 90)⟩,⟨⟨(R u65 Z428 65),(R (R Z5774 u106 106) u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1820,(R Z7843 u104 104),Z1820,Z1820⟩,Z3498,(R (R (R Z4919 u14 14) u78 78) u84 84)⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),Z6780,(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,Z2210,Z3789,(R (R (R Z4997 u14 14) u78 78) u115 115)⟩,⟨⟨(R u7 Z1132 7),Z7103,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2579,(R (R (R Z4094 u14 14) u78 78) u112 112),(R (R (R Z5158 u84 84) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5408 u90 90) u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1598,(R Z7568 u28 28),Z1598,Z1598⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4755 u76 76) u84 84)⟩,⟨⟨Z515,(R (R Z5810 u107 107) u115 115),Z515,Z515⟩,(R u116 Z1858 116),Z3610,(R (R (R Z4937 u14 14) u78 78) u90 90)⟩,⟨⟨Z882,(R Z6835 u88 88),Z882,Z882⟩,Z2256,Z3861,(R (R (R Z5025 u14 14) u78 78) u107 107)⟩,⟨⟨(R u57 Z1239 57),Z7199,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u116 Z2706 116),(R (R Z4280 u90 90) u107 107),(R (R Z5199 u90 90) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16767 ok16767)
