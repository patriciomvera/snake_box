import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s18244 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 118753161641996) (lf 155659) (lf 155659)) (lf 66526426865737) (lf 3260743) (lf 11543543852)) (node (node (lf 55528357437477) (lf 118753161642006) (lf 55528357437477) (lf 55528357437477)) (lf 6778806307) (lf 3252619) (lf 819272)) (node (node (lf 1107989974220161190) (lf 972870983906312228) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 62129856716849) (lf 327704) (lf 1035927976699035702)) (node (node (lf 99740291233317385788735498) (lf 15569829956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1720444884563640414) (lf 105563585773596) (lf 1144037459110920268))) (node (node (node (lf 1812111379) (lf 118753162035212) (lf 1812111379) (lf 1812111379)) (lf 1558297154224209946) (lf 3391829) (lf 981879282807144492)) (node (node (lf 162730942472228) (lf 12348686358) (lf 162730942472228) (lf 162730942472228)) (lf 9076870068535266394278) (lf 123151744958475) (lf 119860995244116)) (node (node (lf 368669) (lf 999910174259494948) (lf 368669) (lf 368669)) (lf 679987) (lf 704536) (lf 9150666024534118629430)) (node (lf 7449747535) (lf 3449251) (lf 8486367050803601473564) (lf 128649974808662))) (node (node (node (lf 1269787) (lf 5368971284) (lf 1269787) (lf 1269787)) (lf 1826911) (lf 3440993) (lf 8855446056262632734764)) (node (node (lf 1417386) (lf 84667093221402) (lf 1417386) (lf 1417386)) (lf 1630363545429098538) (lf 704523) (lf 123159932829786)) (node (node (lf 4362477601) (lf 1044946175365038118) (lf 4362477601) (lf 4362477601)) (lf 8523817079) (lf 5771952152) (lf 8486511185782886891584)) (node (lf 6107619411) (lf 3244315) (lf 12885426216) (lf 2416082956))) (node (node (node (lf 2214846487) (lf 5369266196) (lf 2214846487) (lf 2214846487)) (lf 53332689952801) (lf 3441003) (lf 12885524544)) (node (node (lf 62126769446953) (lf 15569649696) (lf 62126769446953) (lf 62126769446953)) (lf 62129856929895) (lf 105559827677191) (lf 16643981412)) (node (node (lf 11953940561512800755778) (lf 15569911856) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 2039929) (lf 123151745466392) (lf 6711590984)) (node (lf 103367511432038939215151126) (lf 3178801) (lf 1053947873035026472) (lf 12348211212)))) (node (node (node (node (lf 188423) (lf 909820588183601164) (lf 188423) (lf 188423)) (lf 53332287234073) (lf 3457353) (lf 136350985551916)) (node (node (lf 56628003282983) (lf 15569551382) (lf 56628003282983) (lf 56628003282983)) (lf 195719848542244) (lf 3449251) (lf 16643981384)) (node (node (lf 136352328261814) (lf 122052099309604) (lf 136352328261814) (lf 136352328261814)) (lf 202317723467824) (lf 11543085080) (lf 1035927976699068470)) (node (node (lf 15705260235) (lf 127556905418822) (lf 15705260235) (lf 15705260235)) (lf 140204310388927) (lf 10469687324) (lf 1117009263874195540))) (node (node (node (lf 1243008891927830546) (lf 4697800724) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 122610245001371) (lf 3359063) (lf 1008900880974053420)) (node (node (lf 15704883371) (lf 130854232637462) (lf 15704883371) (lf 15704883371)) (lf 1108016365720846502) (lf 327691) (lf 128657088397396)) (node (node (lf 69823216672815) (lf 127558247759908) (lf 69823216672815) (lf 69823216672815)) (lf 2007251) (lf 15435874328) (lf 1116998268757803072)) (node (lf 7449862223) (lf 3178765) (lf 1008892084881031196) (lf 1008926170010091610))) (node (node (node (lf 14631010459) (lf 118753161674772) (lf 14631010459) (lf 14631010459)) (lf 69825498701911) (lf 3375461) (lf 12214403126)) (node (node (lf 1933485) (lf 828753601236353050) (lf 1933485) (lf 1933485)) (lf 130307900137643) (lf 15435874315) (lf 131956025983066)) (node (node (lf 1581246) (lf 1044957170481479718) (lf 1581246) (lf 1581246)) (lf 8523800679) (lf 131948912115736) (lf 9371954901322555981888)) (node (lf 14631469267) (lf 3178785) (lf 704552) (lf 12348194828))) (node (node (node (lf 6375596059) (lf 15569829908) (lf 6375596059) (lf 6375596059)) (lf 1585320401457250336) (lf 3309935) (lf 123158187999296)) (node (node (lf 1466419) (lf 15570763808) (lf 1466419) (lf 1466419)) (lf 69826438324327) (lf 1144030862041055239) (lf 136354877866086)) (node (node (lf 98531217821735768159698950) (lf 12348604484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 25233924184) (lf 123152013983768) (lf 136347495727176)) (node (lf 48934106603593) (lf 3424567) (lf 119853479051304) (lf 84666958954508)))) (node (node (node (node (lf 221195) (lf 15569649676) (lf 221195) (lf 221195)) (lf 15034163412) (lf 3375437) (lf 7822239236948668891180)) (node (node (lf 1491111) (lf 91264834125846) (lf 1491111) (lf 1491111)) (lf 61029808136231) (lf 3219847) (lf 14630469708)) (node (node (lf 12819259547) (lf 12348604452) (lf 12819259547) (lf 12819259547)) (lf 16175186156) (lf 94563771711512) (lf 1008906378532274230)) (node (node (lf 44535388872717) (lf 1071984268219891786) (lf 44535388872717) (lf 44535388872717)) (lf 140204243271870) (lf 126454307012636) (lf 1144030862041186388))) (node (node (node (lf 47832446984211) (lf 84666958954516) (lf 47832446984211) (lf 47832446984211)) (lf 999920078253801626) (lf 3359067) (lf 954857684774584364)) (node (node (lf 3020251173) (lf 999910174259494934) (lf 3020251173) (lf 3020251173)) (lf 16108036326) (lf 94563771711499) (lf 14630469718)) (node (node (lf 17114341567) (lf 101166210383910) (lf 17114341567) (lf 17114341567)) (lf 2023603) (lf 17046683672) (lf 8265096213702441074752)) (node (lf 62128917192781) (lf 3244303) (lf 9371927859933582409756) (lf 1144037459110953056))) (node (node (node (lf 15944730714125) (lf 91264834125844) (lf 15944730714125) (lf 15944730714125)) (lf 140202833862875) (lf 3506533) (lf 119858981978166)) (node (node (lf 7449485359) (lf 15569551392) (lf 7449485359) (lf 7449485359)) (lf 1071986469458690218) (lf 16643981319) (lf 126458870415456)) (node (node (lf 5033746499) (lf 12348686384) (lf 5033746499) (lf 5033746499)) (lf 7986798647) (lf 5771984920) (lf 5771984968)) (node (lf 1098999269854716114) (lf 3211559) (lf 15435874344) (lf 111055640625164))) (node (node (node (lf 35736342732825) (lf 122052099571732) (lf 35736342732825) (lf 35736342732825)) (lf 123709958095064) (lf 3457393) (lf 131954281152576)) (node (node (lf 34638307581975) (lf 127556905418784) (lf 34638307581975) (lf 34638307581975)) (lf 140203907735787) (lf 1144037459110920203) (lf 139653681234026)) (node (node (lf 48933703852101) (lf 130854232637508) (lf 48933703852101) (lf 48933703852101)) (lf 1121531563521933496) (lf 1117021358502264856) (lf 1080980466318344268)) (node (lf 66526963769431) (lf 3506497) (lf 100067101294636) (lf 972862187813158924)))) (node (node (node (node (lf 1207006483456303114) (lf 909831583300042764) (lf 1207006483456303114) (lf 1207006483456303114)) (lf 1794139) (lf 3178833) (lf 864785691555921964)) (node (node (lf 15436529831) (lf 5369102358) (lf 15436529831) (lf 15436529831)) (lf 131407277777123) (lf 3408255) (lf 16107044940)) (node (node (lf 12752076954) (lf 130854232637476) (lf 12752076954) (lf 12752076954)) (lf 974931) (lf 12885426200) (lf 981884781036519478)) (node (lf 1495239061920055308) (lf 3195139) (lf 139648446742556) (lf 1080983764853276758))) (node (node (node (lf 18143619768341) (lf 127553683800084) (lf 18143619768341) (lf 18143619768341)) (lf 14832853149) (lf 3490139) (lf 1053936877918928940)) (node (node (lf 26941055082509) (lf 999917870841004054) (lf 26941055082509) (lf 26941055082509)) (lf 1925227) (lf 589835) (lf 15704342614)) (node (node (lf 1581121) (lf 999900283486847014) (lf 1581121) (lf 1581121)) (lf 1108019663920054450) (lf 1053947873035026456) (lf 105559827857472)) (node (lf 12396716473473078771784) (lf 3162391) (lf 9371954881531346681884) (lf 16443572408))) (node (node (node (lf 14765236378) (lf 12348588052) (lf 14765236378) (lf 14765236378)) (lf 17047486687) (lf 3424615) (lf 131953610063926)) (node (node (lf 62125695688745) (lf 4563796000) (lf 62125695688745) (lf 62125695688745)) (lf 15906726061) (lf 100060390408203) (lf 139653010145376)) (node (node (lf 55530505183301) (lf 15569813552) (lf 55530505183301) (lf 55530505183301)) (lf 16712130743) (lf 1008922871206674456) (lf 116554004594760)) (node (lf 52232775720983) (lf 3522857) (lf 17046683688) (lf 15569420300))) (node (node (node (lf 10625612834976808796184) (lf 101165404733462) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1859683) (lf 3359091) (lf 14227767368)) (node (node (lf 11437512784544503480342) (lf 999917870841004064) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 139654084813034) (lf 1035913683047514136) (lf 864791188845625398)) (node (node (lf 1663051) (lf 122058139484240) (lf 1663051) (lf 1663051)) (lf 2007261) (lf 7084324429206577840156) (lf 131948912230476)) (node (lf 66526426882073) (lf 3195205) (lf 116559775957036) (lf 4563664908))))) (node (node (node (node (node (lf 548875) (lf 15569518604) (lf 548875) (lf 548875)) (lf 48933972287513) (lf 3293511) (lf 126455380754476)) (node (node (lf 1315075283132653602) (lf 12348325910) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 7181492323) (lf 3375481) (lf 15435874376)) (node (node (lf 136902151184567) (lf 12348424228) (lf 136902151184567) (lf 136902151184567)) (lf 202317723713616) (lf 105557411561496) (lf 1053942375476953142)) (node (node (lf 1786059) (lf 122052099571780) (lf 1786059) (lf 1786059)) (lf 1720444884563640382) (lf 10469572636) (lf 139646433263692))) (node (node (node (lf 3422724115) (lf 15569911820) (lf 3422724115) (lf 3422724115)) (lf 1558295504352788506) (lf 3424597) (lf 1008900880974020652)) (node (node (lf 1400875) (lf 118759604551702) (lf 1400875) (lf 1400875)) (lf 1071984270166999206) (lf 10469212171) (lf 123159530176596)) (node (node (lf 173727132516380) (lf 118753162035236) (lf 173727132516380) (lf 173727132516380)) (lf 1666396739890462770) (lf 14630469656) (lf 105558217130048)) (node (lf 5302214727) (lf 3482023) (lf 8633941003393546321948) (lf 139646433263702))) (node (node (node (lf 10404098780955983101962) (lf 118753161642004) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 53332690034775) (lf 3473761) (lf 1080958476085919788)) (node (node (lf 15839109290) (lf 84667764310042) (lf 15839109290) (lf 15839109290)) (lf 1630363545428901930) (lf 14630469639) (lf 14630551642)) (node (node (lf 1441187619047604256) (lf 972868784883367974) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 8121147495) (lf 123151745351704) (lf 8634085138372831739968)) (node (lf 5839151123) (lf 3277083) (lf 589864) (lf 91262015406092))) (node (node (node (lf 6375612447) (lf 118753161936916) (lf 6375612447) (lf 6375612447)) (lf 53332287299617) (lf 3457387) (lf 116561118134336)) (node (node (lf 11215908654132681343016) (lf 12348588064) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 69826572574827) (lf 5100863495) (lf 17046683748)) (node (node (lf 56630687899719) (lf 999917870841004080) (lf 56630687899719) (lf 56630687899719)) (lf 206716307161176) (lf 6711590936) (lf 136347495612488)) (node (lf 103367511405016791359471638) (lf 3211569) (lf 5100863528) (lf 118753161560076)))) (node (node (node (node (lf 319495) (lf 972870983906312204) (lf 319495) (lf 319495)) (lf 66526963769369) (lf 3490121) (lf 139649520484396)) (node (node (lf 56628540153895) (lf 101166210138134) (lf 56628540153895) (lf 56628540153895)) (lf 1603336999258325028) (lf 3473785) (lf 17046683720)) (node (node (lf 16644513974) (lf 15569649700) (lf 16644513974) (lf 16644513974)) (lf 132507192107241) (lf 864785690750451736) (lf 1116992771199696950)) (node (node (lf 44535388921925) (lf 15569911878) (lf 44535388921925) (lf 44535388921925)) (lf 140204310257855) (lf 119857237147676) (lf 9150566961834990714964))) (node (node (node (lf 47830433718291) (lf 118753161560084) (lf 47830433718291) (lf 47830433718291)) (lf 120410684874907) (lf 3408215) (lf 1053936877918847020)) (node (node (lf 1417261) (lf 118753161936918) (lf 1417261) (lf 1417261)) (lf 136905372803303) (lf 4832165899) (lf 131955623329876)) (node (node (lf 69823216672799) (lf 828755801064947750) (lf 69823216672799) (lf 69823216672799)) (lf 2007219) (lf 15704342552) (lf 1053947873035124800)) (node (lf 53331750412361) (lf 3195149) (lf 1080949679992700956) (lf 1053962166686482522))) (node (node (node (lf 1286173) (lf 15569551380) (lf 1286173) (lf 1286173)) (lf 69825498701903) (lf 3391845) (lf 12214435894)) (node (node (lf 3288719403) (lf 1044926383350136858) (lf 3288719403) (lf 3288719403)) (lf 131407411962027) (lf 15704342535) (lf 136354072559706)) (node (node (lf 1581240) (lf 972870983906361386) (lf 1581240) (lf 1581240)) (lf 8523800663) (lf 136347495497752) (lf 1053947873035321408)) (node (lf 1531272257522516036) (lf 3211553) (lf 14630469672) (lf 104457765552140))) (node (node (node (lf 6375596055) (lf 111056043720724) (lf 6375596055) (lf 6375596055)) (lf 1585320401054597152) (lf 3375473) (lf 12885721152)) (node (node (lf 3691405347) (lf 118753161936928) (lf 3691405347) (lf 3691405347)) (lf 110620845065368920025317422) (lf 123151745466379) (lf 139653412798566)) (node (node (lf 44535120453701) (lf 111063023042628) (lf 44535120453701) (lf 44535120453701)) (lf 136905775456441) (lf 1035951066443415576) (lf 1117021358502264904)) (node (lf 66526426882133) (lf 3309885) (lf 1035951066443415592) (lf 84667093172236)))) (node (node (node (node (lf 352267) (lf 12348588044) (lf 352267) (lf 352267)) (lf 16644776148) (lf 3391821) (lf 819749695953223724)) (node (node (lf 1884327) (lf 972868784883023894) (lf 1884327) (lf 1884327)) (lf 13208400242012121219142) (lf 3416479) (lf 15033172044)) (node (node (lf 12819194011) (lf 12348686372) (lf 12819194011) (lf 12819194011)) (lf 16175186152) (lf 1008900880973791256) (lf 100062269718582)) (node (node (lf 1495239061920104516) (lf 127557845057616) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 140204243140798) (lf 128653330300956) (lf 9371999948313946046548))) (node (node (node (lf 84022336846697872777953286) (lf 84667093172244) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 990912328639266970) (lf 3391835) (lf 8634031084182186917932)) (node (node (lf 24741897609229) (lf 127556905418774) (lf 24741897609229) (lf 24741897609229)) (lf 16644907238) (lf 12214255627) (lf 15033172054)) (node (node (lf 140200686117047) (lf 101166210400294) (lf 140200686117047) (lf 140200686117047)) (lf 1859795) (lf 105558888153112) (lf 8634031095177303195712)) (node (lf 62128917192777) (lf 3293455) (lf 8486511165991677591580) (lf 1144042956669141092))) (node (node (node (lf 18143888187405) (lf 972868784883023892) (lf 18143888187405) (lf 18143888187405)) (lf 15034212570) (lf 3539301) (lf 123157516910646)) (node (node (lf 7449468971) (lf 101166210138144) (lf 7449468971) (lf 7449468971)) (lf 1071986469458493610) (lf 16643981323) (lf 128657893703776)) (node (node (lf 55530505150531) (lf 122058139484208) (lf 55530505150531) (lf 55530505150531)) (lf 7986667575) (lf 123151745384472) (lf 119852807848008)) (node (lf 134154915848402) (lf 3227943) (lf 15704342568) (lf 5368872972))) (node (node (node (lf 53328528777241) (lf 15569911828) (lf 53328528777241) (lf 53328528777241)) (lf 15101313244) (lf 3482023) (lf 136352327729216)) (node (node (lf 11437260579116744491030) (lf 118753162035232) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 140203907735783) (lf 774704900767711256) (lf 136355548954736)) (node (node (lf 12101460473106039095364) (lf 118759604551750) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1121531563521802424) (lf 10469310492) (lf 1144030862041055308)) (node (lf 53332287348761) (lf 3522881) (lf 105564659515436) (lf 127553683800076)))) (node (node (node (node (lf 1207006484530044938) (lf 15569813516) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 52232909840411) (lf 3211601) (lf 8265006130714777223212)) (node (node (lf 26940786663461) (lf 118753161773078) (lf 26940786663461) (lf 26940786663461)) (lf 135805726957799) (lf 3441023) (lf 16643981388)) (node (node (lf 11946770586) (lf 15569813540) (lf 11946770586) (lf 11946770586)) (lf 974899) (lf 589848) (lf 8634058111277509328950)) (node (lf 5436465227) (lf 3227907) (lf 8264961085922410414108) (lf 1117012562409111638))) (node (node (node (lf 48929945346069) (lf 12348293140) (lf 48929945346069) (lf 48929945346069)) (lf 15101305045) (lf 3318163) (lf 981879283478380588)) (node (node (lf 3288702989) (lf 127558247759894) (lf 3288702989) (lf 3288702989)) (lf 61030076801099) (lf 622599) (lf 16107044950)) (node (node (lf 4362592305) (lf 1071957877524906022) (lf 4362592305) (lf 4362592305)) (lf 2040053) (lf 1080969471201902616) (lf 1053947873035206720)) (node (lf 1728595) (lf 3227927) (lf 11543085096) (lf 1476558860))) (node (node (node (lf 14765236378) (lf 12348604436) (lf 14765236378) (lf 14765236378)) (lf 17047478490) (lf 3457383) (lf 136351656640566)) (node (node (lf 35737416605737) (lf 4698013728) (lf 35737416605737) (lf 35737416605737)) (lf 16175177901) (lf 1008906378532012043) (lf 15435874404)) (node (node (lf 55531042054213) (lf 118753161953328) (lf 55531042054213) (lf 55531042054213)) (lf 17114783975) (lf 116554944118808) (lf 1008922871206674504)) (node (lf 48934106488855) (lf 3244331) (lf 1035927976698888232) (lf 130849265844236))) (node (node (node (lf 2617548835) (lf 127553683800086) (lf 2617548835) (lf 2617548835)) (lf 6913040483) (lf 3391859) (lf 704584)) (node (node (lf 105015777091751) (lf 127558247759904) (lf 105015777091751) (lf 105015777091751)) (lf 139654084813030) (lf 1053928081825431576) (lf 864791189785149494)) (node (node (lf 58829979623499) (lf 130854232637520) (lf 58829979623499) (lf 58829979623499)) (lf 1941725) (lf 774704902915325980) (lf 139646433149004)) (node (lf 53332287332425) (lf 3162439) (lf 11543429164) (lf 4697882636))))) (node (node (node (node (node (lf 548883) (lf 118753161674764) (lf 548883) (lf 548883)) (lf 66526426865689) (lf 3408201) (lf 128654404042796)) (node (node (lf 1368103) (lf 118753161674774) (lf 1368103) (lf 1368103)) (lf 15772475619) (lf 3408249) (lf 15704342600)) (node (node (lf 12886417590) (lf 4563796004) (lf 12886417590) (lf 12886417590)) (lf 202317723713584) (lf 4832165912) (lf 1080963973643829302)) (node (node (lf 1917131) (lf 15569911876) (lf 1917131) (lf 1917131)) (lf 1720444884563509310) (lf 10469605404) (lf 1008922871206690900))) (node (node (node (lf 1812127763) (lf 3221405716) (lf 1812127763) (lf 1812127763)) (lf 122610245066955) (lf 3473749) (lf 94564711465004)) (node (node (lf 10994466657705893576714) (lf 122058139484182) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 1108013067185963174) (lf 954848888546885643) (lf 14227898452)) (node (node (lf 1564735) (lf 15569911844) (lf 1564735) (lf 1564735)) (lf 2023669) (lf 15033171992) (lf 954868679756546112)) (node (lf 6375989323) (lf 3514795) (lf 8855301932278463594524) (lf 1080990361923141718))) (node (node (node (lf 85232590831888008332066826) (lf 15569518612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 69825498701915) (lf 3490145) (lf 1144008871808630828)) (node (node (lf 15839109290) (lf 972862187813208090) (lf 15839109290) (lf 15839109290)) (lf 1630361895557480490) (lf 14630469643) (lf 126458467762266)) (node (node (lf 12953567416) (lf 127554489548838) (lf 12953567416) (lf 12953567416)) (lf 8121147479) (lf 6711476248) (lf 8855446067257749012544)) (node (lf 6107586579) (lf 3293467) (lf 622632) (lf 93461307097100))) (node (node (node (lf 2080595991) (lf 15569813524) (lf 2080595991) (lf 2080595991)) (lf 1585320401457315920) (lf 3506539) (lf 12885606464)) (node (node (lf 11216124826914795126824) (lf 12348604448) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 69826572574823) (lf 128649974579211) (lf 128658296356966)) (node (node (lf 98530627489893313900199942) (lf 104465953226814) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 25233924214) (lf 136347495612440) (lf 139646433149000)) (node (lf 1777753) (lf 3244337) (lf 123151745384488) (lf 15569436684)))) (node (node (node (node (lf 581639) (lf 111055640854540) (lf 581639) (lf 581639)) (lf 66526426767385) (lf 3195211) (lf 819749695013699628)) (node (node (lf 88858040197222780681601030) (lf 91264028819478) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 195719848296484) (lf 3506553) (lf 14227767372)) (node (node (lf 136352328261814) (lf 104465953177636) (lf 136352328261814) (lf 136352328261814)) (lf 132507124990184) (lf 94562832187416) (lf 8634031089679745056822)) (node (node (lf 44535388921869) (lf 127557845057606) (lf 44535388921869) (lf 44535388921869)) (lf 140203773386943) (lf 123155772080156) (lf 1008922871475208276))) (node (node (node (lf 47830836387863) (lf 15569436692) (lf 47830836387863) (lf 47830836387863)) (lf 999920078253867210) (lf 3424599) (lf 1080958476085723180)) (node (node (lf 26941055131685) (lf 15569813526) (lf 26941055131685) (lf 26941055131685)) (lf 136355549880550) (lf 11543085067) (lf 136353669906516)) (node (node (lf 11732417495893667069982) (lf 101166210220070) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 2023651) (lf 16107044888) (lf 1144019866924712000)) (node (lf 53331750395977) (lf 3162383) (lf 1008892084881113116) (lf 1080983764853358682))) (node (node (node (lf 18143888236565) (lf 101166210138132) (lf 18143888236565) (lf 18143888236565)) (lf 69825498701855) (lf 3424613) (lf 116560447045686)) (node (node (lf 3288719399) (lf 999900282681540634) (lf 3288719399) (lf 3288719399)) (lf 131407411765419) (lf 15704342539) (lf 139652607492186)) (node (node (lf 4765294659) (lf 909820588183814186) (lf 4765294659) (lf 4765294659)) (lf 8523800631) (lf 139646433034264) (lf 1080969471202197568)) (node (lf 1531272257522515988) (lf 3244321) (lf 15033172008) (lf 4563566604))) (node (node (node (lf 6375858207) (lf 127556905418772) (lf 6375858207) (lf 6375858207)) (lf 123710025212121) (lf 3408241) (lf 126456722931776)) (node (node (lf 1499315) (lf 15569813536) (lf 1499315) (lf 1499315)) (lf 110621361574202983892762670) (lf 1008926169741606923) (lf 131957099724906)) (node (node (lf 48933166964805) (lf 12348686404) (lf 48933166964805) (lf 48933166964805)) (lf 136904835801273) (lf 1053965465221333016) (lf 1035944469373550668)) (node (lf 48934106603545) (lf 3309887) (lf 1053965465221333032) (lf 909811792090447884)))) (node (node (node (node (lf 614411) (lf 111063023042572) (lf 614411) (lf 614411)) (lf 16644833497) (lf 3457357) (lf 8264961094718503436332)) (node (node (lf 15436529831) (lf 4563795990) (lf 15436529831) (lf 15436529831)) (lf 13208400242012121219110) (lf 3359103) (lf 819276)) (node (node (lf 12752142506) (lf 122058139484196) (lf 12752142506) (lf 12752142506)) (lf 16175169768) (lf 1080958476085461016) (lf 1080963973643943990)) (node (node (lf 1495239061920104460) (lf 130857453862992) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 140203706269886) (lf 131951865233436) (lf 119853479051350))) (node (node (node (lf 84023517438318590189256710) (lf 84667764260884) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 15101305051) (lf 3440987) (lf 9371900847131911159852)) (node (node (lf 3020251149) (lf 122052099571734) (lf 3020251149) (lf 3020251149)) (lf 136355549880550) (lf 12885426183) (lf 819286)) (node (node (lf 17114325175) (lf 909828290939273254) (lf 17114325175) (lf 17114325175)) (lf 1859763) (lf 105559827677208) (lf 9150539929242110165056)) (node (lf 12396644407632502292552) (lf 3227925) (lf 8634085118581622439964) (lf 1144046255204073572))) (node (node (node (lf 10477894764999764770828) (lf 118753161773076) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 139653010940122) (lf 3359079) (lf 12214632502)) (node (node (lf 4228243495) (lf 127554489204768) (lf 4228243495) (lf 4228243495)) (lf 1062978719843958954) (lf 17046683659) (lf 131956428636256)) (node (node (lf 55531042021443) (lf 15570763824) (lf 55531042021443) (lf 55531042021443)) (lf 17114800375) (lf 131948912148504) (lf 128649974612040)) (node (lf 134155184283858) (lf 3408169) (lf 16107044904) (lf 118753161543692))) (node (node (node (lf 53330676293661) (lf 999917870841004052) (lf 53330676293661) (lf 53330676293661)) (lf 15101313240) (lf 3506545) (lf 139650862661696)) (node (node (lf 11437512784544503578662) (lf 122052099571744) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 140203773485287) (lf 10469212184) (lf 139654083887216)) (node (node (lf 1477229061188665412) (lf 130854232637510) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 1121530463204868280) (lf 1008892084880736284) (lf 123151745466444)) (node (lf 66526426882121) (lf 3547567) (lf 11543314476) (lf 3221487628)))) (node (node (node (node (lf 9961593105864873558022) (lf 15569829900) (lf 9961593105864873558022) (lf 9961593105864873558022)) (lf 1558297154224275530) (lf 3244369) (lf 94563100852268)) (node (node (lf 1333091880732508196) (lf 12348588054) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 131407277777063) (lf 3473791) (lf 17046683724)) (node (node (lf 532525) (lf 118753161953316) (lf 532525) (lf 532525)) (lf 811091) (lf 622616) (lf 1144014369366769718)) (node (lf 5436465223) (lf 3260675) (lf 864776895194464284) (lf 123152013983830))) (node (node (node (lf 48930482233367) (lf 4563664916) (lf 48930482233367) (lf 48930482233367)) (lf 15101304989) (lf 3375457) (lf 8634058105779951190060)) (node (node (lf 3020201997) (lf 101165404782618) (lf 3020201997) (lf 3020201997)) (lf 58830516477995) (lf 622603) (lf 16643981398)) (node (node (lf 4362592289) (lf 972868784883269670) (lf 4362592289) (lf 4362592289)) (lf 2007253) (lf 5100863512) (lf 981890278594658368)) (node (lf 5839167571) (lf 3277079) (lf 1008900880973791272) (lf 84664140333068))) (node (node (node (lf 1802397) (lf 12348686356) (lf 1802397) (lf 1802397)) (lf 1843297) (lf 3359083) (lf 139650191573046)) (node (node (lf 62125695672361) (lf 5369102368) (lf 62125695672361) (lf 62125695672361)) (lf 131957302050988) (lf 981890277923356683) (lf 15704342628)) (node (node (lf 55531042086981) (lf 15569829936) (lf 55531042086981) (lf 55531042086981)) (lf 17114783927) (lf 1053958868151468056) (lf 1117009263874179144)) (node (lf 52232641372183) (lf 3309867) (lf 1116992771199516712) (lf 91262015422476))) (node (node (node (lf 2885984291) (lf 91262015504406) (lf 2885984291) (lf 2885984291)) (lf 7181475939) (lf 3424627) (lf 14630469704)) (node (node (lf 1107989974287311026) (lf 130857453862944) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 139654017663206) (lf 1080949679992307736) (lf 864791190724673590)) (node (node (lf 58829979639883) (lf 999917876880851032) (lf 58829979639883) (lf 58829979639883)) (lf 16376496348) (lf 8264916049926136627228) (lf 1008926169741606988)) (node (lf 66526963769429) (lf 3211591) (lf 119858310889516) (lf 111055640723468))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 101166210138124) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 66526963769417) (lf 3424585) (lf 131952938975276)) (node (node (lf 56627600613411) (lf 122052099211286) (lf 56627600613411) (lf 56627600613411)) (lf 195719848542276) (lf 3424633) (lf 16107044936)) (node (node (lf 136352328261814) (lf 118753161773092) (lf 136352328261814) (lf 136352328261814)) (lf 1657386792661942320) (lf 131948911853592) (lf 1144014369366540342)) (node (node (lf 15705260235) (lf 127557845057604) (lf 15705260235) (lf 15705260235)) (lf 1720444884026638398) (lf 116558702215196) (lf 1053958868151484500))) (node (node (node (lf 46731190542357) (lf 12348211220) (lf 46731190542357) (lf 46731190542357)) (lf 122610245066907) (lf 3490133) (lf 1144008871808401452)) (node (node (lf 15772000427) (lf 15570763798) (lf 15772000427) (lf 15772000427)) (lf 1108016365787996326) (lf 327687) (lf 126458065109076)) (node (node (lf 69823350956087) (lf 999917870841004068) (lf 69823350956087) (lf 69823350956087)) (lf 2007267) (lf 819224) (lf 1008911876090298432)) (node (lf 7449731147) (lf 3383707) (lf 1008892084880998428) (lf 1080992560946430038))) (node (node (node (lf 14698127515) (lf 12348325908) (lf 14698127515) (lf 14698127515)) (lf 53332690034719) (lf 3514795) (lf 105565330604086)) (node (node (lf 15839109290) (lf 127553683849242) (lf 15839109290) (lf 15839109290)) (lf 131407546245291) (lf 819211) (lf 128657491050586)) (node (node (lf 12953567416) (lf 8191327237512327004198) (lf 12953567416) (lf 12953567416)) (lf 8121147447) (lf 128649974579224) (lf 9150593972437638709312)) (node (lf 14698586323) (lf 3440925) (lf 14227767336) (lf 3221389324))) (node (node (node (lf 4228112411) (lf 118753161953300) (lf 4228112411) (lf 4228112411)) (lf 1585320401457315872) (lf 3285391) (lf 119859653066816)) (node (node (lf 11216124835161333678120) (lf 12348686368) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 69826572574799) (lf 128649974611979) (lf 131956831289446)) (node (node (lf 98531217785703672605851654) (lf 104465953243198) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 206716307161176) (lf 139646433148952) (lf 1117015860944044104)) (node (lf 53332287348821) (lf 3359031) (lf 126450683002920) (lf 101165404733452)))) (node (node (node (node (lf 106507) (lf 118753161773068) (lf 106507) (lf 106507)) (lf 136904298930389) (lf 3342667) (lf 819749695282135084)) (node (node (lf 88859811084653856798556166) (lf 91264163037206) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1892455) (lf 3187075) (lf 704588)) (node (node (lf 16644571321) (lf 12348588068) (lf 16644571321) (lf 16644571321)) (lf 132507124990184) (lf 94563100622872) (lf 981884780365398070)) (node (node (lf 42336231399437) (lf 127558247759942) (lf 42336231399437) (lf 42336231399437)) (lf 140204243271902) (lf 10469802012) (lf 9150593983432754987092))) (node (node (node (lf 47832447000599) (lf 101165404733460) (lf 47832447000599) (lf 47832447000599)) (lf 999920078253867162) (lf 3490135) (lf 1144008871808434220)) (node (node (lf 26941055131661) (lf 15569829910) (lf 26941055131661) (lf 26941055131661)) (lf 136355549880550) (lf 954857684640038923) (lf 139652204838996)) (node (node (lf 12953575607) (lf 855785095410728998) (lf 12953575607) (lf 12953575607)) (lf 2023635) (lf 16643981336) (lf 954868679890862144)) (node (lf 62127843418185) (lf 3211535) (lf 8265123215508996046876) (lf 1144034160576069722))) (node (node (node (lf 18143888236557) (lf 91264028819476) (lf 18143888236557) (lf 18143888236557)) (lf 69825364451415) (lf 3457381) (lf 12214517814)) (node (node (lf 4228259887) (lf 12348325920) (lf 4228259887) (lf 4228259887)) (lf 1071986469458690250) (lf 16107044875) (lf 15033204832)) (node (node (lf 5033730115) (lf 12348588080) (lf 5033730115) (lf 5033730115)) (lf 7986798679) (lf 116553870311448) (lf 1144019866924908608)) (node (lf 1531272257522401300) (lf 3195173) (lf 819240) (lf 4697784332))) (node (node (node (lf 53328528793625) (lf 118753162035220) (lf 53328528793625) (lf 53328528793625)) (lf 123709958095064) (lf 3441009) (lf 128655746220096)) (node (node (lf 1499191) (lf 15569829920) (lf 1499191) (lf 1499191)) (lf 132507192090855) (lf 1117015860944044043) (lf 136355146301546)) (node (node (lf 48933703852103) (lf 118759604551748) (lf 48933703852103) (lf 48933703852103)) (lf 1121531563521933528) (lf 1080987063388209176) (lf 1053958868151468108)) (node (lf 53332287348809) (lf 3350935) (lf 1144040757645852712) (lf 84667764260876)))) (node (node (node (node (lf 1206988891270258698) (lf 12348686348) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 136354476007636) (lf 3490125) (lf 864785691287486508)) (node (node (lf 15436529831) (lf 4698013718) (lf 15436529831) (lf 15436529831)) (lf 13208400238163494748198) (lf 3383707) (lf 15704342604)) (node (node (lf 12752142490) (lf 15570763812) (lf 12752142490) (lf 12752142490)) (lf 974947) (lf 12214255640) (lf 1116992771199778870)) (node (node (lf 1495237412451287052) (lf 1071984269562069086) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1148553160883421374) (lf 136349911810076) (lf 1053962166686400598))) (node (node (node (lf 84023517546408279781031942) (lf 972862187813158932) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 14832853205) (lf 3473755) (lf 94564711579692)) (node (node (lf 3288703013) (lf 15569911830) (lf 3288703013) (lf 3288703013)) (lf 16644964585) (lf 12885426187) (lf 15435874390)) (node (node (lf 139650863194294) (lf 101166210482214) (lf 139650863194294) (lf 139650863194294)) (lf 1728691) (lf 1035933474257109016) (lf 9371900858127027437632)) (node (lf 12396716465226540220488) (lf 3277077) (lf 8855446047466539712540) (lf 16441966612))) (node (node (node (lf 1286298) (lf 104465953177620) (lf 1286298) (lf 1286298)) (lf 139653010940122) (lf 3408231) (lf 128655075131446)) (node (node (lf 7449468967) (lf 12348424224) (lf 7449468967) (lf 7449468967)) (lf 16175177963) (lf 100060390408199) (lf 136354475212896)) (node (node (lf 46734412161093) (lf 118753161936944) (lf 46734412161093) (lf 46734412161093)) (lf 16712130791) (lf 116554004594712) (lf 136347495530568)) (node (lf 134155184308437) (lf 3457321) (lf 16643981352) (lf 122052099080204))) (node (node (node (lf 53330676293657) (lf 127558247759892) (lf 53330676293657) (lf 53330676293657)) (lf 15101296856) (lf 3539313) (lf 622664)) (node (node (lf 11437512784544503578646) (lf 15569911840) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 131957436268774) (lf 85767678558232) (lf 139654620758136)) (node (node (lf 1477229061658452036) (lf 111063023091786) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 2007277) (lf 94568469331996) (lf 6711590988)) (node (lf 48934106505241) (lf 3178821) (lf 11543347244) (lf 12348293132)))) (node (node (node (node (lf 1543675923) (lf 999910174259494924) (lf 1543675923) (lf 1543675923)) (lf 1558297154224275482) (lf 3375445) (lf 94563771940908)) (node (node (lf 162730472685604) (lf 12348604438) (lf 162730472685604) (lf 162730472685604)) (lf 1108016365787996386) (lf 3506559) (lf 14227783764)) (node (node (lf 532509) (lf 15569829924) (lf 532509) (lf 532509)) (lf 811059) (lf 14227767320) (lf 9371999931821271629878)) (node (lf 6376005711) (lf 3326211) (lf 864776896133988380) (lf 1117015860944044118))) (node (node (node (lf 48930482233365) (lf 4697882644) (lf 48930482233365) (lf 48930482233365)) (lf 14832803997) (lf 3408225) (lf 1008900881242652716)) (node (node (lf 11068262641749675245580) (lf 84666959003674) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 1630363545429098570) (lf 14227767307) (lf 17046683734)) (node (node (lf 35738356162593) (lf 972868784883286054) (lf 35738356162593) (lf 35738356162593)) (lf 2023543) (lf 116553870278680) (lf 8634058116775067467840)) (node (lf 6107603027) (lf 3162395) (lf 12214255656) (lf 2147647500))) (node (node (node (lf 2214846491) (lf 111055641018388) (lf 2214846491) (lf 2214846491)) (lf 53332690018337) (lf 3391851) (lf 12885491776)) (node (node (lf 62126769446957) (lf 118753161773088) (lf 62126769446957) (lf 62126769446957)) (lf 1957999) (lf 1008911876090232843) (lf 16107044964)) (node (node (lf 11953868503918762827842) (lf 118753162035248) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 16577781943) (lf 1117009263874179096) (lf 123151745466440)) (node (lf 103367511432038939215151174) (lf 3440941) (lf 1008911876090232872) (lf 3221405708))) (node (node (node (lf 55528088969251) (lf 5368971286) (lf 55528088969251) (lf 55528088969251)) (lf 6778806339) (lf 3506547) (lf 15033172040)) (node (node (lf 1107986675685277862) (lf 101166210138148) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1974385) (lf 94560953106456) (lf 100060658991158)) (node (node (lf 99739700883462732043010058) (lf 127557845844056) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2089087) (lf 100066027552796) (lf 123152013983820)) (node (lf 53332287332377) (lf 3227975) (lf 123156845821996) (lf 5368971276))))))
set_option maxRecDepth 524288 in
private def p18244 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a6e1ae813307252a660ac828694af091452b831d06320afc4f7838094af091452b8a8c952f07ec54ac15b14652a4e2368308952309ec1438193151f105c2284a3984fa28e415f4a8d848a0872545c2e105060afa544c41308dd2a1e21481e093d70d6c4f54a8581020a32541c1af06052a064d1838294ff0574191c3231077109c0e5482f907620bc02787c894fb020453dc27d051129e60bd821c81ef0d4c07b49c786a600bc0f6802703c2271c0e64a7782f60b1253ac1c704650a6614c8338818b0b6c06243a18742126a539c245043d1fbe029804d0fdd29c61788310900301444004a6f848627ce219843f04cd060600980cb076505a60d1815102d227cc0c04a6d81aa01b41d84a6b86920e0a1f0c3e1090529a60df821e94cf26ac1b2428b84fa0a2a532c18d03161f32531c30514c30e8c245431b93ee087a07cc10506e503ce079831b01f1297e10d817e94bb01940128042803b002400e40e78602039a52dc2c114b30494051811494af10e424f843708ba0b8c15f8a55862e0e02529c37b00b129460978a4f81da0452526ca470492107c525c9a30701292613d8288948f06f40f381cc948b10ec2244a4383ce2906124849504ce111424f4a3f84760df251ec2e3070528ee16b837c94730a1c2098460946f0b641be4a239446065a51ac237038e0742519c42108960a1c18e81ca946305740cb4a2f837a10840e54a2d838e0752515c3f5087d28a622e82c4944f09044f04a25814e046a161c2e305850cae195837c944711542084a218842092450fc43f04c92876122822093b3004400a8079037e276421a4a1b87d6106a50cc48506cd285e11c8047045d285603b826a9427071c1164a11864a0df2507c0a705a1283605381149417005400983a89413121c2304195836206521c5c38b022d281e50189cb886a0f2e2438366877304c41c843a984fa0b1203cc1bf0445005e03c83cb002d00ce00489cb00660ee41d449cb80a6005a24bc285059d0fb61d9812d87da04b2249c23d00b9089e11380488037064400d4491867a0df2247c23f06f912260cf83ac89030b5c17882d285f70bec17c828505a90f2e1d583ca88ff064400c447d86760df20dbc3ad036d0ede1db839c88f305340b3447388620872238c44504c9038e066809b0172038a234c1bf02ae072a071c00f01c5118e06784708067018401940438022010a046c00b0119006e007801a808b00440224167801a059a00bc00f002d0596006816482d300340b4408f8016023a01bc009006d00d6004803482ff00540bf4019801e006222cc1b10325060600a8180889b122423e444789121162216c4890859101e244840687d312241f44413891211321fac49308250e6e240839a876b12041da43ad891e0eb21f9c3f507e50f661fa83d8888b111c2224439888e10e2213c447084d105e22384168817111c205445d88e6118a22dc47308b510562398414881311cc204444f88e6113a1cfc497073d115624b845c8877125c22a41238876048a1fcc43b08d10fae24883f8879f12441e7432388fe0c8a1cfc4790645048e1f58122800f0e7c003439d873a001a1cdc39b000d0dbe19d836e83af0cf40eb41d3867a074a0e8c33d03a1075619e81d486e30cec1b8437386760dca233c35713950f361e68078881f0b5c18a43ed88760fb21f7c3ef081d0efe1d4848f077d00ce00f803900650ede23383b693e70ff4206c4910819007600e89f3006906de20c81b6875b0eb400e4a0586da042223dc49308f60c8a238c13f01cd0f061dd83c08733001c00e847107310f7621d83dc875f0ebc00e4a038382090c10f4a0184861ec24ffc1bf0395029600980a4813b27e404e83d7091527f61b6810e93f714ac35480270b250f5e23983d6874b0e9421349f986820d924fbc4990867124c21942a185be0a824fac26713760d9a243c489090d0ece1d9801c885f10bc223849e8843124c2104495869609241c243e1892e12544f043d389020f4a1d5c491075503961f080e493e3268c22443ff864627c422443b1876200721f1c48107fd038e00b80e3075612441f143bb89020eea4f9c3bb09020ec21dcc48f07710f0e23383c287f7123c1fd447189220eba1e4c079003a11c41e449f1892e11e24f7c49908bf124c22f43e1803a0f84238c48f07590e8e1d1847093db090413949a78682269a4f5c2f3072126f610381b3137927a60e689e7884e0d9c1d2c3a509190e9e1d3849493cb01cc13349e386860d8a4f0c34107090e9e1d3848306cd077e1a7816303bd277e1ac833b02060dca4e5c33b139527761a0836693b7038418249d9884607324ebc34d07090f9e24b83e693ab09942108493087d274e0df81cc81ef00bc07b447d88fa0c8a211c489084527461aa8390939f0db413b49cd883e10c624b843093970aac1b743a187420fa407b49c983be271e20f8429892e10a24e2c0a90231270e1a981f3138300bc0f049bf87020c0c24a849708d526f61b182651377121c2448440937307a44dbc1bd039526d60988116877b119c1de437586760dd24d9c33b06aa0dca4d8c34704160d9a4d7c17b058526b61b2828913571214225c493089526a60bd8222934f0d941c189a58906268e24b849493430d140fc8366933f0ccc1978091054926761a383669337090c0e0821c933307bc0d6816302e5) (ReplayFast.packedGroup 6 0x2f3e0768bb8979b01045e5c0ed026a045a5e4c0ed026a04525e3c16315a12f1621a842d13852f0e21684348e3f0d041a3871e87970f2c5d54bc18476083c1374795848a1e525dfc9c30a5d2ef65ca86729777266c2fd4bb9815204525d1cbb706622e8a5dbc0a902352ed60d682648f3b093c3ce48019002165a5d9c0810bb12ec64d58362975f02042e64bad867a0b6c5604bab848a10d424d8a1d165f2cbc4f04ba9838218c25b0c2db0621299e5338a9e95d307c457449ef96c227bc5d04ba796de18125b3c15b154220ee41d84508f3706f43cd446588ca2d9a5d2c66d023a180a5d1c09105511d560ae815b0ea92e4e5c9866897430ba41a48380973f0d9c242844b154218825cec15d14652c8e0df827d06822c8c1228435086e10e4226845d093e03a41d48a5913c10a2613e89dd090a112c22f828901620ea25cdc08113592e6634e8b9782ba2d965b2842503952e5608e8608972704742ff4b918cce2e3e08e85fc971b182c08e8674971708142924b89804e14c25c3c5f90242161a5c2c11d0cd52e0e05183a89703028c52840bd82ba02f25bfc11d0cc12df6124838096f704842c74b79815229425bbc43b09052dd613d834313592dce04085d296330a0c1748b1896e302042e3422b84560ce25b7c11d0cdd2db608e85f496d704743004b6986aa0e3a5b3c577023a16025b2c44f153d2a3e1a18364816b0a1c05a8a8e95d708e45754b6185060ba415f48c585be0c42232c11f16c1105e06480a8817b11842328413082e231405e819696c704743024b61824217ca5afc28713562772547ca8f032d2c265198b0896bb161408f866096b70aac18a4b59953e05743304b57826a0d741c94951855625425aac1ad03252d4e0ae89b696732ce43784b5184720ca602383289447288c1c94b4f8a6226c432e4b4d840e082c2a244fb80ea13ea5a5c24313791e56124879496930d041e54b4788c2104c54f4a1f8866287a5a2c45508d52d0e1a6812707052d061a3836494531b8437b8a290dad2cfe18b8362967b04d41ae83969677109c2284223955e088a593cb2716172c2c24d4b39824e195a59bc597023e19ca59ac041166704bc1df4a2994522c8a598c48506d12cbe0928041022d2cb622f8b2b88da0c0a594c1b306052c9e1a482e507012c9604882a292a706cc342495186ae0a7a46bc95111ae09844a94b23837e2a32590c1e90d6527360df8079139a072a58fc12507c12c760ad8a3309092c6e12283e0887b10c421e4a2984fa28a421b49bb93760da258cc16305250e9e17183a6962f277458ac36316270d1435f4b1182b626e2194c22f06520df2587c595023e19c2586c599023e19d2585c48713f12c2624289dc960f160c08f865e960b19ac581c11f0b1d2c062c38aff823e198a57ec593023e19ba57dc1fb03ce19ea57cc07709e9051e085814695ef0d541c94af593ba267432e4a0994120b12579c1fd03fe14ba568c34915a12a460ac8a9094db002c5364a4d86962932578c2d907d5295e1718a56938f06f44e34aed84722bb21efc23707bd053e0cd814e95df049c4eb42cb859602a2576c04704612bae023822f066e046a56fc1b104c9288e198811487bf011c56f4373841e0dca05fc3df099e02fc57584b9002a003c16c84c7099a12f40ac8a2314152bae25680dd09512ba64e5899a87bf005400782d7099a12f42638a0b08ca105c5758196817f12a457484cd05b202fc25684c7097a0f7c040841315d60a32574cae908c2104c26384bd04fa0a1c575c159097102fe007801305b212b42638081017d2ba650584c695cf04cc01b4ae581022922571c44b07a92b861c68256918b05741454801824218223f8c7f1100223122f1c15d02b6178a56fc1c7045d0e9e1a083a6829f053c0c5817e95bb0b340c24a1b8ae615dc040858e8ef308f456543eb814e030a0afc171032206740a68a1b0ef20ff41f183eb083a057c0ff81b4943705c40c881ed03e6057c50d81b495b707b40f981f90f1d2aae1a1827b15560d921d3c3a707012b6610c825295af017402443dd845201220c0c0a507ba060200bc053002d1fc6029804d0fe10fc622283f08033014c00c42a786c60a9c0ba4ad594c20c0a569c48b06d1023603d808c95a30b941494acf85ca049c5354acd868a0d9a1f0c3e113f12b2e16d837c95930d541b74ac785ea0e42460c047077d1fee1b18401873e120a1dec40107c60ef41d8800100690a9e205848c85470a9c19682a28fd71fac46080510ff51fae029804d0fd52b161b483a513712b0e1a08380958308dc1be4abf888a099a55ec35506e12aee13d8286932f0d640818370931f25244c78291132d2ae6525843c956f0d641b84ab5870a11c424f4ab3808e0162558c47f13852a5e09881488f4f08e41be47a5952e287a23fc42908790efe0768116808b01a4028821b08fe0efc0224799847201723bcc14d02da059206bc07b01ae023a022c02100a2011201bc35d072100960328025006d1c561a28347067e1c543bc879904a204d41c94779868a0d1c38a8135068a0c6419f834706861e9438a839105be0bd407687a7022a045c05180410ef226a44d78aaf88ba10da556c5270b1e009c3524aab890a112c1434aa986aa2744185836e954f0bcc552c35b071d2a8e1ac82b106dd2a860ad8a9f84fa0a1a54ec23d04e5)) (q (ReplayFast.packedGroup 6 0x6f41218a0304fa0d4c5f183db150210d40aa8031084611341db8a4698272d8c5ee8047008230e4350869f03e2280c21a848717b2304a61cc1ef0d592d8e5b18b92880310044ce4b9586a60c8a5b1c79f18722e5462881fd16c62f2c0208369090a10cc5fc8a0317212d8e5b18bfd18a204742fe85fb15d32ba40bd8b7e98a307f40238bcb023a17c42fd899d037a121421081cb02ba2dfa5cacc3903de2e52627c5f30cde19942e08345189302046024c398f3e30640fe866f0cca19840de8b96983307bc3394c0586c626ae4d58a7a97cb270c214848297c70d4c0178be2951b0d4c5464be384862a025ddc15915552c861ab82ab06e12a360178a819776087a239c473089124861a98b208f032a0423541ef83de1e0436948b1824a0c6a3c0ca8d03de248460282550d8206145bc869302f622c218dc34b0382093c18d83848eeb1dd412787809743094c57b4a8d808e24845ee8c1894ab041455e492183de2e4a3d2ca850ba51c3e0fd87a48737102c22841ef873607bc38786e318921e543618b790d6a1b7432a85270382270c2158433151a05ec34a4887808e2eda387c39b16f207bc62482550e1e2e844908b79048a1ae430286570a5600bc2e98081110d24865bc8ba116f20914490818514aa02042fd85f70be22f942844a558b8a29545f1492196f209140c28921187205ec3474c39910e24840bd864b005e14725d0c6f10d7e1a740e0817b185630e2594c6070102175252ac5010b7e00bc2e447979766182a387c1ef189209543668bf30d8e1c3c36485fd0f2e1b145d08499089627be57285ca8f2f17f415585cb010224a2387c6cd17e60b8c387849d07462ca433e470f982e1c3a38dca5505810e6e5b581ef07361c6c3cb8b7f189e091408e8ba717f22fac0bd89ef1336180c21c843308ce127c21f81e5027b125409e82668f2f19d43308ba717f209f40bd834b0382266c21a84370872113422e849f01d20b1452c84948e3731245c8439b83de312438d8797023a0e6c302479783de31245c7871b8cce0e6c337438788da1264182813b070d1c3e38d87970e1e0b8c5e78125070d1c6e1a58495070204941718bcf0e35313e08e860a989b0d2c1718ab99572099a625c34b069a193a3a7c27d058119163a7811d0c8931260f78c199832311e12c8a16988b02042804c4382b627fa611ca8906111e960d987a498230a0c1a882e117ab022c14a4bbb97860782548caaf057d07be0f78bdd008e30121edcc2314d107be5b58ba718220f6c5fd8a9116fe05640d6811d172217e40238239038e0f7c0f78bf894eb08fc0238a7483df08cc12081ee945728ac0c94a918cc6199c330823f038e0f7c02381ad02b208cc120866503df05e40f78bd487b70f6c5488b7f035a05640bd8193082210c408e8bba95232db41edc65f0676198c330823f035a05640bd837d1522064c16e866d082a119c553844307b52dae5b5866a986f06f45b24c118e7e2e4461b8b7f174e30445b64c4182b619da61bcc370cdd2e0e228840b02ed27360bd815d13fe2734212804108ba2e0c08d4c3f86aa03e239fc04704723064399c185046518f639f811d0c7918ce399811d0c652f160e08243178a280a61ec15d13fe2cec146463b8c76047439e48b18db2194c3598525005e093c458430781ba0c1a61dc1af032530e635f85310cba2fd44e14c378cbe30443304b21837a0c8a510ca210eb207cc29f475f96421d7c0f68542986b270c2844c3383621a3a618c345140d30be101867e87b707941ed4c2185be09045b4472b98420992315c62b023a1caa558cab104c930b61ad839098572f0c4cd4a5b860a11b452d846a98530b8c5314c27890e2eaa52dc45f1346296a510c1ef0412155a4dcc1fb144226e2612c157035a07ec4eac9d513fd308e21a842313fd308622284749833011c60c4c1f8382090c4e14c1d85c62d0a60dc0b3032d306619b8bb68bbf037c06e85de982f0b8c1a68380982b055c4dc4a5784822bb21edc24104c90ede07583b700510e6e5c68a5716fd029603e839b07b60292609c99d0c9930460df817b03f6055c0d681cb0326279e20a8424878708040ab89e713fd0e7602183c3073926a60df89a8981f06c4606c2e306052e2e0df8a7295b707f45c5473181ba298a392c7250e611e7e2fc878f823a198a392c2070e491c5e24a89d70e2d1d9e3b38af317d2157c56d87888ecf1e3c5c587668f1f1e143c781f50eb51d9e3b381e90f3d302e0d881b30ced302637882450d8d10f60bd843c980f1b2c0f886b0980b0d54601c25317ad300608e85f097ef1ae4295865717ee07044e14b7f96fe17da5ffcbed0dae1af40f9852e97fb0d1c1a2864e97f717d408e865e887b099421e822097f317ec08e866497ef1b1c12186b897eb2fcc36682430d7d2fce12482450d612fc60d78ad4879705ec1e54bef8b8204742dd4bed97d22f9a5f5c607023a19c25a5c34516952fa610581f1040e15025f3cbe703f208343af4be78a8607d42b046fb868e0d1437d4be5805e2f8e0bd88b097c304c40a34bdf86aa2f5a5eec13113892f6e1a283470e212f660768bb9826a2ee2165c11505960ce25ebc131072529ae1718ac294af05ec52b4a1f8486287c4cd4a5b85060ba452d8a6a97ab064c51582648a8f082c103854697a701044d44a6394c627e25e8c2e50605) (ReplayFast.packedGroup 6 0x55430280b50bf227345b3861c82ab05540be81bf03821e1a0bec6a90eaa072c08e84250bc2113c542415582aa06fc0e0811d0e5d05563c789cd023a2d9c391406780ce2e4205ec15b0ea502d60df8ba8816306fc0e0878880cf001c02fc251030a2bb2003c0070d9e001c36e806701620cc4074833700be001c2538c03169a1b0c37186b506821e541b381c1090a120c219845f08f6268c4cd82bd05761c6a058c067110e017c0038b4d0d861ad41a280bd0486070416286e280cf001c5b5405f89a2001e00386d300be019c0038be680bf017c03380070bfe055436c405f80be001c058833118062e4a058c007008e2f745c9406783de1b5c003c1ef0162001c2a3857104121daa003c0b100be03b40f786ef0c0a019c3788007181204740c0866e800f017c05880670de207bc3778007047e0cdc023823302f2277424283f50d0a1a5c0ac8b5480cf02c402f86050662019c08e8c030cdd019e302804717ba2dba003c0b1016a001c0fe86a8800f017c07680b50162001c38f80e90096133426586f10d521e643638c09037e2bd42428483084210cc23d89a3039a2e2c13f828113c20084033839c82531a2c54c869c8163017c0588337094e0fbc13e80ed01d22ff409485fd0bf617c45f481c1080104a602f83370162129c1988c0317ea03b41f78bfd03de130c5f4817d02521972261cbfd180e12a662485ca871b06fc3fd40b181620fbc02f80ed071a17f42fd81f113950e3605883ef00be03b438b84c28163017c0768337188e0fbc5fe8bed00be0cdc0238a17047208cc0bc824107de03b419a89c5071a2e8c5d289e3180a1214246845f088a0ea413380b10be601dc2844221857e2abc11043ef83de017c07480ed04fa0fbc19b84a70cb61af41a986cb0486070423d842b177d129e0238bdd188d0a9619982a4836f011c08b415586820552075c24f036d017e02f81ef17fd017e02f86d301d6017c2ff86b3068a0552075c05f01d510be1a5802f15de0f2e21781e0874f2c2c53542c5836e0d9a02fc2c517d2017a144c1bf036f1214241843313462cbc10f405f858a0a244f7805f0d720d141b386b90432121424184330852280c59a8bf680bf017c4f78289058a17ec1a280bd0c160d8c0db85f6817b0d1405e405f85120b1402f834118920f2c2e241b782f6309a0c0c34102fb291c1b3405f93de0a24162805f166601045ec87190d7d017e4f78289058a2ff402f864f0cba02f651489b480bf0b145fe827d13de0a2405e8129136a04c402f8041022a27ac50380a30d1e1adc0bd8a0913c504a635f8531169e07045f2405f80be08fc19e82dd06f902f610c824104862fd4290813113620e5408a848505be028c22f874e80bf27bc14482c503020d041228c49017a017c2df40bd966602f42e3405f848a0e9c1a081290b8e12a42538b23139a05f402f8366825309f45cd405f890a120c246844b0866268c2228aa117162784133826500be04a40db4a478906268c4f08147824a051a514c041140d27be16289ef0416142416289ef0416287608e851893df27bc5d340bd808202f24fbc66308962d624f7c289058a27dc4f78bcb143a010438c85fa93df2e345fc89ef063601045db4a1d823a313a4fbc289058a1c5c4e549ef824a045c0208718939717ec2f8824303822674241842918691c5e5fe811d15d21992238c691153219f2144c717058a07bc4438c0713962fd436686c704fa17f4348828913ba2d7c246818b08e1272e36385fd02622f6408a865101462674242844b08be1d3c16f839106b627bc36249ab892a2d2424d4737950e120a38bc88717210f6e0bd8a1c858b0fbc5bc873703de26ac1ed80410d7a0c6c5018125086e045422e80a305890f6e12281170236049405187170932117c162c6ef04fa0f6c16249ab87de1cdc0f789ab0082196c35e8bc50a5d26ae4da86f68e6f07bc44386ca8e3307c46184713851605ec2248431044118d60bd8baa830302d400386350de2182c0fe8bb3030118d600386ae889b1cdc08e8634816b13440f786d703de182461c80070e2603b4074833703de1bdc0f786ef0cb609f41a680b50d9606fc122844d086a0f6c10e40b583de1bbc13e8047047208cc0bc80b50d351c4e1f78c3903de001c44386ef03de1c4c52880a313561b2a389c1ef0dee07bc32d86cb0e3201043898125022a028c4d5c3db14511c661228117024a275c24c842115e6310c34443ef83de0fbc3044713848a2e2c4fb89d6800f001c36789ab000e272c5ee8041008e291c5ec81fd15021c64618871295030d1c3618a070d69291e00386a49397001c3008007170926ae00384d183de1b82261c11d0ccd0fbe08e8c1887b705ec34d43b785e60c3a1cbc44f15a502f64e58a68816b057405e80b50589069e5a3874e830326ac1b4417f84820b7c1cb403181960602003c0070d6600c45ec800701d607ac5ed86d30bfe05565d78c0481d707bc36b40318d46001e5b18c13006207f45ec8bdd008e01040988bfd000e1ae4358827d037e2864219845f08f6087c0748241022a0e54011c0a305be0b02003c1fd140e1b1c328827d037a07f409884c3098a2674242842108be11ec52381cb01d203ac011815d02aa045400380a307de0b0416281a702fd00c66098b6317b22f74023804103de012c35e86cb09a61344377865b15e6))) (q (q (ReplayFast.packedGroup 6 0x6f44e44755838229e23a9c2e3058108ae115811a87a30b640538119022a0cd41ee82d4879f1e3c3a9875481070f441e780828fcf08fc0ea479b85de125a3c7c0530ea91e2e107836e8f1325044c4829113211dae3b58051009a1fe23b5c7e900a622fa3abc7570f9d1d8e3ea8837009e210a3aec831009e20f23abc83f009e20ca3aac7f7009a1f9a3a9c05111791d1e42287d9009e20e239fc05300a2231a39dc0810dc118e631c83088be3195404085f0892308ec24845b3853a024a2d0c2190091167e01c87c88b370b6428645758b6613e403b85a089ef149429082490a610e062cd8575011616ca176c2ed00ee01d427b42ed8a6601cc2cf41a98352068413242e783520bb2125c2e704960e02133c24304cd0e961d28acc8e6f07c44d541cf804e073a39ac24104591cce11c847c8e5f06bc0ac872d86062a24143445d88ba269a394c2e314ce0e34393c18b06051176092814487db01b40cf83ec81871174061457185c615c40a44725965a0afa391c1e708b2279c4db463183d618c20d1c1a302a2059238fc2f1061d0e86142862e87170d2c1d0849483870cc419780470716285a00fc01f0386078238dc179059d1c5e56580068e271cdc566470d83fa27d2144c24505111bfe182863994c20d92319c0ed1419030e3a780a3018518c64ee8a2f090918be16c8a0e81cf03440734233847208ca1dec0090779184611a86108c57305421283a30605187e16f83028c23094413945e1848a275a059c5c70b86055c2e240af815e252c40780b3120d02be05780ad0172202a057c805015e24022b8c125134d00d606d80a0800300d400083ac8acb042c0a540b181621e6c3c542fd85fa0c4a2afc55f0a7e082c3ad455f840a07f42a1455d80ee155e0d6826a8a9706b40bb45478a8e1ca439a81fb0e8d151e392820103fa1c9a288cafb1441143611e847c89a30b6423e44cd8d3206b434344cb96162b0a261c2d9095308f41be44a785c626fa1cfc39f147904a609d89a6816b04a405a820303da1d8a23dc127134d11c610686788863080410685568823104430f820d0a2110460fa81f90a190e760f482030a4104a63c4855f03ee1d7205ac54b03d21592033c0b500ce0c8c39f8a9717fa04a41b384850906112c214839d04fa195c20886c6873b2ff4238839d0c962a64324439d873a2a6434780bd0a3904a6378827d176204a2208c52b017a1ae21cec51b017a19ea033c00700ce02d454b8411041e0e7437786090d7a1a2434d86f701da2ccc0ac888700821b2c12785d701021c4a1cec0b5000e08f4033833d06fa2a5c10786ef0d7a14bc32d869b0dee10c41ce86ca88630d4c0e0817b049e02f45e1821c816b11ec0768431016911ee05a847b17f62e9c58b8485089609f40948a99068217dc62485c488f72ee4218444d8cbe10e613e8a9888632e9c5fe8363090a112c13e8b7f15322fea119c0470465104600383ef847a09da1cec04714a502d603380b5000e08f40eb438d84fa0afa05ac00700ce083c5de406780ce0c8c1c680b5073a1aa438f8363090a1d54519439d816a019c1b08be0817b093c05e438d84fa001c03380b507de03a40768a97073a10e4208860b06820e345cf4411889a06fc13e8431037e09f432e84110d3910e654b84390bf110c61a087fa87df019c05a8887152e10c430583410bf20fbc5cf4431952e221c21c844d08620d0462489cd0b8910c64438a97087210c4226c6cd068212a221cc6af068231242e34431837e2e62191c12f02910a2e092814880cf2e9c3cf806701da03a405a828b04fa10c45bf815d023a17f42f881bf068e0c8a218c6670c8e19840df8411868e29fa200c02f1145019e5d3879f110e019c2fe83ef939a17da033c11d016a019c5c6834106ce27dc242439f94b21d3a05ec1c1138102d600380b501d203b405e8bbd152e1ab41ce839e839705740e5439f8d361bbc32d86cb0dee057413e81bf069a0c8a1cec23d15650aee0828370817b001c11e80bd00b204440a440bd974e001c11e847d05ba02f414580ed01d209f43cf8b91037e0aec6258323057b057462042bb8d3a1afc32e815d17290a2e19b8007047a011c39940bd81da03a419b8007047a02a415d8187017a1a5c35c86a90cae05740de8353064609ec37289eb0222016205ec337057603b4074827d051602f40df8b9718822d9205ec6b10ca202f4490428b84fa1a3434f864d0bf21a8433c835302f607040ac839f129a1124208828a8577094450b428b98360a2a13fc44b1655060617189da816b02d400382bb16f22edc0208047057a09fc0df81810eaa27fc20f8431043e090454e4181939a1a7434781bf049e060213fc27f0d3e1abc12781c1073a087c21a841305162dc42fc439d8d1a056433c42bd8d420af436342c586da246a15ec6b1017a30da15dcbb70082011c15d86c70c661bc415e873b023a18e215ec1bf049e087c21a842313fe0574315427f84fe1e4a15dcbb7008e2e4415d82c50e5e047431842bb976e010415d82bd058b27345bf42bd857a22c45e742bd849e0704331821f0872127c577811d0c210aee22689cd0e5a0474317428186960f2c1c0427f8f0e1c342ae824f03df070454641cb82b61d5a0c0c21f086a108c4ff815b0dfe2a3429e417d82b22a1205ec15d0179055644e836d115902d654b806780ce) (ReplayFast.packedGroup 6 0x10020bac2cd04ea1a5c342851102ea1aa410786ef04e61ae41668aa70dca1a140b1834503ca0a9a0bac1e5059a09cc55386e50d2e1a140ab86b9182a058c212840902e909ce29586f104e615043c286f10d2e1a1410183c30f021bba1e1c6f104e6150419d875a84e70f0c139837b085509ce1e1859304e61bbc19d86970d0a0b341be8a3f046a1aa4363802702ae080c4ff841f0852181435c834b0e5a02f45bc86568e5b059c318c36d0295181643a824f0d7110ae2c982730dde0cec31843c3859a2a72139c68504e60f0c11d823d0d5208042c98121085618121e1c2730de20b3413881e50e5909ce13982cd0d2e1a1455386e5068608ec11a86a907861b1a139c2cd04e51cb639686850dba1a5c3fd87848e5b1a1416d86dd0d2e18140ac87c10e5a121422587a48f830dec166826f0dba1a5c34282cd154e1b9413d8a99089e122c0f289e28f7f05745a987bd96760a1a3ddc0e10ba51cb637883410e5a0d8a215c2db08561e1624886a88eb712a457e463182422b2c302451182b21b72215c6850de21e0434b42cd8d2e0b34354868502ae10ac37785110d8e094437886310d71144616686a90d2e1a140ab875b13fe109c246842b0a221bba3c0c7fb0db91d6e342842b0dde1cb6106852a859b08ec19e82cd06f910ae16682410d721cb410786a90d0a10ac15582b5061a1bc416f8781083e1d6a3c0c34b149510ae35c872d041e1aa40de868503ca090437281df08561d7e210875b982a1a5a396c6850dba1ae439686968eb3047c2c9472d88ce1b940b1827b02b22a64228840b0a5615660fb8174859b0dec16d86dd0d2e18142ac86b9059a1bbc3428277041e1aa45888425089e05f42e942cd85b6181434b86dd0b3e1a140f286f10d720d2c0ac8b730599167e1bd82768b2b08043fd4559952e150616d8ba68a232b3435c45058c0a048400385928107026c03d80b9010512ae04086de84ff0b8c13f8a9e88f31e04181443188f207d4218447988f207e4102875888f314fc0f5854088c714443af875b0ab207dc3c2412f82620bd44e840e7820603b409780e686eb083c1ba441d888e0d4220bc23f00b9100e47f890d01e2220a1f2c29d012d0f8e34083dd8cee0f060ae8678877b164435380270a510eee60b89f1153d0ede171874e87270d6c1c941a5834a297a1d8c803031e23b21d7c24515710c2e12289f3043d0bae41f86b285ab06b45158556859b2ec414642b585560eda140c34b16fa0a04526849f00722afa14dc1b10605098e36185cb0bfa2b9436241db85e20e420d1c2ef0741059e16d831482cb0574143414f8d56009c2ca40eb8d42009c2c540098012003441440e786b203f206bc27b0e5902b60e080ea800b07ac5a9400385b2029c16a40018fb21f3c00087db0f8e20bc3e987bf0f760184004819d01ae1f54001859f0f9a1f040b5800507620f8c056819a800b12ac04d85b30f85000e3e987bf029e1f443dd800303ba1f5c00280110f7a0f74114849304a500163df87bb0fa61f1c417819d00c200241d883e3000a14140b382eb0f8500161e087d280071efc3dd87d30f8e20bc0ce806100060f0400240038f8e20bc3dd87d3033a1efc03080030782059206bc19d00c200f40b781db0346000c00240018f8e20bc3e987bf0f76018400481a106021f3c06b87d5007a098c0ed800081af1f3c3e980e70f860bac06b41a3807a05bc03081db02c9066e0ce816b08f1039e3df814f0fa206740b387c708060344180809307f20a3c14d40d78f9e1f640cd87c305221f0406b83d307ca039c09c89fd0f91066e3ec819b07ca0f8c0b3c19d0f9a05ac0a68093051e059a0cdc3010f7e039c23181390f961f2407d8a04815b0a3c3ec836d056a1f1c14780ad0f82026c0d140ad8f7e0ebc3e0882f05fe0a3c3df814f0fa2067400680ad0f8a066c3ed82910347024c3e1419b86160b3420b40ad802602b40724165877a0592000c41d08320eec000414f878200340cd80150f8e20bc0a783af0761053e1f181a3029e1f5c0ee87ba829f053c1d7c0610f75053e417800d002a066c1d7840d075a1f3c463825d0f9a2b640a748c7833610643e68a6502d606d2417c0cd01a21f0c2d987da878305ac3e642eb81361f0214dc2eb05720612012c0250782297214cc29b0531157e2af8adb041a081c2ac478d840a082c3c643cf879e20ba45fc99d0e3922f62848577004e17e2435c1c10fd5218653288608f731ee4435818f0fa51ee60c8818b0fa1098e0ce826302de06e200ec1070f71001600e83bd000a0592458cb890b311fc60d8826a839b06f40f581cc8ec71fc43b147eb82f62a4410e42fb85f60b4a3abc7eb0ead228e16d847c910f0d145d88a9e84bf0d541208393024a097c0a1484582ba2a7a0e5c1cb0d5920fe61986ba907b173436780810bfd20de0238b329067147c100851a8a9f05642a743ff814e29421fdc3ff050d023e066808e87ef0fec1fb4223844205ec4d7831d044508860bd822085a30b6414282d086a30d445ea471f85ae1c7a393c2e10e4e2a2a247c33d091d20c65198a18854303ec0484085810a0a82407c2f515cd202e0d78308900b308c14647fb82ae2c221e5c33d15810e161a583cb07091fe60de834b092a09240f383ca8fef08d411e804888e706fc13e815d050e05ec23947e9954208045d8478f936e)) (q (ReplayFast.packedGroup 6 0x2b7c610829a8eb305741668317063220ec1434145973a2862099c103026605123a1c18309011cfe0c1835288e705740bd8473184228e239acb9d16611cb61ad8ac685930cf40238a750f4e0b2408c4717866e08ca377c23505e20b5c50886ee8e1b2bb45a882c915d509c611b820f04a209c2378c2f507411bbe128838e8ddb2e74236439597ae0cbc0988395144608d456e822c8dcb0bd455246dd97e20d8a369c8cf122a098448946c79476001a35cc1ed136d1aa611b8a2c8d2f08640c143f183ba224a0a1c3f102851a160e081e08cdf244447f829112310cae16c832b1449195e5bd86008c57071c024461f82f2266a302c23f03ad174e15f830280a30d74003804f826a076a026c04d00a2013c420404d800201343ff45af8b5e16b412785b88b6b0f8c35281570d2914ae5fa852b0d81168e47b8823006621ca1fbc987131a05ac4c94161832205ac0a6819b07ee05822c9c00f002a1fb2112c22503050ec61d888f0837308ec0eb4045915a22dc3f2887b105a22ec02288b28343068418081b8804704d45e48023072115b609b81148aaf2bc423245418306000a29cc159187514ae36c824f0d6514463ce87b0857f062c15f45058262045227ec99d134a2d0a27dc02f0b11053e0a7852c893f09ec54c4495892a30bc3514495841207fc33c446983620c2222cc1fd13a5110639f8803009a1fca218c8b10d5d03ae0758522885714bc2cb80270d59101e367858f00ea19aa16ac2d50e8616d4038856c87d315bc29d807509f90f960d981af0ef90f361a58b7c87870b6c064439b846e284a1a9c2d70f3502f61a580bc816b10c405a42298452094a16ac2d500e601dc2d142d589f614e2166c15d03fa20c215ac20b13762792014c207176a10fc220844b090e2cfc54c401f80521bbc00286d30d0a081c00f8369091a11142ab8696803f007c337800506a61b4a153c52b00521bbc00286d3003e19bc03b820b06d2123422282cc8053001436980290dca1a1434b86dd04f6056435c8a9903e30e6c4cc4029803e2bf400285050da600a437682db0e661a5c15a848f0d8e1bc43548245184a1a12014c01f0cde2bf400280290da61a5c0d882a70d5208fc34286dd02b21ae41e186c714ea07c40bc830902820b521e1c0050d2e056436981b10052090c13283b58882101c0bb42a7800a1b4c1538697036200a43428157076a1b1c61289ff048210945b483a30c3d0ed6002801f15fa1a5c0ab86d30d721c8c36e817914ae1c3a153c0050da61bc415386a90d0a06cc34b815713721ae2153c0050da6254c37883b500520014369801f0cde0a9c13243b5803e2bf400286d3048209141ef86c6854f0a9c221435380ee14aa194c2390e2d09be1248ab4843f0b6c24740f787d203d2079c35302c609ec0458296803f001436986b9043e1a1400f86ed01ee1bc407986ef000a1b4c35c8249069626f2079c6b901ee1bc400286d3049203cc00f86ed0d2e06c41378657020625e2137c0f70de21ae400f86ed000a1b4c124869703620994220842d087e112c29589c3063a09ba07bc6970652090407b8bdf0ddd0ca600286d3003e1bb40d8802904ca110c1d180f70dde0d5414d82df077107c60ac80050da606c4236847507ea2a5422284590d5209940bc81c70e6903de07b86b9068a001436981f1003e1bb434b81b106c612342228265048204c41ca40f78d720d1400286d303e2007c37682df0d0a06cc07b402980521a12166c95304d509be36e8a990d09007e0a486b904de00143698125003e164c09886f10492125424f844513ca14aa00fc0050a0a0b6c16686c70472007c1208328803f001428282db0e661bbc5d686a900961ae409c801f0da50b3635c826f000a141416d81390da60864121816716c2052c57082cd0dde0aac39681030ba60f9437289470116195a166c04b000a1b4c00f848f0d51073654c8159170500a600286d3041214aa00fc1bd068a07f41b3870d090a120c2108429039a078400f8061007200a41da83cc84df0014369821f83e614aa084c8f706da239a079c259000b0424079865715fa001407386ee81e71ae40848593000a1bbc07982410a56271c35481758476083c0eb410982ea1bb42e980050dde1a1411e8277041e14ac35486b9021210ac10f865701ce19bc0708308843f00bc450836d116d001613786f1000a2a5c57e400581e6090413786f104a21b1c35c81c1068a0d942428433043e010400286a90476016a002c6970d720d140f58367090a108400286dc84df03cc12083e1024a27e41bf826f0cde2ce43ac80ed022e011c1e186c684df03cc120828b07c103ce36e810901e61bc413781e5059a1bbc4ee848b08121a5c0f2868502b205da215c75f08d90b3613786850d72083c35481e502120b343af8404859b05dc0ad86dc84df14ac08482cd0b2609bc11d86a9004e21bc1018684880300bc0f6882a878702b435c4351804e27a2166c23d04dd0a9e1d187bb061109d6100846883c709ec1a840f384ea05d437680f30dde083c5b486850d520b7c35c81090c561a5a079c0f3021305d43768685035e1a5a079c0f316ae195a079c1750dda09d40f280f305be2b544ce40f795aa0d8a079c27503ca0e5455286e513c6120c1f384290a561ae4092834701de0d8401780f301ee0c840f1829102620424454427383f2) (ReplayFast.packedGroup 6 0x26020b6c17102da262a29bc3950a6d1c0650087ae8adf01ac466455584861dea2a4c7b910c2217a2a1c2ef164914f62a4853d0362150a2a9c5550ade06bc2a94555835a06cc2aa46ff927e24f40b5894288f30b8c23c441f8876107a2b1c72b061111fe23f8c1e87f72ddc1b243c9841a07d42b143a9868214c2031c1b105361fc456f83090352034403183c883d707ac0a240d384020512052ca0b071a0ea406980a480fb09f41fd405f80be01f4342c2170a31017e02f820d0e8515462a881f50a7901f6342807d0ad11a1602f820d00fa2c1a23ac11f0b1901f602f807d106611c60f2860480fb017c03e820508e101f602f823f067a083423a405f803e01f402f85e19802191a03ec6ff00fa017c342407d80be1c041b484850bc201f2380c05f043e19541b484850c9a2e7432546ff80be191a306c0730c35113603885a4842f04742844067836619e202fc05f0ad2017c033821706c2043408f844d0b11085e1b0810d089a199202fc05f0a4e019c02f8361021a0adc453802f0d69017e1a38363090a112c033805f0c1a147202fc34706c6019c10b84850896120c214807d0872017a37cc6990c1b10e403e444d805e0adc4534217842e11342b4c3e30a31113603382170ad20d84086855b089915a61b0810d0b0219a4039844d856e23a210bc06706c2043415b897f082e085a0f0c11f0ae5019e0338b0500ce15a4352834706c6120c21486b50a4e06f401781e10482061457686c3183e2a743674067889a019c1a383630c1a12122b4c21f09c50f8e08f84f480cf0d1c0338363090a112c54f856907c5019e10f8066889b0d1c1b18485089619ac22686608d8f170404085f28d0b047c2bf4621836618a2306c44b074a10e45ae45e18896195421c864a8b4b169403b85b68b3b07f43ac45938022164a244c063091115ae0fa88868ad310e43f4868c89c7019c5b5405f97fa138c347805f153a00bc34882410d09156e08f8af90b19138e34c86610c96138c34e43198fd20c645b34533841a14ca2a7c15b0a9d14ce0fa85328a230b7c14f44e385c613f2186c795061908c60c2823089b306fc53c44d78ae604842dd438b8f1a0e2a23acacb00f9040653582c3048204021f6c17b0cf90f461a08382872b15d403880750ad50e4e0bd86c2871715a40fe855a861b14443d44195867a071c19c417585ae0bbc18640fd81da03f2095c20d0ec904060bc839a817703b409a810080fb01f43408687017612040038067025307941f740bb800a0e440ba84830852268c24283f500fa1a04094812b09020d042fa86490cee0e2c33f81b10c7202ec0ca817914ea19f414585e087170fbc0f2851b0cf602f433e83df04822c7c1644351848a0f7c310412b89020d442af812a86a30fbc0f2812b8cee1cd433c407d8d0e2bc4094813907221a04002817509160e8c1a884831346121422f844b0156007c1a082e3074e299c53d83b7147a0e341828303033e01f4095818b09c600c21a8c70509ae13641c58305134e132c18180cf07d90a9e102835082530e44094865f0d0e27e424189a316860b7c0938347159e28f45b6868307420a9a1c8c0050d1504a638280050e0e0d0437c811d0c1a0e2c09486fe87170b7c17282e30e020e8438142b5805e0e2a138c2e3018505d61b289f9068e1c1a002ca97000902d610f833d047e1b1a002c65f023e05d405a8005043e2fea0bac3a50b390016343851b04e200140ba87690262274416f835517ae090433d867f03e6279422183a318160c0a0bac0b502ea001613887690262146c340868908ea00141ad83930de20e44120801f05be0ad413e867f072a19ec33e886b0ced00161388131000a2f841ae8a9b07a20bdc1c84769800a160a3b0c37b019109c632f80050749008e1ae8022800b2a5c002425f81021a020c7c18f04be06340c5881284bf25ac0c88814831f205c4bb818f12d9001632f868704e2001433b867f0a3601dc12f85c284e3001405a820f1366123c5e0827105ba1e040824271848202d41078271091e0b6434086770cf619f400f81c104fa1fac16f8c3f0ea304d44e840058cbe00145b647438a3607e433d46258ed215140fc8760800b197c002868684a307e43a84005816a0014344851b0cfe082c03b8369091a11143f88676800b08fc19e837d05b21a2428d867b0cee00144d0848508662a7412082510eaa19f2199c2f716d10aa619982a8816b2a5c05a44818b0611d609085f4872b09441ca40b58cf202d432f4213800e119205ac3a508ea0cec10980b509021ccc16b8328890302d410984750d022db411486770cfa11cc00f4477805e22aa23ac2130ece1a2410986810cfe1d6433b43f3814e1d0a114c2f10c5e029c19a832d0902046c114838e8427197c05a821307e60e9222bc45f08ad0fce1aa833b09520fcc13481e5155204d407c43f386761de408e86248427084c32f4269847a1de451d806684270e9411e821284bf06c4070830908ee11d41f984450fe2097c13440b58cf2197c05a83a48ebf009c28d40b58d0e02d43af86810cee1e1457d867e8f37011c5e547858eb619fa3afc75f01691c36128870c8f0304d45e482c713a11df60ae853c8ebf1a1c340867716da166c153847300be19f21d2c11f0b05084e1098276816b19ec34080b50cee1a241d28b528eb70574519843f08da)))) (q (q (q (ReplayFast.packedGroup 6 0x3440d08419075a01ac4454567926e24cc0b589308a6f044c464432b808e0caa226c36d12b50fa622683e8825304a429b45618366287a185c1f30615154e2c1875f0cf1077e0fb81de8a9f086412a454d8bae1cec304454b80fe20022a1c2df134d031605380c48a83028c52741d9850a2542066c10506b2043a047c7e101e2201a046c93f03b2223a041c0cd0136023203dc07b0106026c047453b8d8e19aa094c575025201cc3a0440f881e0bf2226c5a500e611343a244718556150a1fec21f07fa0cf4018821308e209a228ac03100bd0e961d285c287fb0cf411f8a3a861b145418687a28503289419a8002833705645418a89051905860f38249037a0a0200dc19b07fa0eac00d808102c1145618687008a0f141c28580e101b61452281c503112e22643ef815f1129144649389630136251a281c03d0a05141e06e80db0a75140e46e87f511b2057c46d44ff85da158225dc4bb035a06bc32044bb8c4218b222ec85d10b205ac42d4457829e10c417283bc87ff23dc47e830111c10fe628384ff01be140a1fbc5530eae05ac02688c3009a1fbc41a43db8b4e15f42db43d78b4622da1b9c35906e50f0622b82c0874f19ac03b852680e301c42d6430b94de280a0dfc1bf06150e9604085f4872b2e7421f855c872705640fa43278b9602042fe431d988a1422173c20f13bd0b360ad868c83e305640f8849e8187071c06142c3837a07a45b341fb83f60d240b182490f1d03f60768135141901a61ae80fc80cb01942b7887880cb019403488a48553029c2b642a78e92047c2dc428987f20b9a137c1390aad01fe03f8b03006219ac03fc03116ba09bc08f858900fe0e92137c0310cca01fc58341eb868a07aa03fc03108ca05642b582a915fa01fc580424d876e2d14607424b84821b92102c27b178d05ce2a783f6828b04c4396412982720e5205dc35d017504061a5826e81d7012c07540c38f36311a018ca97006101fe3548541066a0124512403180621b8c34e807f003e0e4435f81590ad5021619e814480ff2bc40424031810a04044fc84831346122c1d1848508be112c1a080ab02522bc400f8a7b018605cc2e284bb0d261a6403f83a7076e30a4125803082e7112c00f8a9f04fa117c21c81930d0d030e4fc848b05b6030a018c24d006104a61e18129067a051400f832302e5064e17185d282e727e4242844b08ba1be2094c3c313f2121422f844b02e629441ff80a3003e0edc0944173878627e4242844b15e2007c22e81298d32211435540c3918a030a080c085025205cc34a89f909160e8c242843302021b3c578801f181e1b7c5d68b330d8601041ed4101867a27e424189a3090a117c11d8145003e294456580a30dbe0b0c080839282e71a544fc848b08121a940b986cf07161a040ab854a82e705cc34a86a513f2122c1d1848507ea0f0c36f8571003e0b6426183270d02055c0fa417393f2121422f858f0d4a0d0452880a3014e007c1e186df0ea60c741538526828b0b6451f4129810a0f0c36f845d013b2bc400f4085810a05cc298809d089e122c345820d162902762ec869d0c1605f4345408582520cf42a689f909160f5c242844b02e6051404e8205047e064c10289f9091a111404285cd106e02d42e585d5048a14041058ade810b081411f8084840b27e4242844b0682135c2c6812101022b944d6859101da2ccc13c835f032a01042c587190b1102760b9854d0252051419e89f909160f5c242844b047602740c9c5c5010229f400f8a3b0d320374050409d84760cf44fc848508960d0404e850106c2170c24f8a99087208342e88279003e0d7c51d85d5056e144436e409d84760514042c33d13f212142258341010229f4572817d135a007c13c8a3b06c21a0c34382b706be03743988085013905164fc848d088a122c204848507ea112c2fb81450bfe17d40b4c49f02d105162fb833d13f2122c2048485089608ec28485f5041a056421c801f02ee28ec0d78606825315340b9814513f212142258341040a04a40c985c5059a171a0c9c9f9090a10cc225834101022a144d6831d0326057434980ed106e0a2434841938d462ccc41b804114e61a82094c20513f212141e08128828b135c4fc8485028a112c2b34145868217dc0a285f882e71b8c2a6865713f203b441b86c3015a1ad20b4c207176a06b40ac8439048a09240c9816902e51d76357869d0b3a1b621e0c08107811c6e06e8468840b27e41028484859b0b340ae883d051904a64fc848509ae173c2e385c502522e721e0c44b051a0f04620868c878305f41e042058bf2081430e8201152908162ca85f4828b08140a24567950a04845c3815d0b09159651d801e8a9b0d842b242f9917a048450d42a984022b1207ec13501f907e617c82a8809f0d7402741f5950630ec16f871a825704ac0fc81f50a9904ae09585668aa30b7c59e42518aa20834128445d86c20b8c085845c8eb317f4090858a8b1b04842c64735835e302c33f472b8e561632102c735040a2e1a39ac509024213d2395c1210bfd1c4e1a287128e0f0244449470585c21c0e0bd87248c4b0b5c53845a9805e05522bec1b3035e16a22a9c76b0eba0002169c18305a514f62a9853c87930d841e486248a8b01dc038857c8a7f09f439743f78a7e1df42a240f7869a0e0c07b849a82db0fdc0b6898502de) (ReplayFast.packedGroup 6 0x1a4c11082df05c61b643a886930dae09f433f8bed072e2a62110c27d0e5e19fa102c13501da0b2c1138bca83f719a423a8b930d2608145ab8bcb01fa04d43cd8bc9006e0904020801f0d82028c0fd420597261734329830908da11bc2258447040a1b44608809c840b1a4c5c986f1003e1b3c1bf827d15320e420fdc2df044507c628383f883b321741b6886e836b0b94531419b8d96066c35e41a188fe099a0cdc2930d3506366158c1e82a3187c167412f82ea149c097818d0a5904be0ba852702a214bc0d0812f03361c7c0da81f08343149c0ba81510a5e04bc0c6852d055613d429441758342147c298851d0a4e05d429485210a362c4459d849e8343068428e41a585de07620d0c51b0a620694292852702ea0544294852f069209ec24f84490a42068421d816305ce0a5c28b808b0a01069628d8531034a149a0f8c1fb03e214c20fdc527003e147419d851f08e604bc291851906520f8a0f8c1f10a3e1484292851b042207ec29781510a4d07ee233852903f6056c29341f18a4e14b41bf84f70a3e1494387851a836b146405a83e2834b14740ba852903e214820d0c1a50a52149c0cd85310a420d2c28e833b0a36068424f851f089208ec21d82051632159429641a58a4e066c0ba85308343147428c8c15084a113c0d2419b825e06820bac1750a3906360a8852f025e06840a8852f06aa149411080f90a4a0bfc0f28569031a147429e851b0a42066c56f824104860f7c291419b82b20ed20c6c1e50a4a0544297851f0eb614720a8c18d0522066c29881b50a5a03f40a841b5836a066c29886ef045106d60da852d03360fcc298419b86c200c40cd41b5836a14c40a880fd052106d60188361036905461b0803100be054428e418d86c200c40c6415182a214c40dac19b05a105462978519036a14a424483430a4a06c40a88638836b14bc0da851f03d614820dac52f0a3206d4291823707c6085c0238bcb0656017a0dac1b50a4a06c4297851905820f041d0821685830b7c17a801f04fa1c0a0dac33d0a32063411d8a37042d068624485290a3a146428d81a1041e0b020d0c1b503420bcc29642c182b2146461f84670a5a14040d780e1100a0c7437882c08913146c28e8519093e113c225848b08da13f4244833b143a14b4284877907c513f6547852e89eb146c28e81590a322aac29782170676146428d851d093e112c23684890a5a1144213815905b60f8c3998779091e148c28f846313fd12260d78151061104be097851c8583007c13e851d0ea20b7c397851a84430974110801f0a3203f410b42218572007c13e81350582039c4e88af70a320b7c12083e3026a03b400f879b022e148c02082210a390b0629782c10a520f0416f813513d614b4292801f1792028c3a7845f08da0a6c28e418d8a5e14540c6853108f7043c03443c18a2a04d4616418d8a5e146400f827d0a2a0d044fc8295090a120c22f89a3031a0b8c296851b02b6147c1fe83e2858314bc1608a8f09160e8c242845f003e0d0c14a868507821c9c28e43c18a5a147403f815d043e147a160c52f003e09f428a8a8f090a117c1e0853115ce0b7c16043c18a5e2a3c242845f003e09f428a82e905832e0416042d18a5e0a4610b80310a31066e28c851d0522066c2944291814e0b4416f8290833714bc5dd851a82eb066c0ba852c8337146c280819b0a4d05d6293851b08f614bc1ab82ab08ce0f040f281ad02ea149400f878b04fa147c3df852088f7149c2ca851f08370ff403f43c18a4e146c0ac8984833705640d7827f003e066c578831c833706bc0ac819b100a0b7c06e83a10a1104be09780310a5d04be280852701ce04bc28b41e385b2007a097c12f02b2146a097c13113a20b7c0f1852905e604bc296851b0a7e007a0f1c1e3148a2aea149c755003d0a0e14183c1052510662f885be881b1e5c371431d863a149a1fdc54d122d0ede02382e3076e0e3405181790e2e046a1e8c3a1003d0eb60f9824918990eae013864c85a71b7c343820d0d5608041b48485173a1a62106c0310d32083436a86710a5a082c1b4848d088a1574343429594ce007a106c2950d0e08342964295852a1b240e382d30cb21454018807f0ce2267424189a30e1a1bd45778241142d0b4e36f8369090a112c14a86c90d320b4c13c827b0dce0d7c076819485a72a64343429584320a5437a89dd05a603b405686ba85a71bd432c8515006219c45f584fd05b2029c16f82d2852b1c5411d803106ce121436f845f0ce20cf408e8607146e007c28a827d00450a4629789a708f604943198516836b068416f82f5003e146c13e872f0a3906862908b690482149c28d851f1622109422781a1034b2a8408f801f09ea166c10b41a18a36147c29282110e1e119c296418d87a20b04092854082a3038428040cf86860fec14a40cb84720caa035c06b056e043c48b406b97d614ec03580e117dd01ae15b810f12a900664a289950522262a006c00d1266201c49889370322159c00288d3126e06742b3825904ba06d420d83ab00322132006c00d126e24e413088d2801b24e4499880711a6003c0068937033e159c0358489083206d40c8893080d701ac49b819f125a033c065892f1256068420d840d15ba24d40a8818d034a14da0d0c567126e06d40c68add126901ae49d892d001e003449b819f0ace)) (q (ReplayFast.packedGroup 6 0x15602a84d302060154269800903ca044405f812f094611f4013823513b21312088c05509a6002410784be820702fc28640558222015426984c5001207940088015025e130425c81c10486280c0c68435096610b408181df09922c842b084ce8223015427784ed09d600240f2801101ce053426d835517ae0904088414d89e2039c26d84eb00120794008824f022307bc250405589a604bc00481e5067600440078111017e1e9c04f84a300e6009c02a83c70846073c25c81570979044625f80bf0795038e11d812e805301fc28a80d1067a08fc51b8063006201fc06880290c361854311834706ca122c1d183fd0c8212ec18480e1052500a60718063006203442f08031068e044401480050c2e189c09383e08223090403f8515006204440a683510c4d05361b284850916123422583f5081211140b48b8c822300140ac8aab0dca2e92071c063006201fc28a80d1047e0cf4071861d0c32183c3148347040e0d9424684451476143c25d8a1481c701fc068823f067a28dc28a4089811217da05bc719016e266a068c031010e01ba05bc04102f20a02044c0cb0d21021e578851480c7021c03181210b32027c044806307fa02dc1b4836504160ea205bc48b0746027c04380630d3a1bd423480df006219d2043c031010e018c04480b706c214ac1f0812501a2038c08b80ed0219038e0558089013e018c05b804117f21c645c840d180c6022405b852b04aa0d845f6821512f902de0e38c4681130d840318031015604742a38b8d0f3e2fec1a08b1d06c501be5c9879f0b3a2dfa031c089013e2fb41b4848d088a122c1d1803106fe04840558361023a084c25b84b505722dfc2ce8663067a08fc51d82210536018c56f84690fe203440d4806f016e0ecc5ba8288811b0c0c0bf8264811300c4043c0ab08c9014e08f84a2807f01fc59b402d813e04bc2ad80730b0100ae59486428013277c048816d03a200241ab836f067600ac0a4879900ba015c17381110392060c003837b0532125a015c00913be00fc0b681d108c6119c029812f00560bec175402b807e00240e8835708ce04bc0b68463019203040a4837b05b2044c3b18a9704b207e417a822f0595002601f89df012e05b40e8812f01c6014c046815f000220ac437885310c6219c004800f005a00bc0158191033a0534384808701120e62046c08d02da0d543cc8c02811b00fc0b681d1025e038c4ef805304b20b0417a809503ba026c1f8808c83a31814097822703a228d40b6803f13be027c29581f3117200bc2bf807311f10b2e2d7824905950c660f9812e84a720f418e80731435089e0e88bde83bb144444281dd123907460e8816d046e094a0e8c16d044e074419b81c7136a0952113c22703a105b60dc83ef007e277c097816d0aa6074c11481f708ed05b64ef803f025e05b432484010cf105b601f89df03ee05b43b0827682bf074c1de808b005e224c447888d0fba057c44842fb8be200bc17d800102da20940f680b90bf10bee45e808115590bd643a88b9007223e2175c849120e22f406e814e81c707b40f986a280a700fc09782eb01c604bc01f82f5005e20ac44080530fc5038e2b9812f007e038c175c1f70b85038e175804b13be04e444287e31136038c38342f593be16fa175c9df007e04bc01785be82db20ac424802f083100fe01f85c8815f08a42a9403f815e19ec35a803f0d3e0e740ad8862807f02bc01f835706de119c097867b0372027c175820903b102be0578589025e19ec013816d0d3d0bbe040869483a7145c1d5857e807f00fc097416d83a618ac1fb403f8cf61adc4ef816d0c9e022c04b86ff007e00ec43e416d8d6e277c0b6867b012e0b04177808b01361c44104884885df21444298171109d05b633d80af0b120fdc3fb8276815f02bc0b684670d6d05b633d816d07de0ac417382ef06f60172177c33b0f4e05241298057000e060c372811305f50b9e3b0805c815f0a3c057867b056205b2168c0a30a0902be147867b00ba08fc11e846313be0f0c0a480970dfe015c0458113015e184a167c1c105210b36013812e820307cc08040cd819a1e2a087c3c9003e0b34034c3610a2a01a454b810e859b0b34533834102550b363a1815904a10b2e12185b08583140c46f889b00722152149c5df0b7901d61498074852f234446a809b11c101d6279850b00ea144a149c5450c1a15e2148c1f31561031e1bd80c684cf0384614423b8b8e009c2b94229955a079e0ac82cc827b09240f3813c84430b4c37941fb856a0c84217409f813e07341e186d4839b027c04e86cf04fa1acc349812f0cfe1cd40fb81cc834717343678229003e068c36a81fb0db20b8c33480e104420c14329846b134630720fdc5cd03461b54349866901c21cd40fd422995e2027a0d1c09f04521b440d1801f0cfe08ec36b82670d461d9c18c86ce84cf1b3c11d86d70cd20ff423a423b813e0b6c1148b5b0da108a6349867f0d9e1acc13d8a9908a2102c0ac81630ab204ba0bec27b0e5e0b8404e409f84521b5c367817d0da217fc2e68ae508a60f6441e8b93013e022c073865284470954295890882fb2e4c11486d7044617fc2e6823b020611c436a867f01ba05f211dc2290dae17342ff8b21107a1b5406e890282fb17342ff86cf107a02841ea844b02fa1a4a114c0311725088e003872a8443) (ReplayFast.packedGroup 6 0x54436487290d2105460a6801e802b1b2c09f814d00be043c242844b06fe005400f86c308721a420a6c13f15e201aa09fc0310d9503ce06484a8810309dc3fb8762806b020401a406780ce1b0a075c1af0009019e2c5811f0cce01fc365800900a6019c364800501d6083c34883e504aa14ac0ac898281d7162c03f86cb023e199c00280090d42056c075886506da2162033c58b00fe1b2c3ac811f0cce0b6c03340c9827e0de419d833d06ee0174064842b01e504fe1bc805d00fd04860b78004822b05c4002410395320012079c54d0f6d037e174801e80cf019c004400581be001406440df8b861a045fd80f30cf217d406f800903ca001419d825f0242160c3d3867d187a19da079c005091e1202066c0ed14b6007a002c0cd0d0e001432f82db16d9033617f800501be197c1c88bfb05b2007c34082e3019a118422f841308da0e1c54f8c0d048202845e080be819b0e440028bfb05b2007c1718681071a2c1c1db83ed0ced01f60668374800b00140f185c3000a037c004801f0bea0b5c12f86870d020e4409080dd0b0601f409280f301420b1448740f38cee037c00481e5041e0b2404f873517e6158a03ec3910d0219dc06f800900fa083c097809f0e6a040433d407d81422412002c0df06f601f434388a30d020e9400282ab01d304bc468884b00722222002c0df001201f4343814b06da001415c82fc80fb0e4434080f30c9209f4171834d00fa04941c184790932112c22f8677057e2a7a03ec0df0012079403e832101d219dc08a8b97014619e4126820f013d01f61a6837b01be19dc081807d0482129c0c583ba820709f4171800914721c94050820f0e6901f633b817902f619f4116839b0376028403e40f381ce037e0798af101bd03ce344803117f5037e344839100fe1a243408515021e121422f801f08962a7c1a0848b074619dc050872907fa1a1a05fc0bf013d0346171846109360e7a046c90f0452211a033c14b06da0c5200ec07f00ce00c400e808706c201aa00ec0670a2a0234018801d01a22daa046c0cb07e5019e046804f00cd0236033803106c203f40354067803a157c081801d021e04d4246844509160e8c05b80df0d461aac033808c81bf00741b0810f090a1e6c5e580411792028c09a848d088a122c1d1845f086602dc1bf809f0442007c04681b1036600545348695048215443a7401d81e601fc0a680df047a145451b80310de20d84156801c81bf037c018813e829b0534081c3c3020505363128514825b0b5c188410380fe00c4081804f09c503ce018836108f502de09680f3016d033e2548464816f02dc01880cf027f2dac5bf81eb17f104ce08e85f6816f033c1aa80b6825b0d541ae8515019e1af4370801f05861a2206fc0310f3d033e1aa86ad019e0d74018805f00fe08f41928a370f3d033e1ae812d01a200c402f80cf067e04cc1b3848b0746027c335869508d2037c578860082670d7409680d1019e04cc01886c30cd6070c581413386ba00c402f8355067e0d9c24284330d9e04cc16b822082670cb416986b505e20542079c32d066203ca096c0cf06aa04b435640b78dc20d542eb835d06b61ba435e865b016e1a22096c3550d7a0d6c374869b0dc209ec3df4111800e2002079ca0d071218ba067c3550ecd020e0978585004e1a32036c19f00da04b4079400f85ca0dfc13d80ef0222033c59381b516ea269c245808308b60e8c1e98ad117a2067400741138062044c03f879b021e12145b5844b01420a3454285c3081a171c2ca85c4822718042fc85fb03d617da087c365068a0da4087811106861adc40780fd17f104464fc8b1306c9040e027810e801f003c53640f3801e0eca072c00f01c902fe60584cc816f03cc20f8b108143079c1ee4053816e02fc02986670bfa0c9c13185cb08a6036c1ec80a080a70dfc02982ab06fe014c1798312816f0dfc05b814881f30bcc15582a2817f0dfc1e18052816f04c43664085801203e203cc44d12b9014e36480530d4201e405b86cd00f200540ad8b8f010a2a8455d801f0de21b12042c015089611b4405869080f3005402986cd025e1a84333813302b6002432885a90d610156107800880a704bc3648055002a1b34004820f013e06cc35881330ca200bc029807880ab1b3400a86c906aa0214107878b17221a440be86c500aa30fa05bc0e10b95021600a809f0366005410486670676047c5c88a150b1610fc11f8a370d22112c21c801e80f30f9445b40558ea20a7405d405386da228200ac0050d99004e193890a8023176c2f785e70bd600bc15a824906420e12007c055023a004c008848506ca0d142588053001e03f40098011090a0052029c013002212145a084b2802b27e426a4011817e0044219800f00aa04e400980150346014c06584c1016e131200ac085001d004625e84c707ea01e42198011001e015408e811f095e032c252400f822212141fa84c70206139c00a800f09ca05640cb4103898e004c5058461090e040a05fc0bf00a904460098103821e0da202ac055096d01e600a800f1461015601880128023004400a84bf00f21312009c055096e014c26980550206004c25b80bf823a12b2009c79900262bc40c44013801e1e6400a80131012164c0898ba1001e00542c980131012044c40c879904ae207c26a880d0ffa04fc26e824509bd))) (q (q (ReplayFast.packedGroup 6 0x2241a98225018e05e40dd810f090a10cc007804b032a010a025c35f050a02241a98225018e0b5c0dd810f001e0e2c089804a8087010c009400380420a141af80030306000c05380ca80971234222848313461214219800f00260c3410e817906a6125c16f8ac30f621e0c56f87b480870c3410e402180fe00c4034800f0dc601bc010804305a6099c00f40438682008402f810f0906268c24583a301de003c037874b09c21d346148c0d147a29ac06c806c8043008411e80bd001e00c45b54021809601a4007800701560b6c05280a900be04e403d821f0472004c056871d0f661e0c3c8834703fa0d9c24284210866116426c89a90042091c0218123078902b602f8361028e2c6a054c069014a043c0768483134602b40548013118208e40238125144e08c2056c00f0dc502a6243800f015a2eac3bb817b0f410296034800f0f6227e42428421000e0b6c3bf807b043e08e4351801304ea001203cc0fd00cd01be2e7800f80ce02a408784850896003c00f8439000900a60ac8004801f00c400740238d52004a007c079001e017c08780ed090a121c22f802904fa030c011869c8053007c007c68f00de0b64007849100de0b64007802901fa03b43198a25024a0f2c247804100260c6c38c82a680f3003c20d82d2801f003c03f851500de0434014400f815201e4087801d001e029424380ed003e0b4c34e80c386820342052c10f090a112c0b2831702ba0a52007c0a500f21dc400e8773001e1db41a0810f090e01bc07680d10ede18cc0a683a0814b01e4355807f01520294009801f003a043c242845f076e1aba052c0a901da0074087848508be10cc225806f0156030c09d84e90f2609f454f817b14ee054c05180a5023607145e9413b821e122c1d184850276007a061c0a901da043c242844b003a29ec3c980ad0f0d02a6578806e80f301bc03f805300de01fc018810f090e03b45788079013e007c054859d018618d400940c39182049439b869e81531234222848313461a34330813d0d1d01e600e875c80df00c41b0846500de08f405480790a2902a6054879f021e121422580c3174e21145bf40c380de119411e836100f101be03780a98186019c2328799002605440798bc9026a02a41638036818700a42328bf902ae030c0094157972600a40a88bcd0e3105465c689f917f202b4076806681f32c8407c82a113d503260ab8004811b07a4002407981a601aa02bc79900250126064815f04da0014107804900ae0db422e805d0119015e0648005041e07940248611157a01e40a8818300ae0fdc45e85490af501e60b4816d02d6207448f80b900f105b64ac881b0172246a0b4c961124a02e4411415f81920014107804902be0db422e8a9d011b0be4046415f96ae0d545eb82ba82b7002423241518c221fdc56b40c9801201242cf80c880931d8413b86110ec2060c002805d0092083c54b8bcb020a11740c780828277117c225827d03262a7a067c8c10025032606480ce82670324102412b819228da086c0c9098503d6064826881a7032451d40cb819208aa05ec0c9159502260648338810f17940bd85ec80f703241be406780f600c400a800500ce0324014807f00be130c2f083470266034c3cf407b806201ec5bf807b0196021c4fc8483085200c403f805f01560944325812f0d1e02f4044407b800a0054065808713f21214225848307ce122c1d183f5068200c4033807f005208f40ac8aab15320a3413c831f0192017c51d820d03ea06bc16c86390332178409d807b01e9032e06480150062019c014800500fe017c30884c3002604745fc85e1042e2dfc20881c1005e0564555871304962e92043c015006200140958369090a122c1fa83a3019201fc014823d00be2e3451d82a90d3a083416c83350725019e00a80050062021c299866102b21bec1b1848508961b1c14640158062005439c8031002a1bf4033853506c2043410a8272802b04740338015000a01fc05a80870d5218fc31b86431696004a063c2f1071d019e064803100fe017c2618b6a802b00c40028361003a017c352803f16d60804065806700261214210801480cf277445f405381921de200ac2750d29004e009801500a61b0a009c013025e019c34880050d9a0954328809f0d622fcc01781ad1169019e24980668027005407386670d86004c36480c7019200540298175000a019c13481f70d61031e5c780c900261b240a8801f002a014c3668067159602d434886a1018e1b14233817503ca027c1ca8004818f057417481a70146031a0a8c0130d920b5c08e83eb0bf9004e2e5801500a61b3400989db08d6268c0a881cd079a1ac20a8c0150026019c3488b8f0b36007c09fc27d018b1cbc00240138192172c070801500a61b3403382e3003e004c062823d09860c9c4e78902818b005402986cd05ca1b14171801f05be172c07083a1064e088a009c01500a61b34171801f05ca1b1416f85cb01c20e8400940638412001200ac6c301921b2c09f806300be00540338029047a28ea031c6c300c61b2c08784850896005403383fd0d4221143484063818a04fc31e80c900ce03143658015027e0b5c25485fd00c618ea0a6c1250a85031600f80c5002b053409f86cb002a1b340a8873d0f5a1eac13385e882a31b2c00a86cd068204fc0a6805f021e122c1d1848508be) (ReplayFast.packedGroup 6 0xec4378027025e07fc01e804d80ee23ca01ec0090b020b9c410892312be02e42f9403b80060024002805f025e0db401d804d0b020b9c0b485f28077001409780770212000a012c0250076004c002803d025d00ee0048003000a0974014812f009a16042ad81090075009602c8125000a04bc080802500f10136039802710810096004825d01de00b4461887f009a009202cc005025e00f40348058807b09741bf82450a9e21c445a803911e900ee43f88f3007600f44204005813e00142498028800b04bc061807b0926030c2c782bd000a101421086b90b1101ee001802703b221ca03cc009020a017a037c0090cc6049c326406d825e009c27d81d2805300a42c3406b80122fba030c00909fe02dc27c405f825e035c42e405b82d20f5a02ac009161901460048464809f00240824047810a000a014c00915fd004622087468013000c004802906da0044108807f10ca000c00480290022084403f800306da21a401fc0c710e500a600180110012084403f801990b2216c063885c802f02842da4011800600243188003132e105c02a813900462b642d0809100a207544cf8029009e02ac2688149008e0bdc01f812500220a5c07480a5008a02b404d80610072005c4084011825e175400883ff131e1e2400c8261010d014600189970122105c02a8761009f135c14b825301d1012e4b8897b018e25d2021c013022d00c635d86710dea034c32c40118d6e17ac0f98010804316845db40158ec2000c11f815a800700540278002803b03244db4015804201ec1918be08007152c058804b013e01e400180cb0486012c19180b5025e0054001804b016a0144110401583e600c413284430746005416780ca802b01bc00a871b0085000e025800300621d9c03c80a900be26dc212844f150a0072025c04b06fe016c04c8a9c8097012c003802101ba01ac003814500d9016e009823d00b5037600382dd01e500c601080308197003c3f340b1804201ea056c86d10ee086c41c406d80420abc05880cb000602c40568a49003a0884225846d006201b418340cb85be0374573810b0195037611082e5009501fe06e83c3092603e417c8aad00fe00240a5836d1236222408188d081bb03e424980e3029e039c45e80dd00fe2ab417c80fd119e220c4878103807205ca07ec00906da242a073c0f9092601fc024843101ce074c1a6814f155a03f40818af113f5040e138849d051628f207ec07f009210c41bd82d913f609f407e8449134627b460b40fd81420a1a036c06d044103e602a80f9000603f40dc81e501e903f607c80550786152a036c0eb00d903e602a812f056e036401c88ad116e031c45740d991ee23b406388ee81af228401c88e681a707cc124812703f501f602a807c800b05dc00240c782d60012062c1ab0009030e1018004816f058c00240998432096a023c219030d004e023801280d308e40094067846e004a01fc007066500a6003840e80432bc400f804f000e08840368029013e06c4010801302f601e418c8a1e8043008403c8029013e000c036804f000e088401f805f01521c8a01fc04f01320d6c03382df07722bc401f81c7030a08ca033c04f000e08840368af1003e04fc0014021809e001c110806d0052027c0d88af1003e05e40bd8013152e01a408f802104662bb43cd81bb0482019c03c8291025d02660278007044201b4014809f03622bc400f800304fa02c417080d70e0a1c94054801302f229d454b803e8053000c0368af1003e013c00382210c22004c0bd809901620b840148a38813301b4578801f009e000c13e80070442026416f80c48133013c578801f000e0884001806d0c22004c0bd8aa50482030c21b84150a720012027c04f07860882027c06d0006013c0024051836201b2027c1af0096056413f809c800f0144003804f01320d5405a8211010901461e18099009e014204cc3c3152e119201bc407155a210a003c00701320aca003c167000e013c1aa871f018d001e0038a97020a0dc40654007809e1c7c003835d026a2d5c0998036814b25244a0821b119502664f58131078603e403d404f809201b40248099016e0294027813103b5029604c80b70092000c3088013003e09f40bd80a501a60e3c120821d086a104c08140d380921844009801f02f6000c16f82f3071a034c05840998c22004c024800301320b7c17982f10162007c0bd838d01a71184209849f00090266024849105b601ec1dc849105ae0014024835b01620cc43088013003e000c13e849f089211541688a76809f034c1788611009e1cfc04c80b1015a041c33740d38c220fca068c1ad0009000e00186e08197000c1fd40c780060442061c003033502c600186e8815b000c2a640a98006072a052c003016101fe001842a80f7000c5de407980061af2037c0030e1501b6001869a80d3000c33940678006196a02fc0030d59012e00186f68087000c390403180061822010c0030b2d007600185d6802b000c2ee400f838e004a001c02100fe000c00e823f01a600c41b0807900d5000e0108af10042019c191836100d60b5c00182b3061e01fc010806706460d8403582d701e603b400182b3001e0b7c00a8125036e095c18684cb081a24a200ac00f134e1912001c00f002a03b4001804306c200c403540438006008416b804301e601fa021c35f050a)) (q (ReplayFast.packedGroup 6 0xa342288427025e003406189ff00ad00560258015010e005c00cc07302cd005e03c8085013a0004052807b057a09fc0758098802b00541e18084802b0bfc14782b10011002e2ea800b0bb2173c00085c70bc60004001809f0b8e2bec0008003013e171c03f800f946610fc605801880170004004800f0b76171c03f85d50066173c15e80150016050447540158002004e01285c6801700042e3800b060a1bb42e2400f823a01fa005c0410ba20b7c17183d0801304bc000800b024a00fc025801d013e002400784310052053c0168021004e03b45068589075a007a007c001009600fc005801d0012005c04f8125001e005400980a4802b012c005801d013e00fc00b8009001e032400a808500f2058416f804105c6021c00f8285053d0056025800b003a027c01f80170012003c092801380ee03b401d400f8002049435f80a90d3e01dc00983be8013000400b809f024a024400a80090046003c35f81270151003e04f81bd001e01e41248c0b0521003e007809e80471974031864f00ee0eb4009801f0232029c600401d8002007401f800501d2008c075808305ce17dc17785c48047000401f814f0056175200bc0010929003e03b81a100ad002e000803f0096005c04f800b0dea1aac0ff86bb0ff200e4520400b8002012c00b809f00161abc03c85d903fe038409080468017005c007809f00160404054804701c21722005c0010362002c347868d00ee290a007c01b0192003a00bc017007e124c010c001001a22f200bc001007e007400b869f004e124c2c4401d800200fc02584930861005e000801705ce00a200bc017003e0434084401780020d2c01f8017147a124c0a7401783da126424e8421074600742e286990302026200ac00100de1aba008c001002d003e0f280d2800300040ea8417001e02c400080670ec20044044828500410046076801a801f003c00a807c801f105c00a800f00d204a41a780b7123e20744ae80b900ea2bc43b080c1017a044c051810705c20a0a007c01501b1000600a832f082e18ac19b800f054a000400d400f802a008c2078015065e105c3158011001e0414011854f0d2e012401780ad008a262c01c80608047005401140018002045a00ac0330029008e011813c805f153c47d83b1005d011e03b814314290106027804d008200cc023404f809a00cc14780e701be0b7c096404d85d2007c02682df05ae0c3a026c2e5009a0a3c1bf804e807f00fc434404f8dbe1aac15e88650dbe1aac15e84570baa246c015c2e700550136172807d0d7602dc20b810711dd00fe01f88648097008c00d402f805e1dd2000c0fb00010106065800080670164000402f848a1552009c041037e004a011c0230175002e00580988047000401180f301f616cc06e40238002000c1088059000e03bc01184170b420044024805a8037013c000400d81560142005c1b101090006000813f00c90006005800d026201b40008065009a017c14e804b0036023c01780c7121e253c180802a8037002c09a80ab0ec200cc02e80ae800301b4005813105620a3c423800110b6216400d805e80db00342e7800b026a171c01885c9047a06f408a82bd03ca01ac0958b65003d0036032813f001901a60548133020601c2019c00b01de227442c88130066238a026c00b01920132032c00b0192024c026c0ed01fd010e03480bc8077045c0218041061500be44f88e50072216a00cc14504d5002e005813f005e003605f805e80170034158802f00160454026832f0fce0842006c00d000e017c04a80fd078601b420c8911018e243a006c00b005e02d409780190166227401c88e2801700bc01d810b004603c402f85a115b20bfc0038097079e019407e800d0702051c00580c511ae1b4c06a809b00a202ac072410b807600bc09f80f18046017c2d083cf0091023e18e813b120501b6006808b022a100c0a380f1011e042c00d889e807700bc1088114805f000c0ba81150076124c036882700060524017864d10b20af432a402f805e02a40938054829301b400180fd10ad01b608a803b09262ab4014806d057a042a048c43103a6049c04882cd0149051e4b280c712cd00ae255802a824306c434e4115828e017c090811512d1051e02f8973018e25ba0a2cafb057a28cc0a08a92802b00540eb404987b6034460585aa8063078403f4009801200c201bc009006d000e024800280fb01f40014129801204a2016c009005904fe5908002827b002452a8002827700240f84075801201d209cc1a5000504de0048b04826b0dcc0014133801213fa098cab70005048e00483a6823f0024363411b80121e7a089c00905a904460048b6a821f00245f5410b82aa000a084c0090aad041e00483e8820b1e2c001410380120bb207ec009026d03e60048b0e81e72b2400140e79546000a06ec9d10005035e233800281a70dbc00140cb86d6000a064c359000502c61ab80028153002433240a58012198a04cc0090cc102460048580810f00243364085801219c203fc0090b8101ee004866a80f3002433a40738556000a031c0090c8d01661b68002809b0dc4001403d801217ca01dc20f00050096061812e800b00140978063001200140128079007600f4097804d0cc500f600486630052079408e85f901da045c319868d0082004c00f8245087900ee002812f03fe) (q (ReplayFast.packedGroup 4 0x1b7c006800f01b6004404f8017000a180402980810b1d003e00b895f12ae031c4ad4003803200340708011013e000c00286e3001e047432a80150c010066008809f0006001402086e2801f0104045800e80230a3c002801100660ac400386e30692010400c400f824e003a00cc001000a001c371825d002e048c01b83af00860442008c0050d2a00440688984802f000400280250d49005657880cc801f2d0c07b849b063e1072002c00d002a006415e80050006027c57d800e800b006415e800d000a005c00d4015802a005c08740058002005400b800500a10066000811b002f000400b8015003203e4002c005001200cc1f780be803300040508017001a007400f826f021a006404f401d85c62a7c54489da803300340708019089611b4605830880332a7c04e401780960b9c02a40158002001c00a80190d5e1bac15e827b003a04bc06187bd0002001c35789ff039e005a00ec001000e006435782bd001a006e00e860a8033000400a800d0786006c2fc86a700322b9200dc3c3003604bc00a800d057a030c00e860304f60d240208287025e112422889a3084e0e0c4ff81cf024a033c2bb401d950a00665718034802f010c2cc40158002005409c801f01ae079400c85f90bf60af461b4015823a003603d8001014a0af400a803d023e) (ReplayFast.packedGroup 3 0x8003002604bc00180090b9e001407a8030800b000400180070066003404f8077001e001407188428013000c00540078012000c00385c90062000400185c70b9e023407a400f800601aa003c00300d6000c0048031000b000400185c7013e2bec00385d90b9e0af4021824513aa03442e24003801a000c00286df01c200240198017001e027c605895e801f000c0028009006609dc11e813680070014001809f092604da001c0010006001436d80d704ba0842001c005001a000c01986b5016e003c30080db12b9003e000886905ce2ab2001c003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18244 : (runProg 6 (evenMask 217) (s18244,get4 s18244 0) p18244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h52 h64 h68 h76 h84 h90 h93 h100 h102 h107 h114 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u66 := (R (R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84) u100 100)
  have u72 := (R (R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84) u100 100)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u80 := (R u72 (R u71 (R u68 Z365 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u104 := (R u72 (R u71 (R u68 Z367 68) 71) 72)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u75 := (R (R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79) u107 107)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have good : Claims4 f s18244 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6942 u70 70) u80 80),(R u1 Z12 1),(R u1 Z12 1)⟩,Z2256,Z3647,(R (R (R Z5202 u26 26) u90 90) u114 114)⟩,⟨⟨Z877,(R (R Z7198 u75 75) u80 80),Z877,Z877⟩,(R u57 Z2516 57),Z3854,(R (R (R (R Z5357 u26 26) u90 90) u100 100) u114 114)⟩,⟨⟨(R Z1393 u75 75),(R Z7508 u82 82),(R Z1393 u75 75),(R Z1393 u75 75)⟩,Z2888,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R Z5449 u100 100)⟩,⟨⟨Z1897,(R (R (R Z7801 u52 52) u98 98) u99 99),Z1897,Z1897⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4939 u26 26) u90 90),(R Z5737 u102 102)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z7027 u70 70) u104 104),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z2319 u46 46) u61 61),Z3708,(R Z5250 u100 100)⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z7252 u28 28) u75 75) u104 104),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,Z2661,(R Z4023 u76 76),(R (R Z5374 u26 26) u90 90)⟩,⟨⟨(R u62 (R u30 Z1520 30) 62),(R Z7554 u82 82),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u57 Z2947 57),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),Z5506⟩,⟨(R u7 Z1987 7),Z3333,Z4986,(R (R Z5803 u107 107) u114 114)⟩⟩,⟨⟨⟨Z599,(R (R (R Z7077 u74 74) u80 80) u104 104),Z599,Z599⟩,Z2401,Z3760,Z5295⟩,⟨⟨(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94),(R (R Z7300 u80 80) u99 99),(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94),(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94)⟩,(R (R Z2741 u54 54) u61 61),(R (R (R Z4279 u26 26) u90 90) u107 107),(R (R Z5390 u26 26) u90 90)⟩,⟨⟨(R u30 Z1620 30),(R Z7621 u52 52),(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R u57 Z3019 57),(R (R (R Z4840 u76 76) u100 100) u107 107),Z5633⟩,⟨(R u57 Z2095 57),Z3445,(R (R (R Z5075 u26 26) u84 84) u90 90),(R (R (R Z6887 u70 70) u74 74) u82 82)⟩⟩,⟨⟨⟨(R u7 Z710 7),(R (R (R Z7147 u74 74) u98 98) u104 104),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2463,Z3805,(R (R (R Z5341 u26 26) u90 90) u102 102)⟩,⟨⟨Z1200,(R (R (R Z7442 u52 52) u80 80) u88 88),Z1200,Z1200⟩,Z2826,(R Z4445 u114 114),(R (R (R Z5406 u26 26) u90 90) u114 114)⟩,⟨⟨(R Z1735 u2 2),(R (R (R Z7725 u52 52) u88 88) u104 104),(R Z1735 u2 2),(R Z1735 u2 2)⟩,Z3071,(R (R Z4869 u76 76) u107 107),(R (R (R Z5674 u100 100) u107 107) u114 114)⟩,⟨Z2212,Z3545,(R Z5123 u84 84),(R (R (R Z6907 u28 28) u70 70) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6976 u70 70),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z2260,Z3656,(R (R Z5206 u26 26) u90 90)⟩,⟨⟨Z924,(R (R (R Z7213 u52 52) u75 75) u82 82),Z924,Z924⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3861,(R (R (R Z5361 u26 26) u90 90) u100 100)⟩,⟨⟨(R (R Z1443 u76 76) u90 90),(R (R Z7519 u82 82) u88 88),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z4768 u26 26) u76 76) u90 90),(R Z5459 u102 102)⟩,⟨⟨(R (R (R Z1922 u69 69) u97 97) u102 102),(R (R Z7821 u52 52) u99 99),(R (R (R Z1922 u69 69) u97 97) u102 102),(R (R (R Z1922 u69 69) u97 97) u102 102)⟩,Z3255,(R (R (R Z4943 u26 26) u90 90) u107 107),(R Z5759 u107 107)⟩⟩,⟨⟨⟨(R (R Z461 u2 2) u26 26),(R (R (R Z7046 u74 74) u75 75) u99 99),(R (R Z461 u2 2) u26 26),(R (R Z461 u2 2) u26 26)⟩,Z2336,Z3716,(R Z5261 u102 102)⟩,⟨⟨(R (R (R Z1072 u69 69) u81 81) u87 87),(R (R Z7256 u28 28) u75 75),(R (R (R Z1072 u69 69) u81 81) u87 87),(R (R (R Z1072 u69 69) u81 81) u87 87)⟩,(R Z2665 u99 99),(R (R (R Z4127 u26 26) u84 84) u90 90),(R (R Z5378 u26 26) u90 90)⟩,⟨⟨Z1571,(R (R Z7564 u52 52) u82 82),Z1571,Z1571⟩,(R u121 Z2952 121),(R (R (R Z4794 u26 26) u76 76) u90 90),(R Z5596 u100 100)⟩,⟨(R u7 Z1997 7),Z3372,(R Z5005 u102 102),(R Z5817 u114 114)⟩⟩,⟨⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R (R Z7091 u74 74) u82 82),(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,Z2407,Z3775,(R (R (R Z5315 u26 26) u90 90) u100 100)⟩,⟨⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94),(R Z7322 u28 28),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94)⟩,Z2755,(R (R Z4295 u26 26) u90 90),(R (R Z5394 u26 26) u90 90)⟩,⟨⟨(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R Z7630 u52 52),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128)⟩,(R u57 Z3029 57),(R (R Z4846 u76 76) u100 100),Z5637⟩,⟨(R (R (R Z2131 u73 73) u97 97) u107 107),Z3469,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R (R (R Z6891 u28 28) u70 70) u74 74)⟩⟩,⟨⟨⟨(R u7 Z720 7),(R (R (R Z7156 u52 52) u74 74) u99 99),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z2478 u46 46) u64 64),Z3824,(R (R Z5345 u26 26) u90 90)⟩,⟨⟨Z1235,(R (R (R Z7451 u28 28) u52 52) u80 80),Z1235,Z1235⟩,Z2836,Z4585,(R (R Z5410 u26 26) u90 90)⟩,⟨⟨Z1791,(R (R (R Z7741 u28 28) u98 98) u99 99),Z1791,Z1791⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z4883 u76 76) u114 114),(R (R Z5696 u100 100) u114 114)⟩,⟨Z2244,Z3575,(R (R Z5166 u84 84) u114 114),(R (R Z6924 u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z6990 u52 52) u70 70) u88 88),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R (R Z2290 u76 76) u100 100) u107 107),Z3671,Z5212⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R (R Z7222 u75 75) u104 104),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87)⟩,Z2632,Z3868,(R (R (R Z5365 u26 26) u90 90) u102 102)⟩,⟨⟨(R u93 Z1485 93),(R (R (R Z7524 u28 28) u82 82) u99 99),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R (R Z2928 u88 88) u104 104) u128 128),(R (R Z4775 u76 76) u107 107),(R Z5474 u107 107)⟩,⟨⟨Z1937,(R Z7842 u52 52),Z1937,Z1937⟩,(R (R Z3259 u125 125) u128 128),(R (R Z4947 u26 26) u90 90),(R Z5778 u114 114)⟩⟩,⟨⟨⟨Z509,(R (R Z7060 u74 74) u98 98),Z509,Z509⟩,(R Z2345 u125 125),Z3733,(R Z5268 u107 107)⟩,⟨⟨(R u30 Z1081 30),(R Z7280 u75 75),(R u30 Z1081 30),(R u30 Z1081 30)⟩,(R (R (R Z2715 u84 84) u100 100) u114 114),(R Z4219 u107 107),(R (R (R Z5382 u26 26) u90 90) u107 107)⟩,⟨⟨(R u93 Z1583 93),(R (R Z7589 u28 28) u98 98),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u121 Z2957 121),(R (R (R Z4798 u26 26) u76 76) u90 90),Z5610⟩,⟨Z2044,Z3385,Z5035,(R Z5842 u114 114)⟩⟩,⟨⟨⟨Z657,(R (R Z7102 u74 74) u104 104),Z657,Z657⟩,Z2430,Z3782,(R (R Z5319 u26 26) u90 90)⟩,⟨⟨(R u7 Z1139 7),(R (R (R Z7409 u52 52) u80 80) u82 82),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2767 u125 125),(R (R Z4305 u26 26) u90 90),(R (R Z5398 u26 26) u90 90)⟩,⟨⟨(R u1 Z1672 1),(R (R (R Z7692 u28 28) u88 88) u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z3033 57),(R (R (R Z4850 u76 76) u102 102) u107 107),(R (R (R Z5654 u100 100) u102 102) u107 107)⟩,⟨(R Z2183 u98 98),Z3500,(R (R (R Z5083 u26 26) u84 84) u90 90),(R (R Z6895 u70 70) u74 74)⟩⟩,⟨⟨⟨Z770,(R (R Z7164 u74 74) u104 104),Z770,Z770⟩,(R (R Z2503 u80 80) u128 128),Z3829,(R (R Z5349 u26 26) u90 90)⟩,⟨⟨Z1358,(R (R Z7477 u52 52) u80 80),Z1358,Z1358⟩,Z2853,Z4671,(R (R Z5414 u26 26) u90 90)⟩,⟨⟨Z1829,(R (R Z7747 u28 28) u98 98),Z1829,Z1829⟩,(R Z3119 u128 128),(R Z4899 u76 76),(R Z5714 u102 102)⟩,⟨Z2248,Z3618,(R (R Z5193 u26 26) u90 90),(R Z6928 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R Z269 u2 2) u8 8),(R Z7003 u70 70),(R (R Z269 u2 2) u8 8),(R (R Z269 u2 2) u8 8)⟩,Z2295,Z3689,(R Z5236 u102 102)⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z7243 u75 75) u88 88) u104 104),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,Z2640,Z3882,(R (R (R Z5370 u26 26) u90 90) u102 102)⟩,⟨⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z7530 u28 28) u82 82),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u57 Z2940 57),(R (R (R Z4786 u26 26) u76 76) u90 90),(R Z5482 u114 114)⟩,⟨(R (R Z1950 u46 46) u54 54),Z3319,(R (R Z4951 u26 26) u90 90),(R Z5793 u107 107)⟩⟩,⟨⟨⟨Z547,(R (R Z7066 u52 52) u74 74),Z547,Z547⟩,(R u126 Z2384 126),Z3739,(R Z5281 u107 107)⟩,⟨⟨Z1088,(R Z7287 u75 75),Z1088,Z1088⟩,Z2719,(R (R (R Z4267 u26 26) u90 90) u100 100),(R (R (R Z5386 u26 26) u90 90) u107 107)⟩,⟨⟨Z1606,(R Z7594 u28 28),Z1606,Z1606⟩,(R (R u121 Z2964 121) u125 125),(R Z4834 u76 76),(R (R Z5619 u107 107) u114 114)⟩,⟨(R Z2055 u8 8),Z3422,Z5041,(R (R Z6562 u28 28) u52 52)⟩⟩,⟨⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z7129 u28 28) u74 74) u98 98),(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,(R (R (R Z2452 u79 79) u103 103) u107 107),Z3787,(R (R Z5324 u26 26) u90 90)⟩,⟨⟨Z1189,(R (R (R Z7436 u80 80) u88 88) u98 98),Z1189,Z1189⟩,(R u126 Z2807 126),(R Z4323 u100 100),(R (R Z5402 u26 26) u90 90)⟩,⟨⟨Z1724,(R (R (R Z7710 u52 52) u88 88) u98 98),Z1724,Z1724⟩,(R u121 Z3048 121),(R Z4861 u76 76),(R (R Z5663 u100 100) u107 107)⟩,⟨Z2196,Z3515,(R (R (R Z5087 u26 26) u84 84) u90 90),(R (R (R Z6899 u52 52) u70 70) u74 74)⟩⟩,⟨⟨⟨(R Z779 u8 8),(R (R Z7178 u28 28) u75 75),(R Z779 u8 8),(R Z779 u8 8)⟩,Z2507,Z3833,(R (R (R Z5353 u26 26) u90 90) u100 100)⟩,⟨⟨(R Z1366 u28 28),(R Z7483 u80 80),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R (R Z2875 u87 87) u103 103),(R Z4746 u76 76),(R Z5431 u100 100)⟩,⟨⟨Z1871,(R (R Z7760 u28 28) u104 104),Z1871,Z1871⟩,(R u126 Z3205 126),Z4924,(R (R Z5722 u102 102) u107 107)⟩,⟨Z2252,Z3633,(R (R Z5198 u26 26) u90 90),(R (R (R Z6938 u70 70) u80 80) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z6944 u52 52) u70 70) u80 80),(R u1 Z14 1),(R u1 Z14 1)⟩,Z2257,Z3649,(R (R Z5203 u26 26) u90 90)⟩,⟨⟨(R (R Z885 u2 2) u26 26),(R (R (R Z7205 u28 28) u75 75) u82 82),(R (R Z885 u2 2) u26 26),(R (R Z885 u2 2) u26 26)⟩,(R u57 Z2518 57),Z3858,(R (R (R Z5358 u26 26) u90 90) u100 100)⟩,⟨⟨Z1427,(R (R (R Z7512 u28 28) u82 82) u88 88),Z1427,Z1427⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4755 u76 76) u84 84),(R Z5450 u100 100)⟩,⟨⟨(R (R (R (R Z1919 u69 69) u97 97) u102 102) u103 103),(R (R Z7809 u98 98) u104 104),(R (R (R (R Z1919 u69 69) u97 97) u102 102) u103 103),(R (R (R (R Z1919 u69 69) u97 97) u102 102) u103 103)⟩,(R (R Z3233 u61 61) u64 64),(R (R (R Z4940 u26 26) u90 90) u100 100),(R (R Z5742 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u1 Z395 1),(R (R (R Z7029 u52 52) u70 70) u104 104),(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R Z2320 u46 46) u61 61),Z3710,(R Z5251 u100 100)⟩,⟨⟨Z1023,(R (R Z7253 u28 28) u75 75),Z1023,Z1023⟩,(R Z2662 u99 99),(R (R Z4059 u26 26) u90 90),(R (R Z5375 u26 26) u90 90)⟩,⟨⟨(R u30 (R (R Z1521 u26 26) u29 29) 30),(R (R Z7557 u82 82) u104 104),(R u30 (R (R Z1521 u26 26) u29 29) 30),(R u30 (R (R Z1521 u26 26) u29 29) 30)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z4791 u26 26) u76 76) u90 90),(R (R Z5587 u100 100) u102 102)⟩,⟨(R u7 Z1990 7),Z3335,Z4987,(R (R Z5806 u107 107) u114 114)⟩⟩,⟨⟨⟨(R Z620 u29 29),(R (R Z7078 u74 74) u80 80),(R Z620 u29 29),(R Z620 u29 29)⟩,Z2402,Z3761,(R Z5300 u114 114)⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z7302 u80 80) u104 104),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4281 u26 26) u90 90),(R (R (R Z5391 u26 26) u90 90) u114 114)⟩,⟨⟨(R (R Z1631 u28 28) u64 64),(R Z7623 u104 104),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u57 Z3020 57),(R (R Z4842 u76 76) u100 100),Z5634⟩,⟨(R u57 Z2099 57),Z3446,(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R (R Z6888 u70 70) u74 74)⟩⟩,⟨⟨⟨(R u7 Z714 7),(R (R Z7148 u74 74) u98 98),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2472,Z3806,(R (R Z5342 u26 26) u90 90)⟩,⟨⟨(R Z1203 u8 8),(R (R (R Z7445 u28 28) u80 80) u98 98),(R Z1203 u8 8),(R Z1203 u8 8)⟩,Z2827,(R (R Z4469 u100 100) u102 102),(R (R (R Z5407 u26 26) u90 90) u114 114)⟩,⟨⟨Z1773,(R Z7727 u88 88),Z1773,Z1773⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z4870 u76 76) u107 107) u114 114),(R (R Z5678 u100 100) u107 107)⟩,⟨Z2213,Z3546,(R (R (R Z5127 u84 84) u100 100) u102 102),(R (R Z6913 u70 70) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6978 u70 70),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z2261,Z3658,(R (R Z5207 u26 26) u90 90)⟩,⟨⟨Z926,(R (R Z7217 u28 28) u75 75),Z926,Z926⟩,(R (R Z2585 u54 54) u58 58),Z3862,(R (R (R Z5362 u26 26) u90 90) u100 100)⟩,⟨⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z7520 u52 52) u82 82) u88 88),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2905,(R Z4771 u76 76),(R Z5462 u102 102)⟩,⟨⟨Z1925,(R (R (R Z7825 u52 52) u99 99) u104 104),Z1925,Z1925⟩,Z3256,(R (R Z4944 u26 26) u90 90),Z5766⟩⟩,⟨⟨⟨Z497,(R (R Z7049 u74 74) u75 75),Z497,Z497⟩,Z2339,Z3718,(R Z5264 u102 102)⟩,⟨⟨Z1076,(R (R Z7268 u75 75) u98 98),Z1076,Z1076⟩,Z2697,(R (R Z4143 u84 84) u100 100),(R (R Z5379 u26 26) u90 90)⟩,⟨⟨Z1572,(R Z7568 u28 28),Z1572,Z1572⟩,(R u121 Z2953 121),(R (R (R Z4795 u26 26) u76 76) u90 90),(R Z5604 u102 102)⟩,⟨Z2035,Z3373,(R Z5009 u102 102),(R Z5824 u114 114)⟩⟩,⟨⟨⟨Z652,(R (R (R Z7093 u52 52) u74 74) u82 82),Z652,Z652⟩,Z2409,Z3776,(R (R (R Z5316 u26 26) u90 90) u102 102)⟩,⟨⟨(R u7 Z1132 7),(R Z7330 u52 52),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2758,(R (R Z4297 u26 26) u90 90),(R (R Z5395 u26 26) u90 90)⟩,⟨⟨(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R Z7639 u88 88),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128)⟩,(R u57 Z3030 57),(R (R Z4847 u76 76) u100 100),(R Z5639 u114 114)⟩,⟨(R (R Z2157 u46 46) u58 58),Z3470,(R (R (R Z5080 u26 26) u84 84) u90 90),(R (R Z6892 u70 70) u74 74)⟩⟩,⟨⟨⟨(R u7 Z723 7),(R (R Z7158 u74 74) u104 104),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z2480 u46 46) u64 64),Z3826,(R (R (R Z5346 u26 26) u90 90) u114 114)⟩,⟨⟨(R u57 Z1250 57),(R (R Z7464 u80 80) u98 98),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2848,(R Z4595 u107 107),(R (R Z5411 u26 26) u90 90)⟩,⟨⟨Z1819,(R (R Z7742 u28 28) u98 98),Z1819,Z1819⟩,Z3106,(R Z4884 u76 76),(R Z5703 u100 100)⟩,⟨Z2245,Z3603,(R Z5173 u84 84),(R (R Z6925 u70 70) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z6993 u28 28) u70 70) u98 98),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R Z2292 u76 76) u100 100) u107 107),Z3672,(R Z5213 u107 107)⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R Z7223 u75 75),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,(R Z2634 u52 52),Z3875,(R (R (R Z5366 u26 26) u90 90) u102 102)⟩,⟨⟨(R u93 Z1487 93),(R (R (R Z7526 u28 28) u82 82) u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R (R Z2929 u88 88) u104 104) u128 128),(R Z4777 u76 76),(R (R Z5475 u107 107) u114 114)⟩,⟨⟨(R (R Z1945 u46 46) u54 54),(R (R Z7844 u52 52) u104 104),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R Z3260 u125 125) u128 128),(R (R Z4948 u26 26) u90 90),Z5785⟩⟩,⟨⟨⟨Z514,(R (R Z7061 u74 74) u99 99),Z514,Z514⟩,(R Z2346 u125 125),Z3735,Z5273⟩,⟨⟨Z1082,(R (R Z7281 u52 52) u75 75),Z1082,Z1082⟩,(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R Z4255 u26 26) u90 90),(R (R (R Z5383 u26 26) u90 90) u107 107)⟩,⟨⟨Z1586,(R (R Z7590 u28 28) u99 99),Z1586,Z1586⟩,(R u121 Z2961 121),(R (R Z4829 u76 76) u107 107),Z5613⟩,⟨Z2047,Z3388,Z5037,(R Z5859 u114 114)⟩⟩,⟨⟨⟨Z663,(R Z7103 u74 74),Z663,Z663⟩,(R (R (R Z2449 u79 79) u103 103) u107 107),Z3783,(R (R Z5320 u26 26) u90 90)⟩,⟨⟨(R u7 Z1145 7),(R (R Z7413 u28 28) u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2769 u125 125),(R (R Z4307 u26 26) u90 90),(R (R Z5399 u26 26) u90 90)⟩,⟨⟨Z1718,(R (R Z7694 u28 28) u88 88),Z1718,Z1718⟩,(R u57 Z3034 57),(R (R Z4852 u76 76) u102 102),(R (R Z5655 u100 100) u102 102)⟩,⟨(R (R Z2186 u74 74) u98 98),Z3501,(R (R (R Z5084 u26 26) u84 84) u90 90),(R (R (R Z6896 u70 70) u74 74) u104 104)⟩⟩,⟨⟨⟨Z771,(R (R (R Z7165 u52 52) u74 74) u104 104),Z771,Z771⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),Z3830,(R (R Z5350 u26 26) u90 90)⟩,⟨⟨(R Z1362 u28 28),(R (R Z7479 u80 80) u104 104),(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2856,(R Z4734 u76 76),(R (R Z5415 u26 26) u90 90)⟩,⟨⟨(R Z1839 u52 52),(R (R Z7750 u28 28) u99 99),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R Z3120 u128 128),(R (R (R Z4905 u26 26) u84 84) u90 90),(R Z5716 u102 102)⟩,⟨Z2249,Z3619,(R (R Z5195 u26 26) u90 90),(R (R Z6930 u52 52) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u8 8),(R (R (R Z7014 u52 52) u70 70) u98 98),(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,Z2310,Z3690,Z5240⟩,⟨⟨Z971,(R (R Z7244 u75 75) u88 88),Z971,Z971⟩,Z2644,Z3883,(R (R (R Z5371 u26 26) u90 90) u102 102)⟩,⟨⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R Z7544 u52 52) u82 82) u98 98),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R u57 Z2941 57),(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),Z5484⟩,⟨(R u7 Z1981 7),Z3321,Z4959,(R Z5794 u107 107)⟩⟩,⟨⟨⟨Z550,(R (R (R Z7072 u28 28) u74 74) u80 80),Z550,Z550⟩,(R u126 Z2386 126),Z3756,(R Z5286 u114 114)⟩,⟨⟨(R u30 Z1090 30),(R (R Z7290 u52 52) u75 75),(R u30 Z1090 30),(R u30 Z1090 30)⟩,Z2731,(R (R (R Z4269 u26 26) u90 90) u102 102),(R (R (R Z5387 u26 26) u90 90) u107 107)⟩,⟨⟨(R u30 Z1608 30),(R Z7596 u28 28),(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4835 u76 76),(R Z5621 u107 107)⟩,⟨Z2083,Z3425,(R (R (R Z5057 u26 26) u84 84) u90 90),(R (R (R Z6884 u70 70) u74 74) u75 75)⟩⟩,⟨⟨⟨(R (R (R Z702 u70 70) u80 80) u94 94),(R (R (R Z7130 u28 28) u74 74) u99 99),(R (R (R Z702 u70 70) u80 80) u94 94),(R (R (R Z702 u70 70) u80 80) u94 94)⟩,(R (R (R Z2453 u79 79) u103 103) u107 107),Z3789,(R (R Z5325 u26 26) u90 90)⟩,⟨⟨Z1193,(R (R (R Z7437 u80 80) u88 88) u99 99),Z1193,Z1193⟩,(R u126 Z2813 126),Z4343,(R (R (R Z5403 u26 26) u90 90) u114 114)⟩,⟨⟨Z1726,(R (R Z7714 u88 88) u99 99),Z1726,Z1726⟩,(R u121 Z3055 121),(R (R Z4862 u76 76) u114 114),(R Z5665 u100 100)⟩,⟨Z2198,Z3521,(R Z5097 u84 84),(R (R Z6900 u70 70) u74 74)⟩⟩,⟨⟨⟨(R u1 Z814 1),(R (R Z7186 u52 52) u75 75),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u57 Z2509 57),Z3835,(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107)⟩,⟨⟨Z1372,(R (R Z7486 u52 52) u80 80),Z1372,Z1372⟩,(R (R Z2876 u87 87) u103 103),(R Z4747 u76 76),(R Z5434 u107 107)⟩,⟨⟨Z1879,(R (R Z7762 u28 28) u104 104),Z1879,Z1879⟩,(R u126 Z3207 126),(R Z4926 u102 102),(R (R Z5724 u102 102) u107 107)⟩,⟨Z2253,Z3642,(R (R (R Z5199 u26 26) u90 90) u107 107),(R (R (R Z6939 u70 70) u80 80) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6955 u70 70) u82 82),(R u1 Z16 1),(R u1 Z16 1)⟩,Z2258,Z3653,(R (R Z5204 u26 26) u90 90)⟩,⟨⟨Z917,(R (R Z7211 u75 75) u82 82),Z917,Z917⟩,(R u121 Z2544 121),Z3859,(R (R (R Z5359 u26 26) u90 90) u100 100)⟩,⟨⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z7514 u82 82) u88 88) u98 98),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z4756 u76 76) u84 84) u100 100),(R Z5451 u100 100)⟩,⟨⟨(R (R (R (R Z1920 u69 69) u97 97) u102 102) u103 103),(R (R (R Z7810 u52 52) u98 98) u104 104),(R (R (R (R Z1920 u69 69) u97 97) u102 102) u103 103),(R (R (R (R Z1920 u69 69) u97 97) u102 102) u103 103)⟩,(R (R Z3234 u61 61) u64 64),(R (R (R Z4941 u26 26) u90 90) u102 102),(R Z5754 u107 107)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R (R Z7042 u74 74) u75 75) u88 88),(R u1 Z398 1),(R u1 Z398 1)⟩,Z2332,Z3712,(R (R Z5252 u100 100) u114 114)⟩,⟨⟨(R Z1044 u29 29),(R (R Z7254 u28 28) u75 75),(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R Z2663 u99 99),Z4083,(R (R (R Z5376 u26 26) u90 90) u114 114)⟩,⟨⟨Z1553,(R (R (R Z7559 u52 52) u82 82) u104 104),Z1553,Z1553⟩,(R u121 Z2949 121),(R (R (R Z4792 u26 26) u76 76) u90 90),(R Z5588 u100 100)⟩,⟨(R u7 Z1992 7),Z3337,Z4988,(R Z5808 u107 107)⟩⟩,⟨⟨⟨Z621,(R (R (R Z7080 u52 52) u74 74) u80 80),Z621,Z621⟩,Z2404,Z3762,(R Z5302 u114 114)⟩,⟨⟨(R (R (R Z1126 u70 70) u88 88) u94 94),(R Z7303 u80 80),(R (R (R Z1126 u70 70) u88 88) u94 94),(R (R (R Z1126 u70 70) u88 88) u94 94)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4283 u26 26) u90 90),(R (R Z5392 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R Z7625 u52 52) u104 104),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,(R u57 Z3021 57),(R (R (R Z4843 u76 76) u100 100) u114 114),Z5635⟩,⟨(R u57 Z2102 57),Z3447,(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),(R (R Z6889 u70 70) u74 74)⟩⟩,⟨⟨⟨(R u7 Z716 7),(R (R (R Z7150 u52 52) u74 74) u98 98),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z2475 u46 46) u64 64),Z3808,(R (R (R Z5343 u26 26) u90 90) u107 107)⟩,⟨⟨(R Z1205 u8 8),(R (R (R Z7446 u28 28) u80 80) u99 99),(R Z1205 u8 8),(R Z1205 u8 8)⟩,Z2830,(R Z4499 u100 100),(R (R Z5408 u26 26) u90 90)⟩,⟨⟨Z1787,(R (R Z7733 u28 28) u98 98),Z1787,Z1787⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4874 u76 76) u107 107),(R (R Z5679 u100 100) u107 107)⟩,⟨Z2242,Z3547,(R (R Z5141 u84 84) u102 102),(R (R (R Z6915 u52 52) u70 70) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z6986 u70 70) u88 88),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z2262,Z3663,(R Z5210 u100 100)⟩,⟨⟨Z938,(R (R Z7219 u75 75) u98 98),Z938,Z938⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3863,(R (R (R Z5363 u26 26) u90 90) u102 102)⟩,⟨⟨(R (R Z1445 u76 76) u84 84),(R (R Z7522 u28 28) u82 82),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R (R Z2925 u104 104) u128 128),(R (R Z4772 u76 76) u100 100),Z5469⟩,⟨⟨Z1928,(R (R Z7828 u52 52) u99 99),Z1928,Z1928⟩,Z3257,(R (R Z4945 u26 26) u90 90),(R Z5768 u114 114)⟩⟩,⟨⟨⟨Z500,(R (R (R Z7051 u52 52) u74 74) u75 75),Z500,Z500⟩,(R Z2342 u125 125),Z3719,(R Z5265 u102 102)⟩,⟨⟨Z1077,(R (R (R Z7270 u52 52) u75 75) u98 98),Z1077,Z1077⟩,(R (R Z2713 u100 100) u114 114),(R (R Z4191 u26 26) u90 90),(R (R Z5380 u26 26) u90 90)⟩,⟨⟨(R Z1574 u29 29),(R (R Z7578 u28 28) u88 88),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u121 Z2955 121),(R (R (R Z4796 u26 26) u76 76) u90 90),(R Z5607 u102 102)⟩,⟨Z2041,Z3382,(R Z5022 u107 107),(R Z5825 u114 114)⟩⟩,⟨⟨⟨Z653,(R (R Z7097 u28 28) u74 74),Z653,Z653⟩,Z2411,Z3778,(R (R Z5317 u26 26) u90 90)⟩,⟨⟨(R u7 Z1135 7),(R Z7359 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2761,(R (R Z4299 u26 26) u90 90),(R (R Z5396 u26 26) u90 90)⟩,⟨⟨(R u1 Z1663 1),(R Z7661 u98 98),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z3031 57),(R (R Z4848 u76 76) u100 100),(R Z5640 u114 114)⟩,⟨(R (R Z2159 u46 46) u58 58),Z3471,(R (R (R Z5081 u26 26) u84 84) u90 90),(R (R (R Z6893 u70 70) u74 74) u98 98)⟩⟩,⟨⟨⟨(R u7 Z725 7),(R (R Z7161 u52 52) u74 74),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2481,Z3827,(R (R Z5347 u26 26) u90 90)⟩,⟨⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z7466 u52 52) u80 80) u98 98),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2851,Z4623,(R (R Z5412 u26 26) u90 90)⟩,⟨⟨Z1820,(R (R (R Z7743 u28 28) u98 98) u104 104),Z1820,Z1820⟩,Z3117,(R Z4885 u76 76),(R Z5712 u102 102)⟩,⟨Z2246,Z3611,(R Z5174 u84 84),(R Z6926 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z6995 u28 28) u70 70),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R Z2293 u76 76) u100 100) u107 107),Z3675,Z5215⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z7240 u75 75) u88 88) u98 98),(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,(R Z2635 u52 52),Z3880,(R (R (R (R Z5367 u26 26) u90 90) u102 102) u114 114)⟩,⟨⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z7528 u28 28) u82 82),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R (R (R Z2930 u88 88) u104 104) u128 128),(R Z4781 u76 76),(R Z5478 u107 107)⟩,⟨⟨(R (R Z1948 u46 46) u54 54),(R (R Z7848 u52 52) u104 104),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R Z3261 u125 125) u128 128),(R (R Z4949 u26 26) u90 90),(R (R Z5790 u107 107) u114 114)⟩⟩,⟨⟨⟨Z515,(R (R Z7063 u74 74) u104 104),Z515,Z515⟩,(R u126 Z2377 126),Z3737,Z5276⟩,⟨⟨(R u30 Z1084 30),(R (R Z7284 u75 75) u104 104),(R u30 Z1084 30),(R u30 Z1084 30)⟩,(R (R Z2717 u84 84) u100 100),(R (R Z4261 u26 26) u90 90),(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114)⟩,⟨⟨(R u93 Z1592 93),(R Z7591 u28 28),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u121 Z2962 121),(R (R Z4832 u76 76) u114 114),Z5615⟩,⟨(R Z2052 u8 8),Z3415,Z5038,(R Z5861 u114 114)⟩⟩,⟨⟨⟨(R Z674 u46 46),(R (R Z7124 u74 74) u88 88),(R Z674 u46 46),(R Z674 u46 46)⟩,(R (R Z2450 u79 79) u107 107),Z3784,(R (R (R Z5321 u26 26) u90 90) u114 114)⟩,⟨⟨(R u7 Z1146 7),(R (R Z7421 u52 52) u80 80),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2770 u125 125),(R (R Z4311 u26 26) u90 90),(R (R Z5400 u26 26) u90 90)⟩,⟨⟨Z1720,(R (R (R Z7695 u28 28) u52 52) u88 88),Z1720,Z1720⟩,(R u121 Z3045 121),(R (R Z4856 u76 76) u102 102),(R (R Z5659 u100 100) u102 102)⟩,⟨(R (R Z2187 u74 74) u98 98),Z3509,(R (R (R Z5085 u26 26) u84 84) u90 90),(R (R Z6897 u70 70) u74 74)⟩⟩,⟨⟨⟨Z774,(R Z7167 u74 74),Z774,Z774⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),Z3831,(R (R Z5351 u26 26) u90 90)⟩,⟨⟨(R Z1363 u28 28),(R (R Z7480 u80 80) u104 104),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2862,(R (R (R Z4735 u26 26) u76 76) u90 90),(R (R Z5416 u26 26) u90 90)⟩,⟨⟨(R (R Z1842 u4 4) u52 52),(R (R Z7753 u28 28) u99 99),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,(R Z3123 u128 128),(R Z4914 u84 84),(R (R Z5718 u102 102) u107 107)⟩,⟨Z2250,Z3620,(R (R (R Z5196 u26 26) u90 90) u100 100),(R (R (R Z6935 u70 70) u80 80) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R (R u7 Z317 7) u8 8),(R (R (R Z7020 u52 52) u70 70) u99 99),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,(R (R Z2316 u46 46) u61 61),Z3691,(R (R Z5247 u100 100) u102 102)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R (R Z7249 u28 28) u75 75) u98 98),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,Z2646,Z3884,(R (R (R Z5372 u26 26) u90 90) u102 102)⟩,⟨⟨(R u62 (R u30 Z1515 30) 62),(R (R Z7548 u82 82) u99 99),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R u57 Z2945 57),(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),(R Z5498 u114 114)⟩,⟨(R u7 Z1984 7),Z3323,(R Z4979 u100 100),(R (R Z5796 u107 107) u114 114)⟩⟩,⟨⟨⟨Z553,(R (R (R Z7074 u74 74) u80 80) u98 98),Z553,Z553⟩,(R u126 Z2390 126),Z3758,Z5288⟩,⟨⟨(R u30 Z1093 30),(R (R Z7297 u28 28) u80 80),(R u30 Z1093 30),(R u30 Z1093 30)⟩,Z2738,(R (R (R Z4271 u26 26) u90 90) u102 102),(R (R (R Z5388 u26 26) u90 90) u107 107)⟩,⟨⟨(R u30 Z1609 30),(R Z7608 u98 98),(R u30 Z1609 30),(R u30 Z1609 30)⟩,(R u126 (R u121 Z2997 121) 126),(R (R (R Z4838 u76 76) u100 100) u102 102),(R Z5626 u114 114)⟩,⟨(R u57 Z2086 57),Z3427,(R Z5066 u84 84),(R (R Z6885 u70 70) u74 74)⟩⟩,⟨⟨⟨(R (R (R (R Z704 u70 70) u74 74) u80 80) u94 94),(R (R (R Z7132 u28 28) u74 74) u104 104),(R (R (R (R Z704 u70 70) u74 74) u80 80) u94 94),(R (R (R (R Z704 u70 70) u74 74) u80 80) u94 94)⟩,Z2454,Z3801,(R (R Z5326 u26 26) u90 90)⟩,⟨⟨Z1195,(R (R (R Z7439 u80 80) u88 88) u104 104),Z1195,Z1195⟩,(R (R Z2821 u102 102) u114 114),Z4439,(R (R (R Z5404 u26 26) u90 90) u114 114)⟩,⟨⟨Z1729,(R (R (R Z7716 u52 52) u88 88) u99 99),Z1729,Z1729⟩,(R u121 Z3057 121),(R Z4864 u76 76),(R Z5670 u100 100)⟩,⟨Z2207,Z3524,(R Z5100 u84 84),(R (R Z6904 u70 70) u75 75)⟩⟩,⟨⟨⟨(R u1 Z817 1),(R (R Z7189 u75 75) u80 80),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u57 Z2512 57),Z3837,(R (R (R Z5355 u26 26) u90 90) u100 100)⟩,⟨⟨(R Z1390 u75 75),(R (R Z7488 u52 52) u80 80),(R Z1390 u75 75),(R Z1390 u75 75)⟩,(R (R Z2877 u87 87) u103 103),(R Z4748 u76 76),(R Z5437 u114 114)⟩,⟨⟨Z1885,(R Z7763 u28 28),Z1885,Z1885⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z4930,(R Z5725 u102 102)⟩,⟨Z2254,Z3644,(R (R Z5200 u26 26) u90 90),(R (R Z6940 u70 70) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z6961 u28 28) u70 70),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z2259,Z3654,(R (R Z5205 u26 26) u90 90)⟩,⟨⟨Z921,(R (R Z7212 u75 75) u82 82),Z921,Z921⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3860,(R (R (R Z5360 u26 26) u90 90) u100 100)⟩,⟨⟨(R (R Z1442 u84 84) u90 90),(R (R Z7518 u82 82) u88 88),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R Z2903 u52 52) u64 64),(R (R Z4765 u76 76) u84 84),(R Z5453 u100 100)⟩,⟨⟨(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R Z7813 u52 52) u98 98),(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R (R Z1921 u69 69) u102 102) u103 103)⟩,(R (R Z3235 u61 61) u64 64),(R (R Z4942 u26 26) u90 90),(R Z5757 u107 107)⟩⟩,⟨⟨⟨Z453,(R (R (R Z7043 u28 28) u74 74) u75 75),Z453,Z453⟩,Z2334,Z3713,(R Z5257 u100 100)⟩,⟨⟨(R u93 Z1058 93),(R (R (R Z7255 u28 28) u52 52) u75 75),(R u93 Z1058 93),(R u93 Z1058 93)⟩,(R Z2664 u99 99),(R (R (R Z4125 u26 26) u84 84) u90 90),(R (R Z5377 u26 26) u90 90)⟩,⟨⟨Z1560,(R Z7561 u82 82),Z1560,Z1560⟩,(R u121 Z2951 121),(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114),(R Z5591 u100 100)⟩,⟨(R u7 Z1993 7),Z3341,(R Z4995 u100 100),(R Z5811 u107 107)⟩⟩,⟨⟨⟨(R u93 Z635 93),(R (R (R Z7085 u28 28) u74 74) u82 82),(R u93 Z635 93),(R u93 Z635 93)⟩,Z2405,Z3763,(R (R Z5314 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1127 u70 70) u82 82) u94 94),(R (R Z7305 u52 52) u80 80),(R (R (R Z1127 u70 70) u82 82) u94 94),(R (R (R Z1127 u70 70) u82 82) u94 94)⟩,Z2749,(R (R (R Z4291 u26 26) u90 90) u114 114),(R (R Z5393 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z7627,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,(R u57 Z3022 57),(R (R Z4845 u76 76) u100 100),Z5636⟩,⟨(R u121 Z2115 121),Z3454,(R (R (R Z5078 u26 26) u84 84) u90 90),(R (R (R Z6890 u70 70) u74 74) u88 88)⟩⟩,⟨⟨⟨(R u7 Z719 7),(R (R Z7154 u74 74) u99 99),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z2477 u46 46) u64 64),Z3823,(R (R Z5344 u26 26) u90 90)⟩,⟨⟨(R Z1207 u8 8),(R (R (R Z7448 u28 28) u80 80) u104 104),(R Z1207 u8 8),(R Z1207 u8 8)⟩,Z2833,(R Z4539 u102 102),(R (R Z5409 u26 26) u90 90)⟩,⟨⟨Z1788,(R (R Z7734 u28 28) u99 99),Z1788,Z1788⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4875 u76 76) u107 107),(R Z5691 u100 100)⟩,⟨Z2243,Z3572,(R (R Z5160 u84 84) u107 107),(R (R Z6922 u28 28) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z6988 u70 70) u88 88),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z2280,Z3670,(R Z5211 u102 102)⟩,⟨⟨Z940,(R (R Z7220 u75 75) u99 99),Z940,Z940⟩,Z2613,Z3866,(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107)⟩,⟨⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z7523 u28 28) u82 82) u98 98),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R (R Z2926 u88 88) u128 128),(R (R Z4773 u76 76) u102 102),(R Z5473 u107 107)⟩,⟨⟨Z1931,(R (R Z7830 u52 52) u99 99),Z1931,Z1931⟩,(R (R Z3258 u125 125) u128 128),(R (R (R Z4946 u26 26) u90 90) u114 114),Z5772⟩⟩,⟨⟨⟨Z503,(R (R Z7058 u28 28) u74 74),Z503,Z503⟩,(R Z2344 u125 125),Z3722,(R Z5267 u102 102)⟩,⟨⟨Z1079,(R (R (R Z7276 u52 52) u75 75) u99 99),Z1079,Z1079⟩,(R (R Z2714 u84 84) u114 114),Z4215,(R (R Z5381 u26 26) u90 90)⟩,⟨⟨(R u93 Z1580 93),(R Z7588 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u121 Z2956 121),(R (R (R Z4797 u26 26) u76 76) u90 90),(R Z5608 u107 107)⟩,⟨Z2042,Z3384,Z5029,(R Z5827 u114 114)⟩⟩,⟨⟨⟨Z654,(R (R Z7099 u74 74) u98 98),Z654,Z654⟩,Z2413,Z3780,(R (R (R Z5318 u26 26) u90 90) u107 107)⟩,⟨⟨(R u7 Z1137 7),(R (R (R Z7401 u28 28) u80 80) u82 82),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2766 u125 125),(R (R Z4303 u26 26) u90 90),(R (R (R Z5397 u26 26) u90 90) u114 114)⟩,⟨⟨(R u1 Z1666 1),(R (R (R Z7689 u28 28) u88 88) u98 98),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z3032 57),(R (R Z4849 u76 76) u102 102),(R Z5642 u114 114)⟩,⟨(R (R Z2162 u46 46) u58 58),Z3489,(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114),(R (R (R Z6894 u70 70) u74 74) u99 99)⟩⟩,⟨⟨⟨Z765,(R (R Z7163 u74 74) u104 104),Z765,Z765⟩,(R (R Z2501 u104 104) u128 128),Z3828,(R (R Z5348 u26 26) u90 90)⟩,⟨⟨Z1341,(R (R (R Z7472 u52 52) u80 80) u99 99),Z1341,Z1341⟩,Z2852,Z4667,(R (R Z5413 u26 26) u90 90)⟩,⟨⟨Z1823,(R (R Z7744 u28 28) u98 98),Z1823,Z1823⟩,(R Z3118 u128 128),(R Z4886 u76 76),(R Z5713 u102 102)⟩,⟨Z2247,Z3613,(R Z5186 u84 84),(R (R Z6927 u70 70) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u8 8),(R (R (R Z6996 u28 28) u70 70) u104 104),(R (R Z268 u2 2) u8 8),(R (R Z268 u2 2) u8 8)⟩,(R (R Z2294 u76 76) u100 100),Z3677,(R Z5235 u100 100)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z7241 u75 75) u88 88) u99 99),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,(R Z2637 u52 52),Z3881,(R (R (R Z5369 u26 26) u90 90) u102 102)⟩,⟨⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R Z7529 u28 28) u52 52) u82 82),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R u57 Z2939 57),(R (R (R Z4784 u26 26) u76 76) u90 90),(R Z5479 u107 107)⟩,⟨⟨(R (R Z1949 u46 46) u54 54),(R Z7852 u52 52),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R Z3263 u125 125),(R (R Z4950 u26 26) u90 90),(R Z5792 u107 107)⟩⟩,⟨⟨⟨Z519,(R Z7064 u74 74),Z519,Z519⟩,(R u126 Z2380 126),Z3738,(R (R Z5279 u107 107) u114 114)⟩,⟨⟨(R u30 Z1087 30),(R (R (R Z7285 u52 52) u75 75) u104 104),(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R Z4263 u26 26) u90 90),(R (R (R Z5385 u26 26) u90 90) u107 107)⟩,⟨⟨(R (R Z1604 u79 79) u87 87),(R (R Z7592 u28 28) u104 104),(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,(R u121 Z2963 121),(R Z4833 u76 76),Z5616⟩,⟨(R Z2053 u8 8),Z3417,Z5039,(R (R Z6114 u74 74) u82 82)⟩⟩,⟨⟨⟨(R (R (R (R Z699 u70 70) u74 74) u80 80) u94 94),(R (R Z7128 u28 28) u74 74),(R (R (R (R Z699 u70 70) u74 74) u80 80) u94 94),(R (R (R (R Z699 u70 70) u74 74) u80 80) u94 94)⟩,(R (R Z2451 u79 79) u103 103),Z3786,(R (R Z5323 u26 26) u90 90)⟩,⟨⟨(R u7 Z1148 7),(R (R (R Z7434 u28 28) u80 80) u88 88),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2800 126),(R Z4321 u100 100),(R (R Z5401 u26 26) u90 90)⟩,⟨⟨Z1723,(R (R Z7708 u88 88) u98 98),Z1723,Z1723⟩,(R u121 Z3046 121),(R (R Z4859 u76 76) u107 107),(R (R Z5661 u100 100) u102 102)⟩,⟨(R (R Z2188 u74 74) u98 98),Z3512,(R (R (R Z5086 u26 26) u84 84) u90 90),(R (R Z6898 u70 70) u74 74)⟩⟩,⟨⟨⟨Z777,(R (R Z7170 u52 52) u74 74),Z777,Z777⟩,(R (R (R Z2506 u80 80) u104 104) u128 128),Z3832,(R (R (R (R Z5352 u26 26) u90 90) u100 100) u102 102)⟩,⟨⟨(R Z1364 u28 28),(R (R (R Z7481 u52 52) u80 80) u104 104),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2874 u87 87) u103 103),(R (R Z4742 u76 76) u107 107),(R (R Z5417 u26 26) u90 90)⟩,⟨⟨(R (R Z1844 u4 4) u52 52),(R (R Z7754 u28 28) u104 104),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,(R u126 Z3204 126),(R (R Z4921 u26 26) u90 90),(R (R (R Z5719 u102 102) u107 107) u114 114)⟩,⟨Z2251,Z3632,(R (R (R Z5197 u26 26) u90 90) u102 102),(R (R (R Z6936 u28 28) u70 70) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z389 1),(R Z7024 u70 70),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z2318 u46 46) u61 61),Z3707,(R (R Z5249 u100 100) u107 107)⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z7250 u28 28) u75 75) u99 99),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,(R Z2660 u99 99),Z3885,(R (R (R Z5373 u26 26) u90 90) u107 107)⟩,⟨⟨(R u62 (R u30 Z1516 30) 62),(R (R (R Z7550 u52 52) u82 82) u99 99),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R u57 Z2946 57),(R (R (R Z4789 u26 26) u76 76) u90 90),Z5505⟩,⟨(R u7 Z1986 7),Z3327,(R Z4982 u107 107),(R Z5800 u107 107)⟩⟩,⟨⟨⟨Z559,(R (R (R Z7075 u74 74) u80 80) u99 99),Z559,Z559⟩,(R u126 Z2393 126),Z3759,(R Z5292 u114 114)⟩,⟨⟨(R Z1099 u54 54),(R (R Z7299 u80 80) u98 98),(R Z1099 u54 54),(R Z1099 u54 54)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4275 u26 26) u90 90),(R (R (R Z5389 u26 26) u90 90) u107 107)⟩,⟨⟨Z1614,(R Z7614 u99 99),Z1614,Z1614⟩,Z3018,(R (R Z4839 u76 76) u100 100),Z5628⟩,⟨(R u57 Z2089 57),Z3441,(R (R (R Z5073 u26 26) u84 84) u90 90),(R (R (R Z6886 u70 70) u74 74) u80 80)⟩⟩,⟨⟨⟨(R u7 Z707 7),(R (R Z7146 u74 74) u98 98),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2461,Z3803,(R (R (R Z5340 u26 26) u90 90) u100 100)⟩,⟨⟨Z1197,(R (R Z7440 u80 80) u88 88),Z1197,Z1197⟩,Z2825,Z4443,(R (R (R Z5405 u26 26) u90 90) u114 114)⟩,⟨⟨(R Z1734 u2 2),(R (R Z7723 u88 88) u104 104),(R Z1734 u2 2),(R Z1734 u2 2)⟩,(R u121 Z3059 121),(R Z4866 u76 76),(R (R Z5673 u100 100) u107 107)⟩,⟨Z2210,Z3530,(R Z5120 u84 84),(R (R (R Z6906 u70 70) u75 75) u88 88)⟩⟩,⟨⟨⟨Z868,(R (R (R Z7197 u75 75) u80 80) u104 104),Z868,Z868⟩,(R u57 Z2515 57),Z3840,(R (R (R Z5356 u26 26) u90 90) u100 100)⟩,⟨⟨(R Z1391 u75 75),(R (R Z7491 u28 28) u82 82),(R Z1391 u75 75),(R Z1391 u75 75)⟩,Z2878,(R (R Z4751 u76 76) u84 84),(R (R Z5443 u100 100) u102 102)⟩,⟨⟨Z1893,(R (R Z7764 u28 28) u52 52),Z1893,Z1893⟩,Z3211,(R (R Z4937 u26 26) u90 90),(R (R Z5732 u102 102) u114 114)⟩,⟨Z2255,Z3645,(R (R Z5201 u26 26) u90 90),(R (R (R Z6941 u70 70) u80 80) u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18244 ok18244)
