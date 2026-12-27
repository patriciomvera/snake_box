import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s28207 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963870381587218472) (lf 90117) (lf 90117)) (node (lf 29140078370853) (lf 8486511196778003169364) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564270217) (lf 138002266783818) (lf 14564270217) (lf 14564270217)) (lf 7986798647)) (node (node (lf 13490004101) (lf 8412724198492798189612) (lf 13490004101) (lf 13490004101)) (node (lf 3288719403) (lf 1130494775062216712) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522515988) (lf 972878683709308936) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3162407)) (node (node (lf 10403094675) (lf 864791188308705334) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 1103469879702585366) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810651) (lf 118757591285786) (lf 1810651) (lf 1810651)) (lf 3441003)) (node (node (lf 14832328853) (lf 1117018059967332410) (lf 14832328853) (lf 14832328853)) (node (lf 13624729795) (lf 134702523777060) (lf 13624729795) (lf 13624729795)) (node (lf 16712081637) (lf 130855037943876) (lf 16712081637) (lf 16712081637)) (lf 109955995090951))) (node (node (node (lf 1597573) (lf 13690830888) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 8412724221582542372950) (lf 56628540153895) (lf 56628540153895)) (node (lf 981897982089117834) (lf 1130525565012131902) (lf 981897982089117834) (lf 981897982089117834)) (lf 2056411)) (node (node (lf 11611021453) (lf 136347495383092) (lf 11611021453) (lf 11611021453)) (node (lf 16040452267) (lf 1130522262853320712) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 12349177868) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309873)) (node (node (lf 10256777044238822162438) (lf 981884781439172662) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16711688377) (lf 16845553686) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926440472734) (lf 7969759141945038684196) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3449251)) (node (node (lf 6375596059) (lf 8043735284817523802176) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 1103478676869480486) (lf 125907840311491) (lf 125907840311491)) (lf 62129856929839) (lf 963875882433953856))) (node (node (node (lf 4630585349) (lf 15435874344) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 8855446081551400173658) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989323) (lf 1103503967784779846) (lf 6375989323) (lf 6375989323)) (lf 3178761)) (node (node (lf 1187975) (lf 13422362676) (lf 1187975) (lf 1187975)) (node (lf 91882494649641645491159056) (lf 1103489670241091596) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53332287348809) (lf 5903651740395191353366) (lf 53332287348809) (lf 53332287348809)) (lf 3227975)) (node (node (lf 12416458903) (lf 1035933474257109050) (lf 12416458903) (lf 12416458903)) (node (lf 96111964126363120197550110) (lf 1130514567479771162) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 972878685722574886) (lf 7181492323) (lf 7181492323)) (lf 136348502523944)) (node (node (lf 1297071879269629968) (lf 136352327729216) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 47833655337027) (lf 1103478677137915946) (lf 47833655337027) (lf 47833655337027)) (lf 16175186096) (lf 1008923973335646294))) (node (node (node (lf 1105927) (lf 981879282807029804) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 136354475212896) (lf 1417261) (lf 1417261)) (node (lf 5704933395) (lf 1130534363252768862) (lf 5704933395) (lf 5704933395)) (lf 3162391)) (node (node (lf 2214731789) (lf 1117010363385823284) (lf 2214731789) (lf 2214731789)) (node (lf 100067571941522) (lf 1130494775867523092) (lf 100067571941522) (lf 100067571941522)) (node (lf 16711950553) (lf 107762206408726) (lf 16711950553) (lf 16711950553)) (lf 3440987)) (node (node (lf 972865490509791368) (lf 1080980466318344250) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115691389089) (lf 1103490771094913056) (lf 106115691389089) (lf 106115691389089)) (node (lf 13208400242012121219142) (lf 972881985465417790) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 425995)) (node (node (lf 1335331) (lf 9150539935839179931724) (lf 1335331) (lf 1335331)) (node (lf 8486466154191170060422) (lf 1103489672657010736) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2023603) (lf 1026915279751708712)))) (node (node (node (node (lf 286727) (lf 7114014760) (lf 286727) (lf 286727)) (node (lf 88253503491431971867082756) (lf 123159530176596) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 58829979639883) (lf 138003206307928) (lf 58829979639883) (lf 58829979639883)) (lf 16577781975)) (node (node (lf 221195) (lf 126455380754476) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 134702523547656) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 107761266884616) (lf 119311307415701) (lf 119311307415701)) (lf 3309863)) (node (node (lf 7748434236364146507923) (lf 1035927976698921014) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 1130494776001740822) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804045) (lf 12349341728) (lf 14832804045) (lf 14832804045)) (lf 3285391)) (node (node (lf 87971266199692) (lf 1117019159478976570) (lf 87971266199692) (lf 87971266199692)) (node (lf 8338874188302428700867) (lf 1103489671851704356) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136355549855972) (lf 130855172161606) (lf 136355549855972) (lf 136355549855972)) (lf 119856096297018))) (node (node (node (lf 1597575) (lf 1117009263874179112) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 8486529212276024311894) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 182524098199564) (lf 16443277380) (lf 182524098199564) (lf 182524098199564)) (lf 3162371)) (node (node (lf 13758472325) (lf 963875879145439284) (lf 13758472325) (lf 13758472325)) (node (lf 8781505959783715651750) (lf 1103463281961631756) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110881943) (lf 7969732111551181389844) (lf 122610110881943) (lf 122610110881943)) (lf 3506485)) (node (node (lf 12282159251) (lf 1035927976967716918) (lf 12282159251) (lf 12282159251)) (node (lf 3959775259) (lf 1130534358420930582) (lf 3959775259) (lf 3959775259)) (node (lf 193520556818520) (lf 999900283352629284) (lf 193520556818520) (lf 193520556818520)) (lf 3187075)) (node (node (lf 10805829787) (lf 8265105220901695832128) (lf 10805829787) (lf 10805829787)) (node (lf 112713432342661) (lf 1103486373450989606) (lf 112713432342661) (lf 112713432342661)) (lf 13503521126143666798638) (lf 12885426187))) (node (node (node (lf 4630683653) (lf 16107044904) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 126458467762266) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 16845979722) (lf 7449862223) (lf 7449862223)) (lf 3293449)) (node (node (lf 1302667) (lf 13690830900) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 16845471756) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769429) (lf 87970996813846) (lf 66526963769429) (lf 66526963769429)) (lf 3408201)) (node (node (lf 14564139159) (lf 954873077803057210) (lf 14564139159) (lf 14564139159)) (node (lf 106115691372719) (lf 1130525562596212762) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007331) (lf 108862791794726) (lf 15504007331) (lf 15504007331)) (lf 9328607284)) (node (node (lf 1319071) (lf 954873079279550536) (lf 1319071) (lf 1319071)) (node (lf 98531217785703672605851654) (lf 1103489672254357546) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 811091) (lf 1117010364392734806))) (node (node (node (lf 581639) (lf 1116987273641410604) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 136355548954736) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 82472499068936) (lf 14295916739) (lf 14295916739)) (lf 3293463)) (node (node (lf 3288604689) (lf 123152416636980) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 134702523645972) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 130851950936086) (lf 52232909840411) (lf 52232909840411)) (lf 3440993)) (node (node (lf 1269787) (lf 1008923970718318650) (lf 1269787) (lf 1269787)) (node (lf 106115624272048) (lf 16845635616) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007335) (lf 13557497930) (lf 15504007335) (lf 15504007335)) (lf 900819990092513334)) (node (node (lf 11208532131) (lf 981896876067078220) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 16443113520) (lf 48933166964805) (lf 48933166964805)) (lf 1859795) (lf 3892740136)))) (node (node (node (node (lf 286739) (lf 12885426216) (lf 286739) (lf 286739)) (node (lf 94569074278532) (lf 14227947604) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385855918090) (lf 138004682702958) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 206716307161176)) (node (node (lf 1269899) (lf 954863182198259764) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 1103489669972656136) (lf 7449468967) (lf 7449468967)) (node (lf 9002984002601856041108) (lf 118756383326216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195179)) (node (node (lf 1243022085866012676) (lf 8486421108292781178934) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9076653869361651925158) (lf 138001058545686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 107762877497376) (lf 53332690034775) (lf 53332690034775)) (lf 3457393)) (node (node (lf 120957017686156) (lf 16107044922) (lf 120957017686156) (lf 120957017686156)) (node (lf 55531042054213) (lf 1130514568150859812) (lf 55531042054213) (lf 55531042054213)) (lf 136355549839560) (lf 7114014727))) (node (node (node (lf 1335443) (lf 1117010363385823272) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 125358687682646) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849485) (lf 1103503967650562116) (lf 121509793849485) (lf 121509793849485)) (lf 3227907)) (node (node (lf 139275) (lf 12885426228) (lf 139275) (lf 139275)) (node (lf 62125695672361) (lf 1103472078054785036) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061571222) (lf 972878684514615316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244351)) (node (node (lf 14429905047) (lf 136351656640566) (lf 14429905047) (lf 14429905047)) (node (lf 483373) (lf 1130494776270176282) (lf 483373) (lf 483373)) (node (lf 123709958095064) (lf 108862657576996) (lf 123709958095064) (lf 123709958095064)) (lf 9060024331)) (node (node (lf 10671579287) (lf 119859653066816) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 1130512369261789222) (lf 125908377182341) (lf 125908377182341)) (lf 131957436235950) (lf 13422878792))) (node (node (node (lf 11074084997) (lf 1026915279751774252) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 9150612004428334268512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 1130534361910591562) (lf 14966972615) (lf 14966972615)) (lf 3260685)) (node (node (lf 1433735) (lf 1035944469373550644) (lf 1433735) (lf 1433735)) (node (lf 864788446912544912) (lf 1103464382010146836) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101272279) (lf 93468555034646) (lf 15101272279) (lf 15101272279)) (lf 3293515)) (node (node (lf 12416360585) (lf 1080973869248479290) (lf 12416360585) (lf 12416360585)) (node (lf 105565935550622) (lf 1130494776672829472) (lf 105565935550622) (lf 105565935550622)) (node (lf 1603336999258325028) (lf 7453340383171314171946) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 117656804573236)) (node (node (lf 1319057) (lf 8265105225299742343240) (lf 1319057) (lf 1319057)) (node (lf 118210990497987) (lf 16443064362) (lf 118210990497987) (lf 118210990497987)) (lf 2023669) (lf 1117015861950873696))) (node (node (node (lf 1630343) (lf 8412634126500250615852) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 1103464381204840456) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 90169080578056) (lf 14430134419) (lf 14430134419)) (lf 3277083)) (node (node (lf 11879456905) (lf 15301640244) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578662) (lf 1103490770289606676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245001371) (lf 7969759136447480545306) (lf 122610245001371) (lf 122610245001371)) (lf 3391845)) (node (node (lf 10404368998033136959498) (lf 14362001466) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1597507) (lf 1130525562998865952) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 999917876880851032) (lf 15503777959) (lf 15503777959)) (lf 963870384875814966)) (node (node (lf 11476983971) (lf 13691076684) (lf 11476983971) (lf 11476983971)) (node (lf 1477229061188665412) (lf 1130525564072607792) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 2040053) (lf 116553870114856)))) (node (node (node (node (lf 1106053) (lf 954875276826345512) (lf 1106053) (lf 1106053)) (node (lf 125355869642884) (lf 8412697199984778100822) (lf 125355869642884) (lf 125355869642884)) (node (lf 8043708269824413548682) (lf 1130514569895690302) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16712130777)) (node (node (lf 9887652990688889487364) (lf 116553870164020) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819243183) (lf 1130514566271811592) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 81373255860236) (lf 52232775721031) (lf 52232775721031)) (lf 3178801)) (node (node (lf 1745045) (lf 8043744286519220420662) (lf 1745045) (lf 1745045)) (node (lf 9076653868811560468630) (lf 1103490770423824406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008928926708973774) (lf 828753601907441700) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3252619)) (node (node (lf 4228128799) (lf 8265042170506912530496) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 1103503965503078436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1630361895557480490) (lf 1105978))) (node (node (node (lf 1089541) (lf 1026943867054456872) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 131955757547606) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 990904631520952460) (lf 1130514570432561222) (lf 990904631520952460) (lf 990904631520952460)) (lf 3318163)) (node (node (lf 647199) (lf 1008916274136809524) (lf 647199) (lf 647199)) (node (lf 62126769446929) (lf 1130496974353940492) (lf 62126769446929) (lf 62126769446929)) (node (lf 1777753) (lf 108861583835156) (lf 1777753) (lf 1777753)) (lf 3178821)) (node (node (lf 10134659209) (lf 963875879145439290) (lf 10134659209) (lf 10134659209)) (node (lf 1564735) (lf 1130507970409906202) (lf 1564735) (lf 1564735)) (node (lf 123709823844512) (lf 7453250308979743342630) (lf 123709823844512) (lf 123709823844512)) (lf 119855827861544)) (node (node (lf 14966579351) (lf 123158187999296) (lf 14966579351) (lf 14966579351)) (node (lf 8412670170696942895236) (lf 1103500667102363686) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 24696987758) (lf 1008922873824018516))) (node (node (node (lf 13221601413) (lf 100067101294636) (lf 13221601413) (lf 13221601413)) (node (lf 783720904639398026) (lf 1080987063388291168) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 16846143582) (lf 1728595) (lf 1728595)) (lf 3260687)) (node (node (lf 1695919) (lf 1008923970718318644) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 1103469879568367636) (lf 3691421747) (lf 3691421747)) (node (lf 15101272277) (lf 891813891356016662) (lf 15101272277) (lf 15101272277)) (lf 3473749)) (node (node (lf 14563942537) (lf 963886874261880890) (lf 14563942537) (lf 14563942537)) (node (lf 4362592305) (lf 138001058627616) (lf 4362592305) (lf 4362592305)) (node (lf 15369543845) (lf 12349472816) (lf 15369543845) (lf 15369543845)) (lf 9329000500)) (node (node (lf 15100813457) (lf 9150593976835685220424) (lf 15100813457) (lf 15100813457)) (node (lf 127008023044291) (lf 1103512761998884906) (lf 127008023044291) (lf 127008023044291)) (lf 2007219) (lf 864785690750451752))) (node (node (node (lf 9740061023700435124228) (lf 8265105209906579554348) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96768634470540) (lf 1130491476527284232) (lf 96768634470540) (lf 96768634470540)) (node (lf 1744981) (lf 7969759126551875895304) (lf 1744981) (lf 1744981)) (lf 3277089)) (node (node (lf 1543675923) (lf 131948912394292) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 16845537300) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224362949183415074970) (lf 7969849208440028119066) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3359079)) (node (node (lf 981871590588432522) (lf 123152416636986) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13356277955) (lf 1103475378200330276) (lf 13356277955) (lf 13356277955)) (node (lf 16711999717) (lf 108864805060676) (lf 16711999717) (lf 16711999717)) (lf 100064887128118)) (node (node (lf 15235113123) (lf 8855401042256591503444) (lf 15235113123) (lf 15235113123)) (node (lf 13490512009) (lf 134703329247300) (lf 13490512009) (lf 13490512009)) (lf 8121147495) (lf 7113965608))))) (node (node (node (node (node (lf 155653) (lf 12214255656) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 1008922871877861460) (lf 55528357437477) (lf 55528357437477)) (node (lf 972888033719779464) (lf 2007224) (lf 972888033719779464) (lf 972888033719779464)) (lf 16712130791)) (node (node (lf 13490069641) (lf 123156845821996) (lf 13490069641) (lf 13490069641)) (node (lf 3288719399) (lf 1130496974085505032) (lf 3288719399) (lf 3288719399)) (node (lf 1531270608053633044) (lf 999900281473581064) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211559)) (node (node (lf 10403111059) (lf 918834384642457654) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 1130491477466808342) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305045) (lf 90170691190816) (lf 15101305045) (lf 15101305045)) (lf 3457387)) (node (node (lf 14832328845) (lf 15301640250) (lf 14832328845) (lf 14832328845)) (node (lf 14161600707) (lf 138001058660388) (lf 14161600707) (lf 14161600707)) (node (lf 16175112393) (lf 111063962566726) (lf 16175112393) (lf 16175112393)) (lf 116557561364538))) (node (node (node (lf 1138823) (lf 963886874261880872) (lf 1138823) (lf 1138823)) (node (lf 30239724199971) (lf 8855446079352376918102) (lf 30239724199971) (lf 30239724199971)) (node (lf 1679437) (lf 1130534361105285182) (lf 1679437) (lf 1679437)) (lf 2056413)) (node (node (lf 13758505101) (lf 475188) (lf 13758505101) (lf 13758505101)) (node (lf 12819226791) (lf 1103503963624030216) (lf 12819226791) (lf 12819226791)) (node (lf 122610110882003) (lf 108861046964236) (lf 122610110882003) (lf 122610110882003)) (lf 3326257)) (node (node (lf 10256777044239291965446) (lf 119858981978166) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 136352328261814) (lf 1103500666028621846) (lf 136352328261814) (lf 136352328261814)) (node (lf 1004422578034032798) (lf 828759099465662500) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3473785)) (node (node (lf 4228112407) (lf 8265096213702441074752) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 1130500274633703462) (lf 125908377182403) (lf 125908377182403)) (lf 62129856897103) (lf 1008911878976176192))) (node (node (node (lf 1409392645) (lf 131948912394280) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 123159932829786) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731147) (lf 1130525565549002822) (lf 7449731147) (lf 7449731147)) (lf 3211529)) (node (node (lf 1302673) (lf 954875276826345524) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 1130512367516958732) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769431) (lf 7010456384819777716246) (lf 66526963769431) (lf 66526963769431)) (lf 3260743)) (node (node (lf 14563942551) (lf 105560230330426) (lf 14563942551) (lf 14563942551)) (node (lf 11732417495893935505438) (lf 16442933274) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504023779) (lf 999900283486847014) (lf 15504023779) (lf 15504023779)) (lf 94567328546860)) (node (node (lf 1297089471455674384) (lf 9150503904843137646664) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 47834058006599) (lf 1130500274902138922) (lf 47834058006599) (lf 47834058006599)) (lf 974947) (lf 1008923973604081750))) (node (node (node (lf 73735) (lf 1008900880973905964) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 136354743648356) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 76974940848136) (lf 6107619411) (lf 6107619411)) (lf 3211543)) (node (node (lf 3288473613) (lf 14362001460) (lf 3288473613) (lf 3288473613)) (node (lf 3557187605) (lf 1103475377126588436) (lf 3557187605) (lf 3557187605)) (node (lf 16711885001) (lf 108861718052886) (lf 16711885001) (lf 16711885001)) (lf 3277151)) (node (node (lf 972878685320429716) (lf 1117009263874179130) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115691323553) (lf 1130512368859136032) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400242012121219110) (lf 13154844740) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 100059450884103)) (node (node (lf 2617548835) (lf 116561923440716) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489772093574) (lf 1130511270421233712) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 2056419) (lf 94565113888808)))) (node (node (node (node (lf 548871) (lf 131948912001064) (lf 548871) (lf 548871)) (node (lf 88255274378863047984037892) (lf 8855464092651374805076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979607107) (lf 134705074077790) (lf 58829979607107) (lf 58829979607107)) (lf 16577781943)) (node (node (lf 352267) (lf 11543593004) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 138001058430984) (lf 4228243499) (lf 4228243499)) (node (lf 121510330671253) (lf 108860778528776) (lf 121510330671253) (lf 121510330671253)) (lf 3408169)) (node (node (lf 1220629) (lf 100062672142390) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 1130496975025029142) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810645) (lf 972878685319921696) (lf 1810645) (lf 1810645)) (lf 3309935)) (node (node (lf 120957017735316) (lf 15435874362) (lf 120957017735316) (lf 120957017735316)) (node (lf 1613893) (lf 1130511269615927332) (lf 1613893) (lf 1613893)) (node (lf 131956832239816) (lf 122059347443786) (lf 131956832239816) (lf 131956832239816)) (lf 123154631229498))) (node (node (node (lf 1204363) (lf 14227767336) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 1026938369899003990) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 182524098150412) (lf 16845930564) (lf 182524098150412) (lf 182524098150412)) (lf 3187075)) (node (node (lf 112711552835717) (lf 1008911876090232884) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 1130485979237498892) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 91269397528596) (lf 122609976533143) (lf 122609976533143)) (lf 3359031)) (node (node (lf 14429642899) (lf 126456051843126) (lf 14429642899) (lf 14429642899)) (node (lf 34638576050203) (lf 1103469879971020826) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556769312) (lf 7305766427282834440228) (lf 193520556769312) (lf 193520556769312)) (lf 3219847)) (node (node (lf 10805829783) (lf 8412679173491640680512) (lf 10805829783) (lf 10805829783)) (node (lf 125908377215173) (lf 1130507971215212582) (lf 125908377215173) (lf 125908377215173)) (lf 13503521126143398363182) (lf 963880280480464968))) (node (node (node (lf 4630814725) (lf 954857684640104492) (lf 4630814725) (lf 4630814725)) (node (lf 58827026571307) (lf 14630600794) (lf 58827026571307) (lf 58827026571307)) (node (lf 13893198023) (lf 1103500669518282826) (lf 13893198023) (lf 13893198023)) (lf 3178765)) (node (node (lf 1433739) (lf 963886874261880884) (lf 1433739) (lf 1433739)) (node (lf 132504104607917) (lf 1103500665357533196) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426865737) (lf 8191075027137100775446) (lf 66526426865737) (lf 66526426865737)) (lf 3162443)) (node (node (lf 10805747849) (lf 963880277192015930) (lf 10805747849) (lf 10805747849)) (node (lf 106115691372703) (lf 1130534358689366042) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876069) (lf 118758396592166) (lf 1876069) (lf 1876069)) (lf 109960223064116)) (node (node (lf 12953329823) (lf 8855392028460266979400) (lf 12953329823) (lf 12953329823)) (node (lf 98531217821732469624815622) (lf 1130511270018580522) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 811059) (lf 14630838362))) (node (node (node (lf 1122439) (lf 11543199788) (lf 1122439) (lf 1122439)) (node (lf 3288703013) (lf 1130480481410842632) (lf 3288703013) (lf 3288703013)) (node (lf 14295916691) (lf 7305631303900850290696) (lf 14295916691) (lf 14295916691)) (lf 3326231)) (node (node (lf 9731940489) (lf 1117015860944044084) (lf 9731940489) (lf 9731940489)) (node (lf 34638307680295) (lf 1103486372243030036) (lf 34638307680295) (lf 34638307680295)) (node (lf 1558297154224275482) (lf 7010483408616565243930) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490145)) (node (node (lf 50031738740763) (lf 1026938369496236090) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115624272032) (lf 1103500666699710496) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040911047) (lf 14497022040) (lf 16040911047) (lf 16040911047)) (lf 918834388870463542)) (node (node (lf 11476967587) (lf 119860458373196) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 16845766704) (lf 40136939708425) (lf 40136939708425)) (lf 1859763) (lf 105557411659816)))) (node (node (node (node (lf 548883) (lf 918844280247222312) (lf 548883) (lf 548883)) (node (lf 125355869642914) (lf 9150666041026793046100) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291233317385788735498) (lf 1103489673596534846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 25233924214)) (node (node (lf 1400971) (lf 1008906378532012084) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 1130511267736879112) (lf 7449600047) (lf 7449600047)) (node (lf 9003002017000365523092) (lf 122054918258696) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244331)) (node (node (lf 1243039678052057092) (lf 112162400469046) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076653869361651925142) (lf 1130507970141470742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690001999) (lf 108862389141536) (lf 53332690001999) (lf 53332690001999)) (lf 3482023)) (node (node (lf 1302559) (lf 16643981370) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 16443015204) (lf 55531042086981) (lf 55531042086981)) (lf 61030076604459) (lf 131948912001031))) (node (node (node (lf 1597587) (lf 14362001448) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 126458199326806) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793800333) (lf 1130525565414785092) (lf 121509793800333) (lf 121509793800333)) (lf 3252619)) (node (node (lf 253969) (lf 918844280247222324) (lf 253969) (lf 253969)) (node (lf 62126769446957) (lf 1130493675819008012) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076770979996205891734) (lf 7969849205141493235732) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277119)) (node (node (lf 118209782210711) (lf 900825483422728250) (lf 118209782210711) (lf 118209782210711)) (node (lf 532533) (lf 1130496975293464602) (lf 532533) (lf 532533)) (node (lf 1013431976714764448) (lf 7969903257133114802212) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 112159246352424)) (node (node (lf 12819095707) (lf 8412724209487914467392) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167502018) (lf 1130514568285077542) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 131957436039342) (lf 963886874261880839))) (node (node (node (lf 13221568645) (lf 94565113954348) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 125359358771296) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714439) (lf 16443441240) (lf 16040714439) (lf 16040714439)) (lf 3162383)) (node (node (lf 1695879) (lf 1080980466318344244) (lf 1695879) (lf 1695879)) (node (lf 1080969475564880044) (lf 1130485979774369812) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14564384969) (lf 828759098526138390) (lf 14564384969) (lf 14564384969)) (lf 3391821)) (node (node (lf 14563844233) (lf 13422362682) (lf 14563844233) (lf 14563844233)) (node (lf 105565935485086) (lf 1130496975696117792) (lf 105565935485086) (lf 105565935485086)) (node (lf 195719848296484) (lf 108863060230186) (lf 195719848296484) (lf 195719848296484)) (lf 119856096297012)) (node (node (lf 1581217) (lf 9150548940839411433544) (lf 1581217) (lf 1581217)) (node (lf 127007083520195) (lf 16845717546) (lf 127007083520195) (lf 127007083520195)) (lf 2056437) (lf 868359))) (node (node (node (lf 1122313) (lf 8265096202707324796972) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 1130485978969063432) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 828753600028393480) (lf 14698569923) (lf 14698569923)) (lf 3178785)) (node (node (lf 11879587985) (lf 1080990361923141684) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 1130512368053829652) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956933029675210) (lf 855785094605422618) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3424613)) (node (node (lf 10404369013426501148682) (lf 119853881704506) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4765294659) (lf 1130534359092019232) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 108864402407486) (lf 131407143297191) (lf 131407143297191)) (lf 981884783653765174)) (node (node (lf 12013854883) (lf 136353133035596) (lf 12013854883) (lf 12013854883)) (node (lf 1477229061188648968) (lf 1130534360165761072) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 2007269) (lf 117653515960360)))) (node (node (node (node (lf 1138821) (lf 963882476215304232) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 8486484176279750525014) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 16443228222) (lf 927853687049044106) (lf 927853687049044106)) (lf 16712130745)) (node (node (lf 9887797105876965343236) (lf 117653516009524) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040468655) (lf 16442785800) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 87970325725196) (lf 52232775720983) (lf 52232775720983)) (lf 3211569)) (node (node (lf 1237015) (lf 8412679167994082541622) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 1130512368188047382) (lf 12953526455) (lf 12953526455)) (node (lf 8265145767599913156766) (lf 7231871364596804927524) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3375481)) (node (node (lf 6375612447) (lf 9150485886046581620800) (lf 6375612447) (lf 6375612447)) (node (lf 97926681115941660810297348) (lf 1130525563267301412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1957999) (lf 475147))) (node (node (node (lf 872488965) (lf 1117015860944044072) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 136353804124246) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120960037978252) (lf 16443293766) (lf 120960037978252) (lf 120960037978252)) (lf 3482023)) (node (node (lf 647215) (lf 1026930672914726964) (lf 647215) (lf 647215)) (node (lf 91880723694654925561987088) (lf 1103478675124649996) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287348821) (lf 118757188632596) (lf 53332287348821) (lf 53332287348821)) (lf 3195205)) (node (node (lf 12416376981) (lf 981890277923356730) (lf 12416376981) (lf 12416376981)) (node (lf 35738356244535) (lf 1103489671180615706) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 7969759143044550311974) (lf 1859683) (lf 1859683)) (lf 123154362794024)) (node (node (lf 14966841503) (lf 125357211287616) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172895966150788) (lf 1130522264866586662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 202317723713584) (lf 1035944471588290644))) (node (node (node (lf 11074183301) (lf 864785690750566444) (lf 11074183301) (lf 11074183301)) (node (lf 95669055742090) (lf 15033253984) (lf 95669055742090) (lf 95669055742090)) (node (lf 5839167571) (lf 16443621486) (lf 5839167571) (lf 5839167571)) (lf 3293455)) (node (node (lf 7600842271574581133446) (lf 1026938369496236084) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 1130491477332590612) (lf 3959873587) (lf 3959873587)) (node (lf 14564368585) (lf 12349259798) (lf 14564368585) (lf 14564368585)) (lf 3490133)) (node (node (lf 14564139169) (lf 1008922871206674490) (lf 14564139169) (lf 14564139169)) (node (lf 4362592289) (lf 1103486373048336416) (lf 4362592289) (lf 4362592289)) (node (lf 1099004218327990436) (lf 972878686393663536) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 136348770959412)) (node (node (lf 15101075617) (lf 123158724870216) (lf 15101075617) (lf 15101075617)) (node (lf 127008023109831) (lf 1130534359763107882) (lf 127008023109831) (lf 127008023109831)) (lf 2056439) (lf 954857684640038952))) (node (node (node (lf 9740205138888510980100) (lf 8412679162496524402732) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119165653132) (lf 1103472077786349576) (lf 95119165653132) (lf 95119165653132)) (node (lf 46734814781461) (lf 828759097586614280) (lf 46734814781461) (lf 46734814781461)) (lf 3293473)) (node (node (lf 1812111379) (lf 868404) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 1103500665894404116) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305051) (lf 107762474844186) (lf 15101305051) (lf 15101305051)) (lf 3408231)) (node (node (lf 10805797013) (lf 1117015860944044090) (lf 10805797013) (lf 10805797013)) (node (lf 13624713411) (lf 1130496975964553252) (lf 13624713411) (lf 13624713411)) (node (lf 15504023753) (lf 111063828348996) (lf 15504023753) (lf 15504023753)) (lf 1116992772206690358)) (node (node (lf 8338730055520019054755) (lf 9150548947436481200212) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 138001864130628) (lf 14564270277) (lf 14564270277)) (lf 8121147479) (lf 131948911951912))))) (node (node (node (node (node (lf 286725) (lf 119852807700520) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 8855446078252865290324) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 2056376) (lf 1663051) (lf 1663051)) (lf 16712130775)) (node (node (lf 900799099506311300) (lf 9150611975841031946284) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228259887) (lf 1103478674856214536) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522401300) (lf 104462731952136) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3227943)) (node (node (lf 12013723795) (lf 954863182198292534) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 1103472078725873686) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305037) (lf 91270202834976) (lf 15101305037) (lf 15101305037)) (lf 3211631)) (node (node (lf 14832377997) (lf 126450951569466) (lf 14832377997) (lf 14832377997)) (node (lf 15235342531) (lf 1103486373316771876) (lf 15235342531) (lf 15235342531)) (node (lf 16711983305) (lf 118760544075846) (lf 16711983305) (lf 16711983305)) (lf 117653516009479))) (node (node (node (lf 1204359) (lf 1008922871206674472) (lf 1204359) (lf 1204359)) (node (lf 56628003266595) (lf 9150593984532266614870) (lf 56628003266595) (lf 56628003266595)) (node (lf 42336231399437) (lf 1103490773510832196) (lf 42336231399437) (lf 42336231399437)) (lf 2007261)) (node (node (lf 112711552868493) (lf 918839882200645684) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452263) (lf 1130525561388253192) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881991) (lf 87970862596116) (lf 122610110881991) (lf 122610110881991)) (lf 3391797)) (node (node (lf 84023517546408279781031942) (lf 123157516910646) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228341803) (lf 1103503964563554326) (lf 4228341803) (lf 4228341803)) (node (lf 1843297) (lf 96768029491236) (lf 1843297) (lf 1843297)) (lf 3506553)) (node (node (lf 6375596055) (lf 9150539929242110165056) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 134702523793446) (lf 117111747322053) (lf 117111747322053)) (lf 61030076833871) (lf 105560230330375))) (node (node (node (lf 2483134469) (lf 136347495776296) (lf 2483134469) (lf 2483134469)) (node (lf 1333091880732508196) (lf 125358956118106) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6375989319) (lf 1130534361642156102) (lf 6375989319) (lf 6375989319)) (lf 3227913)) (node (node (lf 1433745) (lf 1026932871938015284) (lf 1433745) (lf 1433745)) (node (lf 132503030849709) (lf 1130514566540247052) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882121) (lf 828750302432985110) (lf 66526426882121) (lf 66526426882121)) (lf 3293511)) (node (node (lf 12416376969) (lf 1116998268757737530) (lf 12416376969) (lf 12416376969)) (node (lf 11732417495893667069982) (lf 16845586458) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789635) (lf 7969849215037097885734) (lf 15369789635) (lf 15369789635)) (lf 94567328596012)) (node (node (lf 10625756967207516225552) (lf 7896161336625625464904) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56630687899719) (lf 138001058709546) (lf 56630687899719) (lf 56630687899719)) (lf 974931) (lf 1035945571099918422))) (node (node (node (lf 188423) (lf 1026915279751823404) (lf 188423) (lf 188423)) (node (lf 3288703019) (lf 136354877866086) (lf 3288703019) (lf 3288703019)) (node (lf 14430150867) (lf 81372987424776) (lf 14430150867) (lf 14430150867)) (lf 3227927)) (node (node (lf 2214731785) (lf 14630469684) (lf 2214731785) (lf 2214731785)) (node (lf 3557072917) (lf 1130496974890811412) (lf 3557072917) (lf 3557072917)) (node (lf 9150593986187843240136) (lf 118757322850326) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3318163)) (node (node (lf 972878685320429704) (lf 14227767354) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115288670369) (lf 1130514567882424352) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208400238163494748198) (lf 13289062470) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 100064886734902)) (node (node (lf 2885984291) (lf 8412679180088710447180) (lf 2885984291) (lf 2885984291)) (node (lf 8486466157489704943750) (lf 1130512369932877872) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056403) (lf 1116987273641295912)))) (node (node (node (node (lf 155659) (lf 475176) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 9150611997831264501844) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 138003608961118) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16577650871)) (node (node (lf 614411) (lf 131952938975276) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 1103486371437723656) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406084) (lf 7969885227341442498568) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3457321)) (node (node (lf 46732801122323) (lf 12214288438) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968320663) (lf 1130500273559961622) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810637) (lf 104464342564896) (lf 1810637) (lf 1810637)) (lf 3408241)) (node (node (lf 120957017735308) (lf 131948912394298) (lf 120957017735308) (lf 120957017735308)) (node (lf 46734412161093) (lf 1103490771363348516) (lf 46734412161093) (lf 46734412161093)) (node (lf 136354878750920) (lf 122060286967896) (lf 136354878750920) (lf 136354878750920)) (lf 126450682773511))) (node (node (node (lf 1335435) (lf 1008923970718318632) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 8855464093750886432854) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121509793849541) (lf 1103500669115629636) (lf 121509793849541) (lf 121509793849541)) (lf 3195139)) (node (node (lf 13758734477) (lf 1026926274868150324) (lf 13758734477) (lf 13758734477)) (node (lf 62125695688745) (lf 1130488178260787212) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798002144061571270) (lf 7969759133148945661972) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3522871)) (node (node (lf 12282224791) (lf 12214681654) (lf 12282224791) (lf 12282224791)) (node (lf 532539) (lf 1130491477735243802) (lf 532539) (lf 532539)) (node (lf 123710025212121) (lf 7969849213937586257956) (lf 123710025212121) (lf 123710025212121)) (lf 3416479)) (node (node (lf 12819112095) (lf 9150548936441364922432) (lf 12819112095) (lf 12819112095)) (node (lf 125908377247941) (lf 1103489671985922086) (lf 125908377247941) (lf 125908377247941)) (lf 132507192058031) (lf 1008916276754251848))) (node (node (node (lf 9463472261) (lf 963864884029063212) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 131956025983066) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 1130522267282505802) (lf 14966972619) (lf 14966972619)) (lf 3195149)) (node (node (lf 1695883) (lf 1008922871206674484) (lf 1695883) (lf 1695883)) (node (lf 132503030833297) (lf 1130525561656688652) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769417) (lf 7305649325995941199894) (lf 66526963769417) (lf 66526963769417)) (lf 3195211)) (node (node (lf 12416458901) (lf 1008916274136809530) (lf 12416458901) (lf 12416458901)) (node (lf 864796144030826654) (lf 1103472079396962336) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 195719848542276) (lf 855785095679164458) (lf 195719848542276) (lf 195719848542276)) (lf 112159514787892)) (node (node (lf 15100813471) (lf 9150539933640156676168) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821735768226848774) (lf 1130512369530224682) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 679987) (lf 14630871130))) (node (node (node (lf 1237127) (lf 105564659515436) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 1103463281693196296) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 87970057289736) (lf 14698602707) (lf 14698602707)) (lf 3195163)) (node (node (lf 10805715085) (lf 15033172020) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 1130507970007253012) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 87971265249306) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3514795)) (node (node (lf 50031738707987) (lf 1080981565829988410) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115624206496) (lf 1130522264463933472) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040911015) (lf 14899675230) (lf 16040911015) (lf 16040911015)) (lf 954863185621057590)) (node (node (lf 12013838499) (lf 123158993305676) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 1103500667773452336) (lf 48933166964745) (lf 48933166964745)) (lf 1728691) (lf 109955995041832)))) (node (node (node (node (lf 548899) (lf 954873077803057192) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 131955623329876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 1130511271360757822) (lf 120410416455883) (lf 120410416455883)) (lf 206716307161176)) (node (node (lf 1663115) (lf 12214255668) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 1103490769484300296) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834291348) (lf 130851011411976) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3260715)) (node (node (lf 1220755) (lf 8265096208204882935862) (lf 1220755) (lf 1220755)) (node (lf 9076626847213796245654) (lf 1103489670912180246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913148743045081579550) (lf 111061412429856) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3359091)) (node (node (lf 2214846491) (lf 7822320312737077985344) (lf 2214846491) (lf 2214846491)) (node (lf 46734412128261) (lf 16845668388) (lf 46734412128261) (lf 46734412128261)) (lf 1630363545429098570) (lf 131950724382778))) (node (node (node (lf 1597603) (lf 119853881704488) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 14362165334) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120960038027460) (lf 1103512763743715396) (lf 120960038027460) (lf 120960038027460)) (lf 3260675)) (node (node (lf 647185) (lf 954873077803057204) (lf 647185) (lf 647185)) (node (lf 62126769446953) (lf 1130494775330652172) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002144061472918) (lf 8781505944386189901844) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3309887)) (node (node (lf 7896026205551422750854) (lf 918839882200645690) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 532525) (lf 1130500273828397082) (lf 532525) (lf 532525)) (node (lf 123709958095008) (lf 118758262374436) (lf 123709958095008) (lf 123709958095008)) (lf 116557292929064)) (node (node (lf 14966579355) (lf 1008911876761583680) (lf 14966579355) (lf 14966579355)) (node (lf 7822338331541218279556) (lf 16443031590) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131407076245678) (lf 963886877550231636))) (node (node (node (lf 10000375941) (lf 1116987273641361452) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 8855473106447699329120) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 16846094424) (lf 16040845519) (lf 16040845519)) (lf 3211535)) (node (node (lf 1433759) (lf 1117009263874179124) (lf 1433759) (lf 1433759)) (node (lf 1080961229026328720) (lf 1103466581033435156) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16711885015) (lf 96767089967126) (lf 16711885015) (lf 16711885015)) (lf 3457357)) (node (node (lf 14564139157) (lf 112157300195386) (lf 14564139157) (lf 14564139157)) (node (lf 105015575691422) (lf 1130500274231050272) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789637) (lf 7969903260431649685546) (lf 15369789637) (lf 15369789637)) (lf 123154631229492)) (node (node (lf 1843361) (lf 1008916274808094792) (lf 1843361) (lf 1843361)) (node (lf 118211393167559) (lf 1103500667370799146) (lf 118211393167559) (lf 118211393167559)) (lf 2007267) (lf 94561490010152))) (node (node (node (lf 40134925950981) (lf 8486457131592242069548) (lf 40134925950981) (lf 40134925950981)) (node (lf 97318390243469) (lf 1130488177992351752) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 91268592222216) (lf 14698569875) (lf 14698569875)) (lf 3211553)) (node (node (lf 792721505079361672) (lf 1117019159478976564) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11437512780695877238806) (lf 1130514567077117972) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956933029675162) (lf 12349292570) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3457381)) (node (node (lf 85232590957989897410068490) (lf 14630469690) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 1103473179177041956) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 118760007204926) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1008906381149601846)) (node (node (lf 15235080355) (lf 8265105231896812109908) (lf 15235080355) (lf 15235080355)) (node (lf 13490512069) (lf 134702926594110) (lf 13490512069) (lf 13490512069)) (lf 2007253) (lf 123151745187880)))) (node (node (node (node (lf 1204357) (lf 1026932871938015272) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 981902373625217110) (lf 30239321546787) (lf 30239321546787)) (node (lf 981897982156300426) (lf 16845881406) (lf 981897982156300426) (lf 981897982156300426)) (lf 16711884985)) (node (node (lf 81000834017446539126980612) (lf 123151745237044) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 16845438984) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 90169349013516) (lf 48934106488855) (lf 48934106488855)) (lf 3244337)) (node (node (lf 10256632915856606773254) (lf 117659958689846) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136902151184567) (lf 1130514567211335702) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008928926708973726) (lf 7969741127546529169444) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3408249)) (node (node (lf 2080595991) (lf 112163071557696) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342723) (lf 1130534359360454692) (lf 112713432342723) (lf 112713432342723)) (lf 62129856929895) (lf 900825487650652224))) (node (node (node (lf 1409359877) (lf 1117018059967332392) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 8486511200076538052698) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 16845946950) (lf 1695823) (lf 1695823)) (lf 3514795)) (node (node (lf 81605370723245044590002182) (lf 1080973869248479284) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494582086001678942224) (lf 1130500272888872972) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106603593) (lf 122055723565076) (lf 48934106603593) (lf 48934106603593)) (lf 3162439)) (node (node (lf 14563860629) (lf 1008911876090232890) (lf 14563860629) (lf 14563860629)) (node (lf 35738356211759) (lf 1130511268944838682) (lf 35738356211759) (lf 35738356211759)) (node (lf 6913040483) (lf 828759099599880230) (lf 6913040483) (lf 6913040483)) (lf 126450682626059)) (node (node (lf 8191210140627843104918) (lf 12885770304) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172896167501956) (lf 1130525563401519142) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 24696987696) (lf 1117009264881107028))) (node (node (node (lf 13221666949) (lf 954857684640153644) (lf 13221666949) (lf 13221666949)) (node (lf 94569476931722) (lf 9150666047623862812768) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107603027) (lf 16846274670) (lf 6107603027) (lf 6107603027)) (lf 3178773)) (node (node (lf 1187857) (lf 1035945568885194804) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 1103472078591655956) (lf 12282388643) (lf 12282388643)) (node (lf 16711885013) (lf 999900282413105174) (lf 16711885013) (lf 16711885013)) (lf 3359063)) (node (node (lf 14564139145) (lf 1035944469373550650) (lf 14564139145) (lf 14564139145)) (node (lf 35738356162593) (lf 1130507970812559392) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 108863462883376) (lf 1892455) (lf 1892455)) (lf 425991)) (node (node (lf 15100813457) (lf 9150611991234194735176) (lf 15100813457) (lf 15100813457)) (node (lf 7896134315035445444742) (lf 1103486374122078256) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2023651) (lf 963864884028997672))) (node (node (node (lf 79791760605864921497911300) (lf 981879283881033772) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96768634421388) (lf 1130493675550572552) (lf 96768634421388) (lf 96768634421388)) (node (lf 48933972254741) (lf 96766150443016) (lf 48933972254741) (lf 48933972254741)) (lf 3178789)) (node (node (lf 1812127763) (lf 16107044916) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 1130534358286712852) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853205) (lf 108861986488346) (lf 14832853205) (lf 14832853205)) (lf 3539303)) (node (node (lf 10805797005) (lf 15033172026) (lf 10805797005) (lf 10805797005)) (node (lf 14161584323) (lf 1103478676735262756) (lf 14161584323) (lf 14161584323)) (node (lf 16712081639) (lf 118760409858116) (lf 16712081639) (lf 16712081639)) (lf 12214255623)) (node (node (lf 1351717) (lf 117661971955796) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 134703463465030) (lf 119310502109321) (lf 119310502109321)) (lf 8121147447) (lf 136347495333928))))) (node (node (node (node (node (lf 548869) (lf 126450682773544) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 9150593983432754987092) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 134704671424600) (lf 58829979623499) (lf 58829979623499)) (lf 16712130743)) (node (node (lf 106507) (lf 125355869110316) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 1130500272620437512) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237829) (lf 7969849198544423469064) (lf 121510599237829) (lf 121510599237829)) (lf 3260711)) (node (node (lf 14161240211) (lf 981884780365168694) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 1130493676490096662) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843421) (lf 7969759139746015428640) (lf 1843421) (lf 1843421)) (lf 3244399)) (node (node (lf 14832279693) (lf 1080990361923141690) (lf 14832279693) (lf 14832279693)) (node (lf 15235375299) (lf 1130507971080994852) (lf 15235375299) (lf 15235375299)) (node (lf 16712081609) (lf 122059079008326) (lf 16712081609) (lf 16712081609)) (lf 117657073008698))) (node (node (node (lf 1335431) (lf 1026937269984591912) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 123159664394326) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 182524098199620) (lf 1130514570298343492) (lf 182524098199620) (lf 182524098199620)) (lf 16779215068)) (node (node (lf 11610988677) (lf 954868679756480564) (lf 11610988677) (lf 11610988677)) (node (lf 16040583343) (lf 1130534357481406472) (lf 16040583343) (lf 16040583343)) (node (lf 135804653084887) (lf 90169885884436) (lf 135804653084887) (lf 135804653084887)) (lf 3473717)) (node (node (lf 10671546515) (lf 125356540198966) (lf 10671546515) (lf 10671546515)) (node (lf 4228341787) (lf 1130525562327777302) (lf 4228341787) (lf 4228341787)) (node (lf 53332690018337) (lf 12349374500) (lf 53332690018337) (lf 53332690018337)) (lf 3539321)) (node (node (lf 6375858207) (lf 116561118134336) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 138001058676774) (lf 125907840344261) (lf 125907840344261)) (lf 110620845065368920025317422) (lf 1116998270033264704))) (node (node (node (lf 2483200005) (lf 868392) (lf 2483200005) (lf 2483200005)) (node (lf 1333088032240467976) (lf 1035947768177016922) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449731143) (lf 16443326538) (lf 7449731143) (lf 7449731143)) (lf 3260681)) (node (node (lf 1695889) (lf 1117004865827602484) (lf 1695889) (lf 1695889)) (node (lf 132504104607919) (lf 16442818572) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287332425) (lf 7010483406417541988374) (lf 53332287332425) (lf 53332287332425)) (lf 3342663)) (node (node (lf 14563860617) (lf 12885426234) (lf 14563860617) (lf 14563860617)) (node (lf 11732412989545260630046) (lf 1103500666297057306) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789603) (lf 107763280150566) (lf 15369789603) (lf 15369789603)) (lf 981879282806915079)) (node (node (lf 10625756967207516225552) (lf 8265096218100487585864) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98530627489893313900199942) (lf 1130507971483648042) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 974899) (lf 1035945568885194763))) (node (node (node (lf 319495) (lf 94565114003500) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 16643981418) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698586323) (lf 7305586267904576503816) (lf 14698586323) (lf 14698586323)) (lf 3277079)) (node (node (lf 3288473609) (lf 1026943867054456884) (lf 3288473609) (lf 3288473609)) (node (lf 1387137825643986964) (lf 1130500273425743892) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 122055857782806) (lf 1794139) (lf 1794139)) (lf 3408225)) (node (node (lf 972878685320413320) (lf 981902372551442490) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 869299194036617376) (lf 16442982432) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504007367) (lf 999907981276201030) (lf 15504007367) (lf 15504007367)) (lf 864791188308672523)) (node (node (lf 2886000675) (lf 8486484170782192386124) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 1130514568956166192) (lf 1646665) (lf 1646665)) (lf 2056371) (lf 11543085096)))) (node (node (node (node (lf 548875) (lf 105560230330408) (lf 548875) (lf 548875)) (node (lf 125905692565637) (lf 126458065109076) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 134706147819630) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2039929)) (node (node (lf 1155211) (lf 136350985551916) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 1130507969201946632) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406036) (lf 111059801817096) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162411)) (node (node (lf 46732801122309) (lf 105565330604086) (lf 46732801122309) (lf 46732801122309)) (node (lf 7010591510958326464662) (lf 134702523662358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 7969849211738563002400) (lf 1826911) (lf 1826911)) (lf 3441009)) (node (node (lf 120956615032972) (lf 868410) (lf 120956615032972) (lf 120956615032972)) (node (lf 55530505183301) (lf 1130512369127571492) (lf 55530505183301) (lf 55530505183301)) (node (lf 136355549855944) (lf 130856380121176) (lf 136355549855944) (lf 136355549855944)) (lf 126450682773515))) (node (node (node (lf 1597579) (lf 1026938369496236072) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 9150611998930776129622) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 1130522266879852612) (lf 112713566560397) (lf 112713566560397)) (lf 3219847)) (node (node (lf 7527046280383705464964) (lf 1116998268757737524) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416605737) (lf 1130491476795719692) (lf 35737416605737) (lf 35737416605737)) (node (lf 8191327264458147414166) (lf 12349243412) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211583)) (node (node (lf 14429708439) (lf 131953610063926) (lf 14429708439) (lf 14429708439)) (node (lf 483381) (lf 1130493676758532122) (lf 483381) (lf 483381)) (node (lf 123710025179297) (lf 7969876235535350530084) (lf 123710025179297) (lf 123710025179297)) (lf 3383707)) (node (node (lf 14966595743) (lf 117660629778496) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 1130511269750145062) (lf 125907840311429) (lf 125907840311429)) (lf 131957436235982) (lf 1035937874518523976))) (node (node (node (lf 10000343173) (lf 1008900880973856812) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 136354072559706) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 1130525565817438282) (lf 16040714443) (lf 16040714443)) (lf 3244301)) (node (node (lf 1302663) (lf 1026937269984591924) (lf 1302663) (lf 1302663)) (node (lf 132504104607889) (lf 1130534357749841932) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564384981) (lf 7453250300183650320406) (lf 14564384981) (lf 14564384981)) (lf 3260747)) (node (node (lf 14563942549) (lf 1035937872303685690) (lf 14563942549) (lf 14563942549)) (node (lf 105565935550638) (lf 1130493677161185312) (lf 105565935550638) (lf 105565935550638)) (node (lf 195719848542244) (lf 972878685991010346) (lf 195719848542244) (lf 195719848542244)) (lf 116557561364532)) (node (node (lf 12953329823) (lf 116561655005256) (lf 12953329823) (lf 12953329823)) (node (lf 98531217821735768159698950) (lf 1130514568553513002) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1666396739890462770) (lf 1035951068658057312))) (node (node (node (lf 1368199) (lf 7896107278036934131756) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 1130484879457419272) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 828752500516749320) (lf 14430134467) (lf 14430134467)) (lf 3244315)) (node (node (lf 11879456909) (lf 1117018059967332404) (lf 11879456909) (lf 11879456909)) (node (lf 65425170161703) (lf 1103489670777962516) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610245066907) (lf 7969732114849716273178) (lf 122610245066907) (lf 122610245066907)) (lf 3375461)) (node (node (lf 10404224882845061103626) (lf 1117010363385823290) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115221553312) (lf 1103503965234642976) (lf 106115221553312) (lf 106115221553312)) (node (lf 16577781959) (lf 15973417070) (lf 16577781959) (lf 16577781959)) (lf 954863185889493046)) (node (node (lf 15235063971) (lf 9150611993433217990732) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 1130522265537675312) (lf 48933166948361) (lf 48933166948361)) (lf 9224480056518695862450) (lf 112155286732840)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026930672914726952) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 136353669906516) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410282221763) (lf 1130512370872401982) (lf 120410282221763) (lf 120410282221763)) (lf 25233924184)) (node (node (lf 1155085) (lf 112155286782004) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 1130512367248523272) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 8781623031379431981064) (lf 1761367) (lf 1761367)) (lf 3309867)) (node (node (lf 1220741) (lf 116560447045686) (lf 1220741) (lf 1220741)) (node (lf 9076653869361651826838) (lf 1130511268676403222) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245099727) (lf 118757993938976) (lf 122610245099727) (lf 122610245099727)) (lf 3391859)) (node (node (lf 2214846487) (lf 7896107289032050409536) (lf 2214846487) (lf 2214846487)) (node (lf 97926090784102505085681668) (lf 1103500666968145956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1630363545429098538) (lf 136348770959418))) (node (node (node (lf 7158066364012550996100) (lf 14630469672) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 9150666042126304673878) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120960038027404) (lf 1130534361507938372) (lf 120960038027404) (lf 120960038027404)) (lf 3285391)) (node (node (lf 385055) (lf 963880277192015924) (lf 385055) (lf 385055)) (node (lf 62125695639569) (lf 1103475376589717516) (lf 62125695639569) (lf 62125695639569)) (node (lf 9076798001593970114710) (lf 107762072190996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3350935)) (node (node (lf 10805764245) (lf 954868679756480570) (lf 10805764245) (lf 10805764245)) (node (lf 434221) (lf 138001058578458) (lf 434221) (lf 434221)) (node (lf 123709958062240) (lf 8781623046772594769956) (lf 123709958062240) (lf 123709958062240)) (lf 117656804573224)) (node (node (lf 12819095703) (lf 9150593972437638709312) (lf 12819095703) (lf 12819095703)) (node (lf 8412634141899923931268) (lf 16845684774) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1974385) (lf 963886874261880843))) (node (node (node (lf 11074117765) (lf 11543150636) (lf 11074117765) (lf 11074117765)) (node (lf 783720904639398026) (lf 126458870415456) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1071978770998051014) (lf 16443490398) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3244303)) (node (node (lf 1695903) (lf 14227767348) (lf 1695903) (lf 1695903)) (node (lf 1080969475564880016) (lf 1130488178797658132) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 123709622493385) (lf 855785094336987158) (lf 123709622493385) (lf 123709622493385)) (lf 3391829)) (node (node (lf 12416458889) (lf 13690830906) (lf 12416458889) (lf 12416458889)) (node (lf 1581121) (lf 134702523744288) (lf 1581121) (lf 1581121)) (node (lf 15369789605) (lf 118758665027626) (lf 15369789605) (lf 15369789605)) (lf 126450682724363)) (node (node (lf 12953329809) (lf 8855446071655795523656) (lf 12953329809) (lf 12953329809)) (node (lf 127008023060679) (lf 1130525563669954602) (lf 127008023060679) (lf 127008023060679)) (lf 2007251) (lf 94561892663336))) (node (node (node (lf 40134926016521) (lf 116559775957036) (lf 40134926016521) (lf 40134926016521)) (node (lf 96768634470564) (lf 1103469878763061256) (lf 96768634470564) (lf 96768634470564)) (node (lf 8043744303020015894674) (lf 93467615510536) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3244321)) (node (node (lf 1204243) (lf 15435874356) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 16442884116) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 972878684917268506) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3506533)) (node (node (lf 14698111123) (lf 1035951066443415610) (lf 14698111123) (lf 14698111123)) (node (lf 5033746499) (lf 1130494776941264932) (lf 5033746499) (lf 5033746499)) (node (lf 16175128805) (lf 122058542137406) (lf 16175128805) (lf 16175128805)) (lf 1008906381418037302)) (node (node (lf 12013887651) (lf 8412679184486756958292) (lf 12013887651) (lf 12013887651)) (node (lf 14564270279) (lf 138001461477438) (lf 14564270279) (lf 14564270279)) (lf 2023543) (lf 126450682724392)))) (node (node (node (node (lf 1335429) (lf 1117004865827602472) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 119861129461846) (lf 30239724216359) (lf 30239724216359)) (node (lf 981896882577490058) (lf 1103500668712976446) (lf 981896882577490058) (lf 981896882577490058)) (lf 1121531563521802424)) (node (node (lf 9887797121270329483274) (lf 125351036928052) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12819226795) (lf 1103500665089097736) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 91268860657676) (lf 52232641372183) (lf 52232641372183)) (lf 3260721)) (node (node (lf 10256777031044682629126) (lf 8486484158687564480566) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711622839) (lf 16442900502) (lf 16711622839) (lf 16711622839)) (node (lf 1008928926708908190) (lf 7305676355290286866468) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3424633)) (node (node (lf 4228112411) (lf 7896161332227578953792) (lf 4228112411) (lf 4228112411)) (node (lf 125907571876035) (lf 1130496976098770982) (lf 125907571876035) (lf 125907571876035)) (lf 62129856929871) (lf 954868683447631936))) (node (node (node (lf 2483101701) (lf 15301640232) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 1008926170412744794) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 1103500669249847366) (lf 5302214727) (lf 5302214727)) (lf 3547567)) (node (node (lf 1187979) (lf 1117002666804314164) (lf 1187979) (lf 1187979)) (node (lf 91882494649641645491191824) (lf 1130507969470382092) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426882133) (lf 130851816718356) (lf 66526426882133) (lf 66526426882133)) (lf 3211591)) (node (node (lf 10805764233) (lf 1026926274868150330) (lf 10805764233) (lf 10805764233)) (node (lf 34638576148527) (lf 1130512368456482842) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181475939) (lf 12349390886) (lf 7181475939) (lf 7181475939)) (lf 9060565032)) (node (node (lf 1318945) (lf 131954281152576) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1130534359494672422) (lf 1630279) (lf 1630279)) (lf 16175194289) (lf 981902375571374166))) (node (node (node (lf 13221798021) (lf 963864884029112364) (lf 13221798021) (lf 13221798021)) (node (lf 95668988559498) (lf 131956428636256) (lf 95668988559498) (lf 95668988559498)) (node (lf 5704933443) (lf 1130534362850115672) (lf 5704933443) (lf 5704933443)) (lf 3195157)) (node (node (lf 1140957193) (lf 1080981565829988404) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 1103473178103300116) (lf 12282388627) (lf 12282388627)) (node (lf 15101272265) (lf 104463671476246) (lf 15101272265) (lf 15101272265)) (lf 3391835)) (node (node (lf 828750302433935496) (lf 116555346772026) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115691389105) (lf 1103489671583268896) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808136231) (lf 118759067680816) (lf 61029808136231) (lf 61029808136231)) (lf 1105972)) (node (node (lf 15101075617) (lf 136352864600136) (lf 15101075617) (lf 15101075617)) (node (lf 8486430125394151096454) (lf 1130507971886301232) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2023635) (lf 1008900880973791272))) (node (node (node (lf 9740205152083120300038) (lf 119858310889516) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1433647) (lf 1103473177297993736) (lf 1433647) (lf 1433647)) (node (lf 1531272257522516036) (lf 12349145096) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195173)) (node (node (lf 10134659219) (lf 16643981364) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 1130488178931875862) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853197) (lf 7969903251635556663322) (lf 14832853197) (lf 14832853197)) (lf 3391851)) (node (node (lf 10403094669) (lf 125351439925306) (lf 10403094669) (lf 10403094669)) (node (lf 15235326147) (lf 1130500274499485732) (lf 15235326147) (lf 15235326147)) (node (lf 16175128777) (lf 122058944790596) (lf 16175128777) (lf 16175128777)) (lf 105562444922938)) (node (node (lf 29139809902627) (lf 8412724220483030745172) (lf 29139809902627) (lf 29139809902627)) (node (lf 13490495625) (lf 138001998348358) (lf 13490495625) (lf 13490495625)) (lf 7986798679) (lf 426024))))))
set_option maxRecDepth 524288 in
private def p28207 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a8e0ea851e9d43019405e8e4b02493a7e073815715013a763108497093e148c5de4e9b86f610ea74cc0d706a93a5e3108e959b6230f2749c0e901ce29e2748c15715053a3e0cb819d16593a361318ab29d1700f403c4e898bce176c0d68e0f062a0d52743cbb30abe30e2742c72b0c9937c66f882bc9d0718845988b410abe36c459f4dff987a397462c46ef8a9e173c6ff86ee9d0316745254e7f8e561a42724ce490d0939f60ed836e9cf7019c7324e5d88a2397273ccbb3153239940738dae9cef194c394864a9ceb188c09f8e738272062a347c623009a013c0c746398886111c61c462b8d021a2431586390c821b1434746338c6639c632b80bc9cdf02f432986570c5618cc32086c10d1f1a3c03e4e6d8e321b02735c6890dca1b12734c06700d22ec2733c1e104bd39960f382289cc70ddc24f83ce9cbb188472e4e618062097a70dc29f04bd37d60478df51c36397e0be8b549beb06540cb8b351bea2c3272ec4ab0a45396e3108443088e2f9c6d88be49cb3164c1bb84e90825395e0488df49cab36c46214e53967e36c45a0441181fa18da005c00b08223012421c843049a202a728c07900060472723ce4701791046151862305f6383c1aa81b30319002e151806f001607a42084e4f9c9602f231bc6370179393638c86649c971994724c7190cad18de31b86589c8f196c15f86a18c721a82722ce451692069457f4e45833a0684593468f800e0f22004c2870c420aec6f9869900120194034862b16162c6c3478db104a239062c98b1c9c7b02240458b329c77039c54e4e1b966a06745864e0d8e52198243ec0651c19002e151800b00de10462088c048e8f03a45b4462f854601bc208c2fb0465002e151808f1c7609dc62e86230c42007c01880351c161d1c72280c301ae064c0dd81ad015e10840c58423001606dc71e400b8062382c0f082a31c7609dc045828d1c820194005862f166a2fc45f380fd089213a42c984111c3605c2317c24304c618bc6008151153118be146808b0c42110c2c9887d04a21a443178655017a03a459684e916e1002e5bf8b2f169e2e6c5c880fd01d2002a722c2a306a60d5417d8e4383a60dba720c2a31c7609dc720835505f60c245884e418062382c01a862101ae06ec0db8421161a2c1c57f8b1d164e098c2c984e910f938f671e8b0a8e8f0a8c0478e3b04ee31743a382fb0fce211c71f8bc49bbb030c0768ddc97172e2c53e83eb171d38fe126880c8e8f00c47058035003e0a8c0478e3b04ee18841a78de306aa0d5c05780d7032606ec0db81ad0846108471f8b0d16162c0c5938b0715fe2c74143808b01d2112427482630e8e37ca71fc27700ca38f471f828d01162f9c5c88b65189e098c07484491be538fe2c987e30662202271ecb5317862ccc5eb8bcf01d20a1c04480fd00171124274800a9c7707c412f4e398aba0f3a71bc357038138d61028a209c670d7c17d834e8c6f18dc333811c9c630a0c03380bd1be6195c1ab8633069e1a1417482269c5f0d5c174834e9c07380c3404e2d833a0472715c57b042d38a615d8dad044d389e39486809c4b1cac3364e2384f209f4049829f1c3d388613e8e1f83d6097a367c7290d79002e0b8866d0ce218bc31b86550d9e02f4005840c9c3b06b414c836306a5386e33887090d9d38660748e149c2f0d4c06d8357087a38560e080bd1bdb37b43394e1386aa0a641b74e1181860b42707c1ad06c20d4a704c1e71c11383607e80bd0ca6195432b862b0c5e18cc339866d0cca070c0b88511023d382e0d98dd49c13019c120811d044e199c38486869c0f047403c8e058cc2380e39486409c031cac32f4dff8e5e1c5210cc093043137f631c86888dff1cb437f4dfb8d1202f431c865a9beb18846fa4219853e096a109c213003e08626fcc0911be937de0f382269beb040c0bc4df3857637c605e8def8d3237b639486529bd7188422284411bd331146d88c509bcf033c06883549bcb377c5ce4de3818603141aa4de180de0a8c6efc1e904651c460358dde8c7718ec3884ddf810a05740ac80c3018a03c46eec36f06a5376e038837906a1376601a82109baf03c416a4dd58c42374e048817886a317942ed83df07c21144258434f86a203541a74dd1854e16d406b83529b9f183418d813105ba0c4a356c4cd1b7118fe31f86ac83eb07cc0fa85ee9b7b14346de4dcd89021b6c30a863d8c7a1c926e5c1310629372638e86a58e5a1a92355c72f0d55371e29486d70e5a1b9a6e2c1190315370e2fa8465099e142c08c848e9b8303cc16846dd8e5e1b726dfc2cf058e036a6dec1d7014606326ddc5e30baa366212bc29f04ad36e630886e98a521c7c39086e89b6f12f46dac45b08fd36ce00e8033076936c604a844b070210826d7c2bd1b5b1a0439486989b571b0c2b7c7090ccd159e2b3856f0bdd07be06680d3006d07b60f681ef0bdd36a6038844b07b9369e22a80da9b4b141421b4da3835e146a6d0c5050875367e03580f10109367603583ff010912d6079836505ad12be25a85df095d147654c84e91549146628e80d70a31366e2f285d71b3314343134d978c26153c6cac71d0de31cb43784a238bda177c0d881b3062513b620384ec93f327e450284bf144527e626184c913f1364e26686169b2311a42358036932f265c26184c51331265e4cb84cd1351) (q (ReplayFast.packedGroup 6 0x90411f8bf116aa2dfc7ba87091f1e3e627b5cf8103263dac1478e069f1703540648df7044e399c5a94e0780c639443728689044e00440028e069ca3018c32486691ca13e162248dea9d373a6c7c08e570366179c2ed821b0632200a724ce4904593dae7c08e570366179c2ed821b063206a40da80630c423b645ae8c2101ca01e432387091f1e248a74dcf01036608fc7b58e9b1f0a2e1a74dc0d501863dac16b81a9047e3e447c08e570366179c2ed821b06323c040da819301ae018c7c5808b03ce3dd43848f991f36164c74d8f971e422e6a7cdc1a9036a3e6c7c785bf18c13e6e2df8b729f3318844914e9b80c606a411f8f911e02035406b8193036a3e047c58f750e12079c04580c90c4618842c98f971d36313a7cbc28f1f02395c0d985e70bb6086c18c81a90326018c3108449017a248c32b87190d0a08bc2af8f8f1f2b2d946d88b629f1f19e4333819300c6048c28881c29f173e545ca4f6b835208fc7c88f81036a064c06b80d50192018c1ab8f8b051e3e3c7ca8b7b17363d7c12f8ab303c2021c7b583449f2b3d345e94f9396a63d345a74f9181ca2da27c7c28f1f023c040da819301ae03540318f750e121acc1a24f8d832607027c5cf811e0206a40da81b30326035c06a806316ba2e1c0728f4d178e3e267ba87090cf207027c0c1b31f023e1e1768c1c9bdb02f46f681c69f0b3d345e380d70186035406486230c420b5c79085bf1846164c60c8e9b883a3a6c2104f819e0206a40d98e5700c62c0c58980e5051e3e041b68ef504820d743d48f839cae06a458181b316260d740da8b271ef6064c6f982611db62c2c12689469f03395c71b8aab007606d45938f7b03662c4c14781a9160603940c9806301aa3dfc05e86530e5219cc32580c3038202641ab826105a138de72b81b5164e3dec0d98b13051e06a458180e50326018c06a8f7f017a194c39486730c8205fc569803d00f208fc71b4f7f8116021c5858f5f15553dee3108441088a2c746d88b1a95db06cc0d48b5d01ca06d4610819300c618847bd8aed01f2047c24f8c171b6230640468f7d888202f27bdc1b303522d7407281b51842064c031817f157e021c05e8f79888211147704ef597be0bb45864e378352395c0c98b07160638dc77a4f778326030c06a827b169e38dc1684f758512079c04586590d0e02f4117855d0b4a16d46f58c609ee70a6476e4f7181fa0674045832b05da05bc7a08f6f9c9a19ba7b6cee71285387e2df85b096ff2dfc5e180931c3d3dae35886b50e321b94342865b045e02f42ae84491bd60a6c2da4f699ed22d2a7a6c1eb1e993da61958bda9ecf10845f34f6583d609e27b1c6b70d8d3d862df82d69ebf023c138825a9ebb0a6c7adc5bf0b6539de73b80bc9eb3015c13981eb0421197e32a80bc822300f403180e500f6197c0884f5781ca037c5a8817d15693d5607d80f91662395c5844f5397860cac5ef4f5181263c5a7a7c0ef05a13d36049826f04b93d2e75781c08c5f07a43174f4980b63b2a7a3c32b02dd3d1603180df013201ec7a1cead0c9d3d0607e811c9e7f0cac1274f3d91820cbc4a94f3b92ea0cbc47244eb88c614442754a538a22294a79cc06f1e0d3cde0d9829906a53cd622e847e931b3c4c39148f991f20cbc4c6468d8e461c4c34682449e67188c14b82d1018603bc798cdd502020642797c0910c46188400e805b00ae05e40d4819090cf0cbc4334f2d852a097a795c32d13793ca672b85e70bb6057c76783129e4f018c07281970382047472686769e4b1c2434a4f1f8c46188478f4f23965e3c86077827505a13c7e29c85189e3b051453a4f1b9c3a2cd278cc1d303153c5e0f8829d04bd3c5614b82329e271c4c3464f118bb617940a0815b09613c3e02681909e1b052c0a8836a9e17074c1b54f0983be14e231ec63d0db53c1e14b8dde9e0b090c5974f0383aa14e2780cef3131d3bd631180d5018606a477a82d09dff0d7c1a74efd9c3a382c0be8031003a388c1084efb82a2062a77cc0910c4205e43118031003a040477a82109def074c1b64ef584ea064236fc72d0dbd3bce19788fa8e3f1c8438f4ef19672395c58948099cae2cda36bc72d0dad1fe6404832f0ff13bbe12f8bc69dcf0d5c773898e9ddb3b9c4a14eeb80ce37dc1138e6716653ba61af8b369dcf24b419d89bc9dcb076c1b64ee38b6e16c2770ce9718313b7e60c844318453b6e0488eda9dbb06cc1aa4edb84ba096c01880d51ba9395e0d88e569db300ec01e8abf02fe2bb232fc65f0e56190a76bcb330b262d0228ec51d14e93b561408283173d3a9e22284411d4d3b4e0db82fd06a93b461218b769d9f04047054ecd8ada16d2765c1e9042138c6190831f069d36be153828300ce079c718843d0b6a16cc2ae85b71b5e3992764c35506360d4a763cb65032e2c72429c867065e214a747ce8f15fe06545814ec583262d4c0ca81971666395c5854ec390d63ac619788569d1b3ac47468ab89d83111c2218e9718913afe3108bcf1b622f3271fc1e71c6238fc4234ebd81260a7c12d825f04c207847184ebb83ce157c1174eb98e321a1275bc11d16153ad607380e314d53ace11e824114f93ac6136826716f53abe33b8ead8e321912755c621153236c454b4e8b80ce09047454e9f81d23a7c5a84ea98b262eca753cbb31b622ec2752c00b176d) (ReplayFast.packedGroup 6 0xba41a78f8717753bbe06a80c903c2079c7774f238c4219bc33687190e56199433a811f1db3070c24b85250a312eee1ab805505d20d3c07281bf0496064c031862316622eac04480fd06762e9c0c5816f02320554337866d12ca2eec38c872b0cca19d408f84bb03853a6e0aa85389bb300ec04c4b7b81ca092c0c980d701aa018c11f81e31c0e394414886e516961a245bd4b8b81ca09041418e0696f708ac570c55d0b690cf65ed8f4d173901561ab81bf0496188c0c68bb7067a022431181bf049606340318193067a3d0433087290c82199c384868715c208fc12086650e3219bc07e80d500aa05c40b784e916f62dfc5f8824903763d4a5bdc0d51ebe3c845cd8b7b03763dc45c34ae181ca064c06b80d500c6381c03c828305120a44002803f16fe08ac7af855d0b6a2f6a19ec0e50496064c06a833d1c0e0a0c1448b351ebe2cca19ec24b01aa090411f8ae080ab0394125819300c6188402a87090cce19e47a0812303862d0424b85251b62146459f849f169101560df80e50c8e0cf402a4ae19e462cd219ec6870c4606fc125818d01ae03243108041067a10742178c2a867b00fc00280d517222b84120833c95c303940c980d701aa018c703822b05221d9e2ae85b518b90156311824b031a062c06a806300e601e403d8241047e01545c8833d9e422f9a02ac05501ae03243108db1083a10842178b8b015a3762125c19301ae035406486210bce176c72b81b3036a06a43b38e9b067a092c18c8f5717562ef45a88f9b1f062e7c76d825f04c200d42108bb3011a2b841ae8f9917463e3c7af8709156a194404c4ae19f363d5c0e08f270cf23d543848ae10ca205fc71cc0991569092e7a88fa31c9e38e41254e4f81162f4a125c24b0c9b3d445e9424b9eee0cf474d81b30326018c12580031db204741458e4e849706a4039824b1eea06cc1258fa91f460cf4780819300c602f432c8fa50e1219343598267049a0d1c5ef4fa985160a045ef424b9f4606cc0c9806304963ddc7d280bd051630727d2c33d1d3606a40c980630c42194c32b86590e521c6438486730cca047407c8fa51f1e3e347d3c32d12e93e96557817f15b53dde0d48f9084973d4478081a90326018c04b80df0c9a09841258269017a194c39486731eee07a479782108c9b037c7d1833d1d3606cc0c980d7019e018c04c8f450c9e19341f387190e56199432a8123017a125c24f828b051a305c611857307c53e8e0da8c589f43035c06a843f0886310c6308aed8ae616d219ec33d036a0ba43b38bbd1ea22f5c78080d701aa033c0648621046600d471b842118c2164c627433d8ece06a40d9819301ae035406480630c422bb47ab8bab16a23a9c7cd8f83173e3b6c12f8261006a07ac2108b771766023419e872b0c9a026455a8f5f17460d741428f9f848637ca19ec6550cea02f419e81c09f071d9c7538e9b03662eac7ab8f010326035c06a806301160a2c05e86570e321b047c18bb30b262efc2da855d1cc615ac5d84f9b807600f455a817f15c13e0e3b38ea71d36035c06480630c4236c42108bb106e20dec24f83c707d62eba753c6211d4d2bb65768e39889238dc6f54aed9ea23a6c0d98e390d821b0c38c87090cae199c7c18bc715da0a3471b8c229f0738e436087190cae3d440d4819300c63e6c5a980e51f06023471b80bd1f3b0a4c5ed4f9b9c721b0438c86570352064c031808b05163e4405e4f9786ba0b027b5cf511bbe2dea71ccf6b1f0508ee06b80d5019e03243108c191b62108460b803506e2127c71c823a9f073d441748e9b035206d40d98e570326035c06a80cf0192018c31085db0bca08cc11c803508422d9460c8bcf01ca022c14580bd0ca61ca43398571038230e425b833b1ef7127c4b84f6b9ea20ba474d8f0101aa033c0318f6b0b2608e42ae85711cc62f326efc0d5019e377a7b5c2e91ed63a6a6f2c2e901aa033c6f24f6b81aa033c03182390aba398c71b857118893a6e3b38f01035206d40d98e570326018c5848b0316262c9c7a880e51ef62c2c045828b017a195c38c86c11d360ba47c18b1d0b263daa7c1c0d701aa033c06480630c4236c42108b1b006a0dc41bd823b162e15747c0c3eb07913dfe2ae82349d37395c0da8b271ef606cc589876716123d44585828b03522c0c072819300c6022c05e86590e121acc74d8b0d06ba0d127b5ce3716513a6e72b81b5164e3dec0d98b130ece2c247a88b0b051606a458180e50326018c04580bd0cb61b9438586590e121acc06a80cf1d362c1c0f482350aba3dac2b68b289ed7064c06180d50b560d142db835705ad3a6e72b81b5164e3dec0d98b130ece2c247a88b0b051606a458180e50326018c04580bd0cb21c243598f0101ae030c06a80c90c4207f471b8b290b260d1458e8357083a0b44733c0ad04f538de06b80d51d991d9e78081a9036a06cc72b819301aa018c2f385db04360c647c08e9b16062c4c59380e5051e3dec3b38f7f1c6e02f455586530cae00ec39487190c961a14733823f160e3d345858099049a2432733c0d5019237dc1138e6716151d9e72b81b31d362c4c14781a9160603947c085e70bb6086c18c8f0100c60db4586824106ba1d9c7c14e9b835201cc74d8f6b1eeb03947498b549ed73a6c7c08e570366179c2ed821b06323c040d481b50326035c06a80631ed6))) (q (q (ReplayFast.packedGroup 6 0x37bc1604e5581ae03542da80c908821114619835d171607840f3825f1d7d30ce2b58be496ff09043d4c33f1ece2faa000c6e301ae035419f85b50aba168c0d581b700aa00040c980631de22d747778c21011203947bc869504821ea2371c33f0b4606dc371828f05061ea67b38bde8dc70cfc2d181b717560a147b38ba2867f168c0db833f0a2b14541488293175514565df828f18450cfe62e8eeb0b4606dc02a824b0c420cfc5de8c21169214545eb832b0dc6110c22387179caa313a371c51517ae079c1258b490112064c06b80c900c6188405e86550cae1cac38c86910d8209542c98c4f1b621084621837106f6157c7c08c328a2b092c5a480890326035c06a80cf0192018c310825f006a07840f584211736313c11f803f08861a5405e855d0abe194c62187290e2d0cfe77585a3035606dc0c980630c4211247c9836d067e1ea404480bd0cae1c643608f830a2a2d445d58bb30dc62e8a28ac0d51d4e1454120823f16fd3a9e0db81ab06da0354064862103c2078c777825f16fe2d4c5e786e386ba13a44d845158892064c0318089017a196438486e30cae1c6434281b703560db434a82270abe0ba428a8f951d4e2d9427481ce8a2b1574224819301ae035406780c91832305c5e384e904be00d41f284970a293e56753835d1f2a073a753c089089218844d88ea71f2b13a45f347a98b4606dc0d5836d0892092c0c980d501922cc459c8b2d166a2ccc120835d04be1ea40f08ea6867f168c0db81ab1f260db4224824b0326022c19f8b3116722cb459a81e704820d747534f9388923bac125819301ae032403186211f263c045988f951c7a2ccc76b80bd0b2636c421086571d062cfc1b8837b0e322cf43608f809f2b092c0c980d701aa033c064806304be3d7c7a6803503c22ab45978087007608fc05e86950ca615742af8729167e1c5e32087169f270cfc2d181ab17a6092c06a86231ebe06327c1c0d701aa03240318621080a108401a837106f6097c5e58b9f1f163afa19fc4491dd6064c0318089017a196438486b30b4606ac0db86210bc6176c19f8db10aea3e0a7c5c55f1f013e0e2d181ab036e11240c98063011202f432c87090d660cfc60e832b13163a5c6fdc55f176d0cfe0c986211bf63e0c19f8c189f070cac1ad83429bf718846fd8b5c9dd7168c0d58f909bf72d94195859309d225ca557c3e507be0fdc25846959bf608a22d1c00116410cfe2748593065225ca02ac00103722c82000c19301aa018c2f385db0236000402a833f0b460ce414782ed06323e0c7758f9301be3e540d786951f162abc3428f5f0e322d4c3588f569f2b0ce408d824b037a0bb40e5890e9f1b064c7c64f9383260bb41478f831c0d3e3e3108443088e3e5234ac2ed1f063bac19c81af06da1a525bdcb7b04593bae147824b032603540648eeb1f1b1a1438c86b106893e0e1258b45047e09041768f8316aa3e4c7c3c32b12193e0e11f824105da0354486832b16fe3e0c1b2890e9f072f147a68b829ecf035c06a8f5a9d4f0a4403180e7017a194c32b87290e321a6434282c1045216744de4b8b8506035c06a85b50b6615742db822916f736b41604b77835e06ec5ae433f867e168e2d18c1c8e2f0f7c1f3807c8d3f1cb438b85ce8b47000408d80d51d122da219fc35700aa0004125833f0b46316434ac08905da0a3c0c980c301aa018c0d78f410cce1c2434386951f16090411f8b551f260b440f3832b04c2093a322c7190cca3d022d1cb49035e2cb219fc3390236092c28781c903790156000811b0496035c06a80c90c42179c2ed85e516622d4474481af06322eac5de8055039e13a45d98db108422ec425b8035093e097c5cf832b12e1073e3108f99067625d202ac00116a206bc5de8ea701aa046c7448bab04962cc4044819301ae0324031862100aa2efc2d985b7039e2e7c12f825b006a09842108bb309d2087c1658ba301ce0a14723421f8c4226c20e7c00116a2035408d8e891756092c598832b128e00040e58b5080ab00045a880d502363a245d5824b166201545cf832b039e251a02ac00116a206bc5de80d502363a245d582931d4e092c59880890326035c06480630c42097c12d803503d609842108b77176613a44d88ba706ca2e8c0738f9e80030cfc02a8bb703760394125819301ae0324031862116f62e2c7c18f870cee19e438c87090c62191433286850cb21a7c00080790482087c10e8b3517e2022407e80bd002e11041b88f66800303940c980630002000c08f85a30482087c5f880bd093e11047c4ce9717cd168e24b80e501ae0354067806300fe0f9c2d18b7f17e20a24732849f0aba0f8c5f245a3800a0004072819301ae03540318283058202f411485b70b4616cc62e4f8781ca3e327c1c0e503263d2c7bb4b8b96f60ba477f8c0496f706ec072824b0326035c06a806317163dd47808b7b166a2cbc7a68f8916653dde031823f007e01e219fc33f00aa3dd41258b449eeb03f47934f5786560d0219fc1bf0236092c0de8f87067e2eaa7aacead0d390cfe7aa8ab504962cc402a80e503260354064806303822eec33c833f06561c245cf869f04be096c7af81eb04c22e8c5bb824305753d561258b3101120154072819301aa032403181c1177619e41958709173e194412d82611bb12eee07e80891e4605ba02ac35700aa) (ReplayFast.packedGroup 6 0x92c0008f511c7a064c03185a31caa0abc5a58b331ef20a3405e42af9e0a168c0008f510c42287476c8b1712e60abc0dd8bc718463e0c2c98c18855f2c5c72c8e550b46092c0008f511c7a064c0318f81055e02f258bca1d1db23964782819300c62c5c0dd8b7717762c4a58bce591caa168c12580011ea238f40c9806318ba2c5c05e828d17963e3e07e8b0a962f2c5c50ece591e0a168c1df80011ea218842ed85e5037e06b40d78ddf178e308c7c18b13096e127c60c859309d2287276cce591e0a39542d1824b00023d4471e819300c63b6415780bd1f1e3e061df86210bb6179425b8f8118b90abe72c8f050012092c0008f511c7a064c32a872b0cda05c407e82af16253b6672c8f051caa168c12580011ea238f40c9806302da3b6405e8bcb1f1f06ec7a0cbc7051a308a5e5c0011ea2064c06b80c900c6188462e828d16162f5c24f84e91ed22f3c33384210e120dc41bd86c3078e0fac5e54ed99e0a064c31086530cae1ca438c86730cca2c5c28781bb16ee39be5bf8ed91ed12c5e32b87190cca194c39486731cb20024000824b0326018c0de8e3316b22c5c717c1c11c5e3d0258bce591caa000406b80d5019e03243108b2709d22c742108e6f06f62c5a72ccf051caa168c12580011ea238f40c98063023606dc5bf8bc718460a3405e86550e561b347c18e5918313e0e12580011ea238f472a819300c63c142d18c23178e0a3405e80d701aa033c0648621084239bc1bd8c149f030a345858bd71eff127c50f4f059caa168c12580011ea238f40c980631d4e02f47828f799caa168c000824b01ae035406780c90c423bac2108e6f06f62cf2782c0011ea22f4c12580011ea238f472a819300c6168c75380bd0caa1cac348866d065605bc009801101fa093c1308f0507da3154590813d01f62be27b5c64d00013da6031811e9e0b092c0008f511c7a39540c980630b463a9c05e86590e121acc32b87190d82002406180d5019e0f242ae834184720b44174835706813bc61ab82d09dd700047a8824b1daf3c0476b8b4a8827164c2094ee1849600047a88b330326018c0dc8b0b1e822eec19d81c09d4f0a2c7ce4e6f8cae1c643608371006a018c1f58f7f0791396e17482329cab168c71bc44718b937ae24b8de581fa047a6efcb77184206b45b842af9c662c42004c00100120abc5ef8e3700150abe0008009055e396c71b8bf2855f00047a8800917860a2c1258b35065638f40c980d701aa018c31080bd0caa1cac3368691055e2f946d88be715da2fcc4dfc59304aa00440b7471785160cac009801502ea102c12a42af849600047a88e3d00122f0c145819300c602f432c87090d66092c0048b3500023d445e1832b0326035c06a80cf0192018c1578b550e2e2fc40dc8bbb16191c5e7a88bc305160cac3108975068e13a41748be708420cfe01a8232855f0efc2ed85e5035606bc58684b71ef62fc2004c0011c6e002211dc0631cdd0026157824b00023d4471e819300c6002c02a800916ee2d7459c8c23178e30840d58645162602f407e865504761cac274866d065205d2004c33f00023d440058055055e092c38b864500122cb45a9836d10870cac4a3464588861912004c24b00023d4471e800b00aa064c03180bd0cb21c24359833f068a0ba41a186530e5219040d582af0e2e00247b5803f048601e2004c24b00023d4471e819306563c041268ddf1e0a002238bc24b00023d4471e819300c62dcc5ed8f69035e31846f580bd0ca6196439487090d321acc1a08de50486098c15d433f80c6092c00082af00163d4402a8359067d19163108f8f0892111c0d78716882336c4627433f9ea238f40c98b7716ba2ce461081ab1ef22c4c05e80fd0caa1cac336823b09d205c211dc1931ef202f432b87190d82188460c823b1b620ba460b82b3893e3a82157c0011ea2035c06a80c90c4206fc72a85b300160db402a82af05660cfc1ae82b518462f1c5fb8411006a07a421082771832164c3f144118002092c59c8f511c7a064c06a80cf00c608d4119857105d20bfc60b8b13088e104219fce550002035c06a85b3001606fc1b682af05663d4402a824b067e210c5a58bdb0dc609dc0f480011ea2092c7b48b4b0326035406780630466304417482ff06822ca432286b09087092c0008f511c7a064c03188431c2926f633981c0867f092c0008f511c7a064c0318b391846210c05e833f1be5210e2cf89bc85670ac41598810855f06fc00080d701aa39542d9800b06da3a9c4df8f5106ba0abc4218bc69d4f00047a880d701aa39542d9800b00aa06fc1b689bf06ba308c7538443088e3b82753c35d04962ce40008f511c7a064c0318df1017a0cfe1218657170e0cfc38c8ddf162619941748f409cab168c2e046398c72311421f8c5096ff30840dc8b128f53194c05e46e386ba0cac42d433f867e2e1a2d1ce3700010cfe5fb82ff1bbd01567d48285178d00065db80d5067e168c0d580550192018c00086e316e203945bf8f6717e20d745c581e103ce097c5eb46e38dc6035c06a833f0b6a15742d181ab0496064c06480630c422dfc3d48b2d01ca37bc729825f006a07842108695011a2d02729ce3d1666079c34a4def8c4211042228e528f53168c0d58b6901ca02245bf80010dc6035c06a833f0b6616dc0c980631ece39543d480bd06ba)) (q (ReplayFast.packedGroup 6 0x2eec5f24be3800e3e1404481a1013e2f7c62e828d00c602f432b87190d0a18841578db1187a0a340008063176e30740f3855f06aa0ba41174bdf800e176c31082af1b62178c2ba809f06563174717898a84770dec077843a813f001c0008be3013e3d445e382a306aa0d4c00582e906120d5c70e8b0b1eea2d4a04fc00717c6317415780951f0a0684044862117a6027c06c827f053e0a542108b1717562f7c1bd855f01ce090411d8c14813f2f4c0038c5d055e00046f4809f0a2a0a1c148835317460d7c5d3409f8c42025412f8035083e108c12d82611f0a0684044809e9c5f2edc6d6c55f18792f8e32682af012a18846d680d9084200d45f18e2f04b939060738bea9c5f1884157809508420dec20e86231c1f02b421d4e0980c62efc6228bf3186e090402083eb00f92f8e0038be317b536b66f4864d1b5937a607380df17a62fac7af8ac89b5b001c19c85150c420abc04a8f850342022462e8be304b6097c01a8dad083d377601d809c9b5b108c130809f80c602f432987290c96027c0568ac897c7001c2ed8621055e36c42f18575143a2e7c2af832713152eee1208e3e800f001c62c42658b5e16dc1328df08c6709041608dad1bed05b603184450c6605b255ec0e701be2af20b6c0630d821a141e483eb175e2f8c0f382410451001e0b682a5053609fc06c80cb09d2068404480630c4231246d8842106f62edc5f58c3d18560904073844500820fac00380bc84770fac11d4ac583ce092e120869482db05b400086230c42092c56285b30b6a0abc04a8db1083a108401a802900420dec06d843b014a03bc2bb857f042a2eec4a98c2387d630aa5ffc00106aa0ba45f3856d050238245d94ac589d2113c62446e3958a09e413386e2855f13a4624416d98b20abc5b1816d012a1884227841d0c4610841bd843b004200a401a8413000216cc2da80db014a03bc2bb821517a62e542d18bea97772e3c5f285a384c63b0a0b6c2af09d2168c0b680010c8a3064153835506a60ba41ab8f2716ca383c60045a398b20abc2d18b63854e30722d1c4e90b460254310844f083a188c210837b087601b400080db01de30747698ddc8b4730641538ed31801104e04982a104be00d4310844f08410abe195824a849f0a845e9424b89d218846248095089e108401a8bd30542097a003c6571d5a01f2000c24b168a0004310800712e9002624b811e800f001c0d680091ed500060008e971892001c27481af18b10046630849f165100062f28007035e176c0d583bf096e06b40008f5117a62c8460e832b1ef63162003cf910002092c06b80d50c420abc0038b3f1b622bb47754007855e092c0008f511c7a064c06b80d500c6004400381ab035a06bc7208de9017a1954395866d02e2104c7c7400780220abc12580011ea238f40c980d701aa018c3108007037606e472085a316c636c412784130cda1cac32a80bd1dbe1b361958974882705c40b980fd06562c4a127c0d501ae000415781bb1c82092c7a88e3d0326018c7178e59017900261958c1c800f00047a880070b46035406b82af1c82317414680091c662f12003c5a3000200241578de90022092c7a88e3d0326018c05e824f1c6606dc62e824b00023d4471e819300c602f432a872b0d9a00443108bbb17fe36c4003801301fa104c58e400797fe2eec3108db1049600047a88e3d0326018c05e86570e32199432a872b0d9a194c394864100222c447b48497000e104c600400781ae033c0318371000e0f741f3807a97ff0abc5ff4bbb80023d445e2424f8caa1cac366866d1c7a064c310817302e2004c5e9832b182e308c6d8841318310046157824b00023d4471e819301ae035406780c900c6188400881ab035a06bc58b8e41143a37a419580bd0caa196439587090cda1acc1278db116ef191407e816e8c8b2c9c2748b1c867f31842748b76849f3d4450e832b0c42310c2748c39068e1084174833e80230abc000819301ae0354310824f037606e472080111cde2d8c6d88aed1dbe0cac72a8bbb0c893956594844316392eee0318bba96c706e40dd82af049600047a88e3d0326018c5b18b1b1caa03f47914e6f9ea22f345768e2e9c833904145828d182e2bb46114e419ea22f1c5e68aed1d4d004612781b903760abc12580011ea238f40c980d701aa018c31080bd0caa1cac33686911caa36c45768e591cde05bc00880fd04aa39045944e6f849e396432b87190cca194c39486730376143c0c9862102da0cac7378b5c9cb3195c38c86650ca61ca433981bb00023d445e38ee116a5395658d8bcd182e03f47a346458c8a2dca717cebf08862f6a43ecea71e81093e157824b00023d4471e819300c628746f4824f037a395462e828d017a194c32b87290e3219cc332887d164e38bc5b8487d80023d441578a1d0496093c72a8c5d051a37a471e81930c4213a472c8db116ca21f458e4e59855e092c0008f511c7a064c5b1887d163539560048001049606f471982af01ae03545768bfe849f00041578de91ea228741258e3d0326018c0db8b1706560a2c05e86550e5619b4348816f0022093c130824b00023d4471e819300c602f432c87090d66002406180d51de20d0a6f4c0d701aa18845e58f8518863e842084bcb95da30f25bbc6211bd12c5e3108c17184236c42748c18943b3afc2748bd6855f) (ReplayFast.packedGroup 6 0x157c6178403129d37a6037829701b52bb6003844d15d937967ae82af989231742c982ae9b432b2404f8bd295db093c06f80e7000e0a4c6248beb1592027c5e9832b0e2f164c4c743518cda1a4438b42af877e178c2ed82af176d093e1a88e9715da001c1a8844d049e111c62e8ed918470254310844d08420dec1b88f5d184530be1f683eb185d308e0448063176e2fac61581e7048201041f5807d0c821ca4314801701f603f457c8b2102763012576c621000e00041a8844d0a46125c04a842106f60dc4127828b033e022403180bd0cae1c643608aed1d2d2f7e04a862108420dec014841d052e036c0778da095db018c61183c686a30d446244359854a2bb21a8c007049e0d446f4843d0656110c2048bdf18ba0a941ac4bdf8c42000421e851f0672179c2ed8bdf1eba18e45598bbf1cba0bb418c890a97bf0ce400085e70bb630f472e83191dce3b944a14baf86ba250a1acc5b50ad630f21a8c24f0516067c00380890002018c31080bd0caa195c39587190cda1a443328351175e1c5c61c8e5d08a20d6458e4baf86a2093c1458089033e018c05e86570e32199400389bf17be3b645d74bdf8c4200044df8523092e018c6f28ab2975f18840038001137e148c24b824f051602240cf8063017a195c38c86650a1e19f4169c2d3171f37fc5904ac380c6157434a824118652ace6228e5d16510b4e0cf808905a526fe228845518890d461a8824f051602240cf8063017a195439586910cda312438bc32b0516067c04489be86a3001c1a8871718a21d9e22a8ed88e2f2acc1528c5c86a31d9c127832b06a22ecc5f3824110190d46127828b0112067c03180bd0cae1c6436086550e561a4433686530e521a641248339000e0004310871705260d44291851f0552125c1e383cf07da15742d785b7176e2fac62a82410a5e3e5c5b44ab3849e0a2c044819f00c602f432b87190d82195439586910cda001c38b83508ecf001c3b386b118a11d9e127828b0112067c03180bd0cae1c6436086550e561a4433680070e2e0d4414d8c5c86a3000403186210526148c24b8767079d0a4e22a8c5c849f067c0038089049e0a4c5e984131c6e3a5a149c621000211342918497012a10841bd8371006a36c419c806317a63c5c209825f0a2a0a5405e86530cae1ca438c86410d82382461e8063078e0f3c1f5855f175d093e127829308863122149c64d049e0a4c0cf800717a62acc5618007033e0a4c0448063017a195c38c866506a219f600080630c422ec472e845116120d666f5852286a3024c1498063017a195c38c86650ca61ca434c83390002188433e80d101b2148c24b8c3d1cba12945c7824106a20974130835905750d4632b87190d0a194c394864100c600d40f081eb0452089c2ae82ed06a22c1c1f38bde971f018c77a8123161919f604980010c46188412d825f04c2009c0f081eb04fa19f422885230a3e036c25280ed0a7119f632987290d3219f41498be5171e090401f820984120ccc15d4ac3852602240cf8063017a195c38c86850ca61ca432083bf15862ecc7438be7048208a40028078958702245db83770126018c05e86570e321b0400086210abe0f3c24b852301b2097c5f581e104952ace049808900c602f40038001052a3d3404f825b04be098401381e115662b0c6ecc6230c421144291851f01b6129407985389587194c394864b01122e3c561803f01312ace0448063017a194c394864b156600fc71c80630abe08fc34a4ab38ca61ca432580891bb22aca127c007049e317219ec6530e5219045ed80931e2e2efc7bb833c849f11541278ed9854a3b32127c00108aa067c3588ae1049e390472e8e33173e2f0c5858ed38482381e1768e069c8330f46f4c43f18912b86142828f1745093e00086b108aa067c0448063017a195c38c86c10d0a093c7208bcd1bd20a845704e418c4211542918497033e022472e8e33173e0b4c5854e33854215ac2da4de980c62ec45e68be501260a8412f824103c208a2127c62100021154291849700c631241bb83cf0aba093c2da46b188aa3d72169c0fd05da3a82157c57502db157c4c2409f852a3d7a003cc59013e001c157816d05a61ac460ac00b18391ac6003809f055e05b416983cd983a0d1e7198c0485a70684044832b05a60a5c72082d3052e0a2c7c28063017a196438486b31bd10b4e14582490c4236c47c28c1501ca039c62e8beb187a2da476983cd0d821c643588707068e0d0c174835705a53b4e06f809500de2b240728b690c4236c4039855d046a203401a8077083e254c217840302b630121e6c0dd1f0a018c4c5880d00ee254c1e6857f0a220b5c0ef897c982b0a2c1248f8500c602f432c87090d6630546f4c3430b822fac4c882b5101930567c28063017a196c372870b0cb21c24359806f18ba0d1c1a182e906ae3054169c06f0b5616dc16b80ef1e0e09ec1694c158aba08e25efc03f00f92c5e06382d682db027c157800717be3b4c0b680e7183a0a645f5416d800e0abc04f8bdf1da6317404a862101b210841bd837104fe36c47c281a10112018c05e86570e321b0458b82991bd205b42af8ea4962f001c62e8063162e2eac7c58c149da718842ed8db10bc615d41958e9718ba3ab66fd898a97c708845db4bdf97be2f8c737c0e501ce30745f58e599c3a2da26f4cc171762)))) (q (q (ReplayFast.packedGroup 6 0x307476c832b176e111461e8db1189211045c78dff05da0c644834445834210f476c843f088a31246118c58843f073c10f465b8cb61f3241bc35d043d1f360d0862118ba111c2218681987a36c4624465b83422f4c1a3c43d082638cc72041a1849e001c71f8347034238dc310883685672f4c14f8b6283430d1c71f8001054e0d545ef828103420ba40448bb706123b6459087cd182a03f40ce82b2834338fc5ef828100020d1c153835505d20d4c1ab808900c609046fb86890d021b94394865b0d3202f416081a10b6e30542d94bdf868e0a9c71f8b6380020d54174835306ae018c5e980931e2e086412f8bb704c2078412082831c510d1e6fd808900c638fc12783471ea2015405e86550e5619b43268c1d000e02245b143479bf638fc0448063068e145405e86530caa1ca439586410cda39245ef8c1d000e188419589731d2e3a047548bbe9d0337ec0448007065605d40018063048201e25efcc1d176e37ec0448063068e145471f824f000e09043108bd30b8231747528e8117bd3a9604980bd0ca61ca434c84110d2a0ba40f081cf04ba098415d4e49868e001c7244e6f84ba09846f84e498bb6178c1df85750c422edc5248c5c9bf7067c60e43479bf638fc0038621176e0d1c60e4dfb9c7e2edc5e98c1d051e024c150825f04b6067c0f082611bf538fe1278bea9c730cac1768906868f09041a34e3784823a926fdc08900c602f432b87190d0a001c1208df3044e0ba40e74de597e2127c5864bdf8c4229324a7c94f18b92f2e76a828917452d762ae8ee2868f0cac402424f8002093c14b8347087a2f7c5e58f8518ba110c5ae4bdf887a10fc2228b5d8c4231646248bdf0a3d0d1e127829700020d1c0cf8ef116b931565e98c1d0d9b18843664c2b98ba1f362298c3c868f093c1a387cc982b115462c47cd849e3d440038063011230743e68bd296f718844ba4aed893e047a3e6c32b051602f432a872b0cda05ca3e5c19f03423082127c24f053200046f2467d80020a641a9835f1c3a2d62208ce4901790b4e1448df6849f307400380010c42179c2ed824f087a0b4c7ae8e37187a36c472e83191caa2edc19ec2ed12450b4e21e862105a63e146308447088610443e542d3887a3d72127c19f0112018c127833d1eba145405e86570e321b043328c5d1bf619f4127833d033e022403180011eba145405e86570e321b0462e8dfb0c42148c24b850f05a50cf600386210bc6176c228845505262bb45db85751491093e5db819f0112018c1278f5d0a2a02f40038621067a1b340388007000218843e68b7b01b60a545e94b7b82d2188c07780f303190cf600380010c42178c2ed85750f960cf4524c55f14910cf632a872b0cda067c00380890679093e0cf80070112018c310824f0a2a02f432987290c822edc4ba832b17a63d347bb8b94867b0cf45b1c32b02e5093e06c819f000e02240008063089e114c6248c59176e30f41bb828f017a195432b872b0e3219b436083cb1cc60f241e78b2107da125c1278c54957f024c14a80da9497025420e47cb8c42178c2ed8c450aea29244ba8a4b0f9616741958a4d179a0a54420c09304b61b1e16680da8d6f2afc04f8bc68797157470f424f81a6179c2ed824f026a0524188424f833e022407b8170800f093c73788410d6e001c5b182a31d9a002a003c3cb0c42001c00088410a3e148c1278ef10c4630f425285388d6f0f2c003850f16f61adc3638089000218845db8beb187a2e3c1208db1033a31242218e3f1d7a2f4a363c6b70c42001c00088410d8d1ade5bd859b0796093c3108c170d6e36c476f4b7b8796210462e8f5d16c62edc5f5828307992d8e1278c1c8d6f145435b46c78a3e148c31185e70bb60a6470e835306aa14e41af84a906291ade1e580070c4200044208523092e093c0448063182e397458980fd033a1a8e05e8e4b023d0f360008063054e0d4c1aa85b30b6a0d5c17485b70aba15ac6198bb104822dea1e5c841049e0f341e58ed918290f2e1e68841000e022403183cb18ba111c6fd894f0d821c6432b80bd02d6176c1df85e30aea3ab21e5c3cd0c42210436386b7087e0f2c1f58c49012a10841bd8c2a879721041e680070c4200042918497049e2d8c363800100c616cc2da85b70aba30745db8beb1dd60d4c12083cb06ae1a8a363cbb705062faa35bc3cd000e188400088410a46125c1278063183a0a9c1a985b30b6a0d5c2db855d1dd62edc5f583cf04821a8e36382c10d6e1a8a1e6c24f079a38e25aec169032a3a3c5ae8f0586120d5272cc0ef1bd138e6420824f000e02240318f5d18ba111c71c8dfb0d821c6432b80bd032a3bc472c8b5c9de3387460e4dfb9bf63bae1b8837718923b963108ee1812a108271cc291176d37ee22386210002148c24b80631bf60f3a420c00715da093c003845518ba11442f185db183a38e45f5800b176e15d42af8241108138e600080d9049e30746f2c35306be30124a7c28705222e8a127c0070002093c06e80e701be2fac6d0832b1592023c4a78aed1bd23a5c6f24e0985da37ae2c9890a9bcb2bb419c850f0bce176c6248dff171e2edc18c82ed1eba242c2c98c5c95db114461e494f800e093c07280df1592023c0738beb1b420cac06e800100e618842f185db077e2bb428f8de91eba379462e8575083a2da45db842f0a5e) (q (ReplayFast.packedGroup 6 0x188459a8b41167e2cc4073824104ca148c2558aff0346381a132c007167e38cc59981e7011a2cd412080e700c606845a48def1586099220ec2ef1db20bbc1df8e3f1cae1bbc11d86bd0bce176c5708319083a0a843438be710032ecc7698b1c8ddf001c00086210bb617940d1819903422c0c291851f0a5e12ca35ec0e501ce397c55e468786ee10fc0468ae10c420244000817901ee395c03180bd0ca6195432b87290e561c64320862d0cca1a1434086870d732c2474e811e8d0f1884048800102f2040407b8e5700c6079c00b803d15ce2b4c12082ed1bed1a063108091000205e40808bc315ca3a2c5cf441d8c4202440008179004a00c472b83bf0bb617942da80db04be157406e841d0cfb148c730851e883b2b841df80070bb617940d084b7083a2f9c5d98b1d189e090424f82ed10011076031808d087e2f4c5db8ac517d50bbe06c80cd0c42000471f81790062034c17783cb8ada08d202acfa900aa2f0a177c0d9019a1884000823b1c7e05e4018825f020203dc72b800708aa0684205843d00c62b8433e808b017a194c394864105d7102c5db8af91d162faa11dcc1d0796000431186210d020bac7a8829716c630ac04a841d084208ec6f442eb8d02001c000862105d60bbc04a8db108422cfc019817885df0bac1e585150d023c0400080630c42179c2ed82ef0122395c0bc8b630632009401980f702020a5435c8523092e1b143778593176630e458e8af503ce1294176803d189a048433086670e521c2432e8687022608bc23e855d0d7a309a377ce57179e2c2c0d183988d8b1884000852300c62ca457e8bdb177e31140d182ed007a079c2528daf18be198433387290e1219743438113045e11f42ae8c370d7b0fd41ef46b9852a1884048800102f203dc72b80071e02018c0d0839707323afc5d98b1d03ce0bb4486811d049a199c42c8709058a1a1c497859d045d0e663108091000205e407b8e571e02018c04684430b262e7c58582ed023a199c3848659017a039406f8b5302fa2ae21cbc00703421884048800102f203dc72b806317b631846d7808b1f0a199c3848659159e02f2177c0071e0200040318b3f16962cc45a08c2b00e2023422180931e9a027c14a88411bb22cbc55681a103c608fc06f86950b3a2122175c3cb0a2a1a04003800100c618846ff8523092e39242028095083a1084211803500660dc41bd8dd5167a2d2c5988e8300820fac22383cf0d7a1afc36287290e561b9435c862d0d120e641cb8f2d000e3c0429f80631c7a2ccc0f38e651d76005c11f82ef05d611843774e498d0218840008dff0a46125c28f83bf079614542ed85e51c92395c730c4d10965392e2c98bd29c930efc31c800700c62d2c5988b411856157c1bb8f4d079e2cbc36281e3047e1b9434482289c6f1884048800102f203dc72b800703422ca40088bbf05da3a84567c0e501be2b3a5b1c6230c422d8a615c0071dad1a061e580071e02188471481a11c6e3d447538e4918562f4c2c986809c93034c7a88e3f1cae1884066800102f200c407b8e29087a3c54174840b18b22c845e9849f01163a82720cb0b1e4e2d4a71fc007168938de0038e290342036406683cb0002188428a8dff168a395c0bc803101ee097c74a840b1bf538a606c80cd000e3c040008621052611345a28c4902f2164c018825f17a537fe2ed83cb0bc60efc2ba80070bca31745a28bb718b2157c72b8b21096e127c51946338bb6178c1df857515e618ca6fdc43d1e02018c33e808b017a195c38c86651b5e164c5d98bdf163936be0318b2917be2efa33ec43d01b20334031867d173e2c2c04682ed017a392c75b4da183462ca458e8c238b262c2a5efc2ed02392b3e5b9817d159d2bce5ed855f173d18ce5cf8b0b05da24aa1e5cc1d05363d6c1e580070c42176c2f2845508a618cc5a28c151cae2c8425b8f7e8c67001c22a81a108a610f406980cd08160a6c00080630c4218cc59f808b0516395c0bc80bd163603dc32b87190cca047457982ed17610f2e1e58c1c96c702440bc802502021b065b180da8797102c1e58f5c8817001c07280df16d22b240be8b448797001c22a81a108a610f406980cd0d820a2c045800100c6188405e86570e3219941e58af3168a305472b817908162c82579c0070002018c3108b3f1cae05e458d803101ee04741748f14881703dc57643cb8d82022c145800708aa068421e8063017a1954395862d08a6113c066840b07963122205c08b000e3c0400080630c422cfc5d88c3902f2079c20580f70202005c01e8af28d8319343604b6381de03cc0c84805878e1f3636786408d833d74360829b000e0334227845508a61f34319867d03420a3c1e546c181be36821e5c08d087a0a6c0038063017a195c38c86c1168a30541e58e571cc62c82319c0070002188459f863317991f3600380010c422cc43198b9e8cfb001c000862116822f3c319ce6102f106860d181a7164e395c5a440078342039c5f580070342039433e44459756317431085e30bb615d460b855f148d001e0d080df01ce2fac60e8da10656001c5bd41a183421f32159c0630c65093e5f3844117e1068612781a1088a0acc21e80b9000e02243108beb1db22edc1208daf100a093441a42b385662faa222c4450f99196e1ae893a888b196c0d0843d000e000431085e70bb6) (ReplayFast.packedGroup 6 0x2411d800105460d5417d83531c8638fc000800906aa01cc70e8f2881731884048800102f203dc018800905460d5418482e906a60d5c7a8806f00c638745b18e41018e10f40458e17017a02e4581424b85460d5417d8007166d08ee00485e70bb608ec1258e570d7a0e5e79b8f7306be0c52125c0e701ca00240038f1b165908ee00480010c42179c2ed823b04fe0d4c1aa835705d2092c0488e5702f23a2418a803101ee0d7c12f8bcb1c81092e004800104fe0d4c0038b3105063ba459a423b801200043108e3f012205e40188e1b04760854780806300e6092c62e824f088e110c5db85a50b3e3afc120880d049a39e2125c23b087a188471f8091000205e407b80091cae085415385b506a60d54744835705d239041e6843f17fe2c7211dce3f001208b414f823b011602345e7423b9e0208540048e3f045a0a7c153824f18ba018c05e86530e521904340859317762eca116c621012200040bc80f70062395c004806306a60d54744825f06ae0ba4720808b017a194c32b87290e3219cc33281c1023a2c0a10ac009000e00042f385db05320d4c1aa835f10120c5205cc0630cae1c643328e5b0239002660e823b000e18840048db101723d4402a8215034211343778e57168908563108db1187a188404a800100c6085471f81790d7a00cc07b8421087a11341168e4f017908b603186570e3219945908aed18b1085672b8e3e834f113c76c40b98c4200246d8823b000e000403181a7016602e40d0844d0a463b94377849706e20dec72b84a9167a2cd459f8b31185e0104120880500f9069e11d8ae10c4200246d88405000e069c7c48b3f1762039c72b8ab8834f00243108db1012a00042f385db0bca38fc72b8179063200cc210844d16422edc62c84b705da127c48e4011800e00042278ee5006637545a240099e02069c0088f511856395c6d08c49034e00447a88c2b0c4202440008179020203dc019803104761af472b8ea70012018c046821505de02f210acf011ea20bac03780630ca6195c39487190c82199410a8593179a2b9475b803d05d201ec08f83e7092e08cc06c83dc842b195c38c86650ca61ca4320806f00c62bf4622803d00f6047c1f384970ae20f82008c009034e08ec00380010c4214540088e57042a068c0cc81a116362c0c2288ea2842b08ec0d380090a2a004435e8e57042a20047c44215834e145411d80090022024472b86bd0c4200040bc803101ee08542f385db0632092c11682ef88863172116cedb04c202343108091000205e407b86bd1cae018c05e86530cae1ca438c864b0c8219946d782ef045a3e6c04c8ab500f209cc768422d811a018c05e86570e321a1432987290d32192c1308f0104820af46f9859d039e1a541168407000a078c176809d160e09cc55542ef80c62c345ef8ba284971884048800102f2040407b8033004a395c1cc86c5072d00460038001169630ac59a8b41167e2cc404684430022068c0d08e5d15fd004612080e70126001c7808063017a194c32b87290e321904342801115fe0bb420882270b3a078473740118482039c003801101fe3a2c56b401180e2024c00380631eee01e45978039008207ac01b8379167900260d3823b1e02092c7a88c2b1cae1af46d08c2b1d4e0efc31c801118921884048800102f203dc72b8ea71e02018c04682eb017a195c38c86651c520024291426586ba0702008cc2b0c420244000817901ee395c1df86391e02018c132808d017a195c38c866505d60bbc2c98011023d0bbe0318aed17ad0bae6118b2884cb018c5e78b1d189e022c24f86a2849f2f9c5e1859317e5092e1df80071c7e395c12581a11c521bba125c23b034e145471f8621012200040bc80f70062176c72b86bd077e179410a867d034e145411d8e3f0122395c35e8621000205e401880f7042a0efc31c806305d602f432b87190cca1ae40d3823b0a2a38fc72b82eb0c420244000817901ee179c2ed83190d7a0efc31c824b049e3b6c130826485d717942ed83bf096e178c2ba808d18a22c746278e87093e1f1a132c241077e176c2f1857500c638dc6f9855f13160cec208424f97ce3bd45868de5011a3a82125ce3f0122395c35e8621000205e401880f7042a0efc31c80630d0e18cc1cb8be70116079c743824a842b036412f8dfa834f0bbc76c841d000208540d181a7171d085611d82ef083a09940488e57000218840bc810101ee018c1278523092e0854584811f0cc21ca432082ea842b0bbc3108001049e148c28f823b083a09940488e570d7a05e40128abd054200cc00e803115c2188c34485af17d6090456184a507be14e42c1817d04f2085474687e68d130bbc31080010476107413280911cae1af40bc8101157a0a8457080630aba24bc1208aad1cca1a24372864905d52abe176812485d708ec175492f847630ca127c23b05de107413280911cae00043108179004a00cc1278bb10ad62aba127c23b05de107413280911cae000435e862102f2009455e82a101ee00cc570824f04822ab45618aaf125e381c58e4ac39c0e2c6a557c5db0bca2aba497c1e70116018c2ae8ac31cca11043448b270dca0bb4728424f84762f9c5f28ef5161a093c0468ea1125e125c1f24abd95c216d42b58c3317621bbc55cced316352ab67038b0a925f2f0c12781e71585099657080070002))) (q (q (ReplayFast.packedGroup 6 0xcac3378beb18b2099c27488608cdf2b34336c4e902ae19862f385db06220da410f4645800e002457086230c4205cc319c455083b147c29183dd89a214e20b9c067033e02245e9832b05661954395866d1cea2ddc0b942b397d62da462c80e91ef908ee311818c83af0c640eb4007968a001c60e4011951e055c5fb40079892001c31182b3035e05b400385e70bb618cc18c83dd0476004219fc5931ed90cf60338f70847708ec06180cf03ae013420542b38bce176c319831907ba00441df800701aa0324159825f0b4a00043108a8114e6147419e42b385660cac20e833e85672e7c58582ed05650cfe310890b120e164c19f4633800e06e400880d50192002422285a504bd11165e98c59084313a436643dd9ece001a1e6c2ed1f0d092e26f853883af188c21b8bd306560f74310890b120e101c48140118112001c0c980d71cd23d7431c8515002230645d58c5d182e3bbc1bb855f03ae2c4c07e824b0b262f1c35b8f4d170e011400b862d0e56195435f80bd1cc603846ef424b81ae3d740008a8f0c4611142748c2117ee06bc77d41d781ae3d7462e8623023606ac5bf84e9088a164c5e3816d813e0632008cc49000e035c7ae85db0bc615d42f380110632075c04f8c5d04962edc176816d06562c2a125c24b07330cac6f5423b80022a0c195839883af176c2f1857518ba2edc3118437079a36b42104011800e035c7ae85e70bb606ac0dc81d7028a0c441b5821f09d23162003c001000e024c14a825f047629d42d28007047600445a58b3116822ce404f86230bce178c2ed8575167e157c319831915fe0bb421b84208c6708ec0008a75028a2cda11dcc1d000e024c14a825f047600242d2c0f1004e007c205c3f9010908ee00880070bce178c2ed857508160c642d28bb3163a314474382ed04751696311809f086e176c2f1857518ba0f7471784218c42247c49484071221102e00481451809075e2ed85e30aea00043108a81154e2a5c28e8a4880232d1400381d708a6004460e41d781260a5412f8027108216ca008c00701260a5412f86b10012004462486b10bb6179c18c8b2118b213a40d3cf9902d70bb45db40118062009c2f385db0bca05141888011026902e673b809c800f178c2ed800701722d140cf819d0f9630645d58bc718ba2c4c72e85930aea305c222855f02d6261205cc0b916721ac40d040b98d621f2a003ce3d000e02e45a28bd303ae30742f385db06320cac0d38bb3163a0bb448641a786560efc2f385db0632188420581a7084225cc175859305da2efa210c3bf08161884208851f0a46125c2528421177e2c241a8806501fa1cac331811e88430cac31182ed05d62c44773894306ca14e20d3c451034d1076366841189d219141768bbc88170cac3108763120e242c27482eb0b2603f463089bf0a46125c09286650e3219bc0b741d797a602e45a285db000e00042f281d7151e306462e8593088a13a46108bf702ba055c2598f1e83af176c05c85e30aea2f4c5a285e7000e0c6419581d717662c746288e8705da24220ebcbd30172075c5a2416d85da2c6c59482eb02d90f765db83cd85da2c821ccc001150229cc7048aa68567188450e89228497178c2ed8bcd0aea2bcc11dc327121102e65a28007017230747ae832b16f631242748c14845b179c2ed8319000218845408a73151e147471c40b98536179c2ed83190002188c3108a83178e2f3c5cf8b0b00d603c417680b908a6036c04787790ee610dc203876a81732c2c31085db0bca1ac45e684b717ae127c2748918800f2f4c00380b9168908563118e7283af0cac38b8c5c817339d405c41a7989231642748c548173000431085e30bb62a045478a99154e0cac2c989730a3a39742ba816d152d001e003813f0011001e0038f5c8023051c256400980022a72003cbd3000e0022005c4e918190026063829b1ec1001e22a800106d63c74000800700020cac0a2851d16f5001e0a28a8e800300040048007034e0a8c1a9835506ae0ba4184800b017238747478011089a2d8a05cc00b034e02e4004400b8012069c00082a306aa0bec1a98f51042a08b41b7817d1c46002c7618efd1d19002e0d38009045a002c000821501220a8c037835306aa0bec1b781d701b611541848007161a06945f8422d842a00240d3800105460d5418482e906a60d5c7a88e1d16c608b41498010842b00240d3800105460d541848f51000e39143b38c2a834f00240008621034e025471f8e5702f200cc21080d9089a0d4c1aa8e8906ae0ba400841a7801200043108e3f012205e40188e1b0c4238fc048800102f200740188e57042a002478081a718ba093c116817d1c463b0c1088e8c845b001c7808ec50b263b1a0d3c0091d9e000472b8215000e02cc05b8623054e0d4c1aa8e8906ae0ba476281911bea004422a85b30b6e0acc5db40118c420244000817901ee395c00380111e4e06945b840119606066c5934007801208ec2058007002202e60d3800a8023002411d840b000e0004151835506120ba41a983571ea202543108e1d002205e405c8b6301ee113c720828d18b9004600080090816092c003c23b012a00043108215000e05e4019842101b210f4227894f0459001e11d82150c4236c4004800700c6178c2ed8b31167e2cd41208283002231742ba84470abe394c39e8ebc8477) (ReplayFast.packedGroup 6 0x304415981cf839e3002159c1d301690abe0038293852e15b470f422d800e02d40008f511506055c5e240b5983a02d41b680071ea208b45f38b65179e0d74421425383d2085a116c007016a0db41168f5104a61a3c149806f056602141fc82ae8567188c31080c3018e1072157cf5106da2f4c149806f0c4618842ed85e5010a0abc29c85190966051409881cf18210abe31084df09a61462149cbd308420cac5f88b7106ba0aba129c007054a02d41b6822d1ea201bc3118ed9019a031c11d804d0ada021411a83ff03d210d4343422d9ea2000454386450ece08b205acc1d18920cfc15980070012094c32680b501e23d4443e829700de188c31085db0bca0a4c2db8c5d0b260d4439586af0e0a0d042d381cf0aba08d400f8085080214e428c81310b4a12ca129c0071ea238f4159833f001203c40cf887d00de1934195829304a60d64228840b07f215c401083de86b318e405e80690f22164c6224253865603c414b806f0caa196439587090d221acc1a082d104c2094c79f81e103ca08d435e80510b262e721a0c32b01e2067c14b806f06ae0b2c7ab834105d21af400f8f14852703c414b8f5100de188c31085db0bca0b5c16a836b052609ec0268085063605140ae82390a7214641a3c3d709650cfe1598007052e11547ad432796d2038456442b3983a31240038f5108890aa62298358852701bc18d8f06800f001c5a2425b8002055c5474007800e3072127c2a10b69075e03580510109001e6028173000d073e195833e82e7055c0044007839e001c57085e70bb60db40b981d717662f9c5b2806706ba03a41498c4f03720c6458e82ed121d075e0b980d50192001c1b681cf0bce176c0eb81b90632093c12d82a904e60acc5a88b5516062d3c176823d10050ace159835d064e251a159c5e70bb60c645d18ef506b60d1a127c5e70bb60c641b68ae1049e0acc5a88b5316e62c0c17683988567087c0cf808906ba03a4776840905d6019405e86590e121acc1598593173e0bb41a342b3833e2efc5ed82ed1ead093e1278f531ed9075e003836d0002075c3408a86855f188449d894309d2164c6304173800e073c570819f011218840b98bb317ce31445b2806706ba03a435b8293189e08ec159851f055e19e438486591d8202f2159c43d05650a4e5b2819f01123e1470a4173800e073c0b98beb03ae08ec1498b68868f0c9c480429395c22edc074835d033e022431080670526110c05e86530e5219cc15982af0a3d0ace033809301b2096c13082731be608f45ca429380ce03a41ae819f01121884149851f0a46125c15786770cf21c6438486650cb202f421f8ab301fa2aba157c525038d075e003836d039e08ec15783470566075c5de434786da179c2ed865b16e10ace075804d06da0acc1b681d706ba0d1c1e6c06b08150d1e2f185db0aea310c2af832712810ace63084e9106d0abe000862114f214741ae89b08553024c710825a83af179c2ed865a82e7001c1b681cf0552075c0b9822d00d608ec04780eb01b611445e9832b055e30f2116c001154e2a0c53c859306562eba0b9c00706da2f4c3228ae102e610845de41d7849e3d4c4c741cf800208b40e783470d722a620e7c00703ae024c150825b04be07ac13e822d01da07840138ae10bce176c06b81ab0b6a16cc18c855d05661afc0d781ab00022a0428e8eb314e6019c0e7822905da3e321a3c00703ae024c150825b04be07ac13e822d01da009c570819f01120d1c06d845508a639a4336867d0542024c12f81eb04b609840008a810a3a38ec7598ea516ba37c2116c1d70542024c12f81eb04b609840038ae1033e02241168bb317ce2e445b28067047a0d7407483471be508b600381d701260a8412f81eb03c2009c00f822d0186035c2da85b305661af40008a8114f23a4c759806706ba2e2a159c027003e000435e8a86845b024c150825b04be07ac13e81e1004e0984570819f011200041a382b308aa036c075822d150d0ace570819f01122fac11680eb01b6114c7348bb70112067c57082b30cae1c64342836d0bce176c1e68319043e13a42088b9b047a089a1e6c089033e2b8415986570e321a1432987290d320f342ae85b10b6e18cc27481450cc118ce5b88b9b01d208f47cb43cd845208f40a28b82845b00045408a791d263acc033835d1be5075e00385e70bb618cc0eb8bb3179e08b40d58319079a2c72116c0011532035c06a85b30b6a030c067836d16ca1afc35841d78c66035c06a85b30b6a030c06781d7035606bc33786890d7e08b2344c0c3019e000435f8a828cdf001c344866f0459075e31980d701aa16cc2da80c3019e001c2f385db06da1b140dc831903ae2f4c19586bf00022a045438a7914e60d74176890083af179c2ed8633019e030c06b80d50b6a16cc36281b903ad1b16003836d0c8a08ec35fc04d0d7b15fc0424633800e00043198a990d6e1ae60ab8c008d6f2f3c1958be706da2d941ae89468d632f3c3718be68d2b055c1b4466d80022a1c3368bf08d132f5c274866100023a42343c277015d1a062f385db17e2196e2748661043e051418c4645800218845418a8714f21474195865a8c670024322863302ae2e9a319c645173e0cac0038ba30c4618841b68b5106ba24ec274863317791916004864502ae301233ec66d18b119be310827917a6)) (q (ReplayFast.packedGroup 6 0x17c430f439980e20f821cbc07107c5002e202800a86b7024c79641a1833e06821acc0011d550d461c08da8868301446cf433f80022a9a177c00115490bae0008aa0855f000454c426580022a5a12dc001152509560008a8684770004541422d80022a0210fc00114f908560008a78839f000453941a7800229ba0bcc00114e905ce0008a8e82db3d2c03c416b81ce3a2a02ac08b033e0cac02a816e817b01c41f240b9835e148a02ac05504a902d628f852108da13e202acf250ce1004637286b48017001c2f385db0016395c1cb400b800e3874311816d002202d402a800b000e3bfc3108921064e01346f38de3106a02e405e8be3148d02f62f185db081615d2005cb45000e0a64008800a816b001c0088eff016a02e600382991ece0d52005c35503763bfc00540118172004400385db0bce0c5470e8214817300441934055800e387411d4011800e387400486231df5001e05e8c01000e02f45fb4007800e395c05e80550352179c2ed83131e0200447a88621012205e4012803104660a9405a4011800e179c2ed8e57017a0c4c780801106d201540be862302d610dc0d34055800e004405e83270bce176c72b83131e020da40b98bf70172073c7a88054839f001c00880bd064e05cc19f806b0bce176c72b83131e020da40488623043e102405c8f51039e375406a80c3036a08cc0f48277015e06440a9825b055e2d620e7c33f00d6395c01881010466058c0628401010905ce003833f00d602f472b8623039e030c042822d02fe05cc0b1422d8c4610da0e7c007067e01ac05e8e570122188c3108179020206440b180eb010a05ce1fe8434817b05cc60e8011000e000405e8a9917ce2d940a880e906ba05746268e57163a2bd407c806516ca3b1c0e086770e32199408f849709363c7c62740bd8022073c7a8805506da001c05e815102ba096c03281a3045a06d417782af15b62db45b880f909360992157c5db1cae179425886230a66068c15780e906ba0baa177c4411f410bae032808d1c290abe5f7834117e108b6003801106da3d4402a80bd04b6068c03280910c4618840bc819101ee03ac157822d05d60996132811e85d72db424b849b1e3e2dc2157c06f087a036c15282ee845b00447a8805504b6068c032808d045a00445f542658cce1c2432c835884b702340088f5100aa0db40038e5716062c341ae825b06a210fc72a82a91635096e7a880690f4a2c6c15482ea817b023472b8001150e3a4c5398a7900ca068c1ae825b14de03e413281b5154a110405e86530cae1ca438c86730cca071c08e811f05d2144410f42658002395c5398065011a18840e086770cf21c6438486650cb2047c05e8497087a11042918aa484b700045418a8702fe29ac13c8267064a216a0e7cc1d1892001c0088e570bce176c18c836d043e3c0420482af02a2395c0e78ae1011a0d440d1835904b609921acc08d017a1d1c5f542658346194c32b87290e3219cc332811d05da2e8c5a88e9f04c90d4672b8b03161a0664116c0e904590abe10f8f01081202345708e57039e00045438e9314e629e40d1822d86ba385204fc0f902390046008829700de001c72b8091000218842f385db013e06a407981790062007478a823506260d9416b86bd1539027e60e8c05000e0044037809f1e2a00c46ea81b50bb6395c2f28f01055e057425886230a6a08b45b28b1d189a313c1a0c5270936289a116cf51052608b2157c0111ea2000454c8a830526164c553409f989202340088297001203c4003833f00de0c6c16b85b71e6609840a882e91ea2395c04f887d05de1af411a8b2103c201940d182af0dca1a5c385822d04a216a45ed422d9c96317204fc2930023001c04f8e570bce176c18c8001002205f47808e57045a074c0b58f010c4610dc62481a7834e087a0b5c16b16210c9e0008a8a845b0d940ab821f0002188c5408a9914e60bb420384371225027e04f8c1c817308b410f40b5978a164c608409f800e395c2f385db0632002405c85151e02188c1938edb013e09840c88f0d02a202d46004327800e395c2f385db0632002405c832706d60d042f185e703f601ac078833f010a395c04885e30bca102c20083ff02c60e240808036867f013c19f4341801203c47808e570c4601446ce843506a2300219fc6231e1d0c9e004815101e201ac72b8f010c460cfc193804d010a0d041ff843518920d4610f82eb080e3174489859305da2e7a1a0c0f100d6013404280910c460c841a082cb07fe10d40574341809a03c403580850ba6178c2ed840b07fe15d42ad8588867f00240288d9f02a203c477c80d5064e09d416a858304250c9e3118190855f19a408e825b81f22be2116c407162205ac48940b5811a02d205cc29b000e395c2f385db0632002407880b906d63d820d3c407122505ae1768ba68173312400480f1053602e40b585bf05a905ae7808e57015a2c840b58407034d05ae0b589128173188c0048151032102d6193821f039e10242038b11034602d400180b91591073e0328067161102d605e86570e3219940b5811c800f2d140038bf7000e096c05a4007845a02d400385e70bb600241578157027e0c4c19f81cf18210cfe152806f0bce176c189856d04710abe05a8009055e1a52159c1e9054a01bc1e542af816a179c2ed82af045a002409f81570626) (ReplayFast.packedGroup 6 0x1c9e13d86ef803600b410b43298652184a1a6c37710850ca631f8726826f00ec03d8f430ca5008e09b802b019204d449187650eb61dbc3ad802b0192248c09a8dc3026e03340658023011e02441a681d30dde1ddc0c68501065e1d3c3a687550ea613243ac8095012602442038d55065233fa3b7cf0b0efe370c04980910eee1dbc6a6832919e51dde04780910a0e07540c6476f8eee13243cf833b0edd1dde3d1833b0eed1dfe049809119ee353c1958d608ecb023c0488141027606223adc02b0192248c09a81370eb6074c0a08929065a1e9a3adc02b0192248c09a808f0122062409d8929065e1d6a09bc02b019204d4491877f027604dc4948796826f00ac064877f026e042c09a8dc30f061d9404780910bfa063428085070f121e2c22e84c91b991dfe04780910312074c3bf83330e9124a630283ca9247023c048813d02860622490c60509aa0f2a413c29d03e208d240cc297123d205602c80ae83f3209c40c838f102907de0fb81f90bdd247e0f482349233019c0f184948883023422086349227149c649491181de09c4057490f81e6242e0d680da921303cc0d780da920f114c1cb49039b2a184a43ec06d10f9240631d872290fb01c4257486185320b4242dcf430131210e27986428d470194351416f833a05bc7b7811e908303640638235003e021241bc1b1020604d241ac4a508a20e5a3b1c44b0ec51f2e07780ae8f4b143405681908ee7181c3d287cb065a0cbc19888b10ee6215a402c29906a91386270878e8f971f2c19087a50c0e20140e9836b06de0a641aa80c3036606dc0c5818902be143402680ae900b1f2c3d286070ee51f1e28386268f4b1f1c3d287cb928e0ccc45147a991460cdc43547a583a60c841b5860706de0a641aa81bb0f5206dc0618119022e1f1c3d2810b0c0a18640b280850b0a25c44be8965114620344c182050f951f1e08c87c68ed717443b5450383be140c29c47c7900a0c84085860703a60dac1b7829906aa06ec3d4832f0662215c15586050596238c47688d70f8e23f436c88098c7616f2402c32f065a22c2401c4e11003141c78147cb8f8e260c36c85cf0a7a153a3e3c45b097612023d2c6030f4a0cbc47b47a989c2141c29947a58c06262a3c7c1d30ef3141c29c477383a60c841b5836f05320b241aa81b3036e06240b1815f014e138c042476b8bb6189a3b3c46707c51d8e1c083de8e0315343228700877b188431343b3876600841de47578bc6189a3a3c059085e0dec1da473d89fa119c246472f8dae1bc42a685c908fd1cb6098860d096d1cae30683128e530eac204472188ca123238cc3ad08151c5e306813106251c560ed836a8e270a7c1a946158e3a1852385c5f30c4d1b1e2a38545006d076616286c6839b07640e680da8e130464246470585960db2381c15503151be63ab832f0f1d1b8616585c088530234043842889d713ac370871f0c291bd614f8edc8de7007410846ef8a1a36f406d808f03191a5e0e0869701311bb602d82168dd70f243e6807c8dcb010c03280e10132027c371ce0d0c951b6e2f982168dab141c0c846d380820fac1e487cd00f51b3626f85368d9703c4362c0531b391afe1ae819902d91af60d182ed02391aee02886b98802021235bc5090bea189a35ac08f031d0b4e11f82d2870b142c3134383870a0e0c2f746b38a0a10d2358c29901e60d8c168422783c63ddc70182268d2b06ec34a46af86e60f1a34bce850ce90c2e18583050bdd1a561538da68cff35ec33f8d828d273abc0e14691807601e2347c035042d1a262b580bc802f15bc00b46878be2189a342c2e91d411a06174834c8cff0de41ef467d8ab20ee2328c0fd032a193c3288e4d0ab604740e082e906ae0d3233cc195007a05b2338c1850c4d19be285818c8cdb03140ebc3f903ad199e22e838d08fd0c5e3498e4d091d0c3e18785e1062d199673583c88c5701a4315405585160152330c08b1e7d196e1428f96822303ec0884659810e3d1204fc197013d195e03586be8cab065c7b44653810e377228ec0010a39193602d821080fb018c03e407980c601e203dc06300f501fe031807e82df02240b7422780ce089a04ec08701390946045825082e302240b84175811205d21e4c069079102660438098881f023420743c780d20f1a1e7c069079d08ae033822a845f019c117422980ce08a2092c0650249047e032811e82430194090412380ca048a08ec06502391036046840c8137021c04d46458e421bca31cc72d0da513d638c84f48c6b1ca43d444958e521252319c7290d9518c637686ea8c5b1bb436d46298e261c0a30fc7130da9173e38986f489ef1cbc27b45a98e5e1be22d2c6e50e15156e384867889e71cac27945158e561aea27cc72b0cfd13de38a85ce802f18d400b44f58c62005a279c62d002d1256314801682db0394031816c8927018c0ca80e7048200f40b64491853e097a169c06705a5123e07e80651c59095e04982568833025420c40af811e02ba119c06f0465106e04a841a883f025420f423780de08da11ac06f046908e6037823884bf024c12f42598126096212ec09304b912362fa848e888b188427a44218c4213da20ec62109f1104631084f287bf01c41ef413580da04d2205c5f30ab510262fa849487cb17d424843e38bea12321f0c5f50925021603580848797))))) (q (q (q (ReplayFast.packedGroup 6 0x366231ec1550029155600a8555091232ba2aac3e70aaa01ac1938a748c0f29ac313455587ce00a400c8015090e14341da448b8c7a11fa00ac7ad002a143c43e80710f422a04489814d0e6e15546c283e700e201b430383ef1af2338c245849b0f691cde287891310fa0f9c03587370c0e0fb424c83e90f6a122c64447378a1e21f4037806d004e1d041f58d7d1a963394494849f1a6a08fc39b4913829a14da3d6c01512261e8454087ad0e822a2c287887d00d6126429887c1029a29f2545c07100d6322a3d6c50f10fa01c40368a970d861eb46718d5d09362a2a54bc50f10fa01bc03683ed1a96339454b8d5e8007039c12082830c6a1a8c320800300f12a5e24f8a8b84821cda543c2eb0c4d2a0e038806b04ca189a540c07108ca32e41f68cba94fb149c63647a180e21e846b283ed1ad5244e1f38071122629ac53e8c3b07d60fb46be49138f9e189a3a0c06b19211556287887d00e201b40358c6b191a244c633849b0f8100561f38555002a1d045458a8707d60fb45418a811af92a0e5458a870aaa00543a08a82952729ac6164a8387da2a0c6b54a878aaa00543a08a8b07ce01c43d683ef1af22a1c6b24a8f851239ea113c23f044d2a2e3a080150aaa01c40358c8b00d632443d0806b07ce0fa46448a8795022a0e0a68538950300a400c848b0a0a0ed253ec07100d62a7c54a83e9152129e603587cf04a929ae01480190bea17cc1dc497381a2030416b45a38b4608ea3e7c0d300de01ac0148ee50017002c15747418e8215544b9838b0f9d25ce00080150aaa0f9c014801912e614b40aa84d914d6358a53ac029003229ae38583b892e705546b647418e8215523d0c06b18fd005600a85550f4225cc0358c7f0aaa05543d0497387ce01bc3e78155091219f439d8d3f047e349a3e7c0710f77055425347a18f76005426a87d100d61ee42658c91002a13543e887b909961e841f3897300de19f43e7497387d635f23d0c01509aa1f442aa80710f761ee42658d8502aa1e823e7c7cf0e751eee08c85548f570bb46b946c380e201bc6a4455580e232e423280150aaa0fac65b86c30eda329a361c06f195608fc39d455587ce11941f5855507da01ac0d38cbd197614b431344f789ee1c6a232c06b18c900560358525002a1194632400d8d8639b42b78e71001a047a232c52508c901560f380548ef717a42ee84b288cb005426a80d1019e01bc036806b18ea31a43a08c91099a131c26087bd0f92119430689730ef51d06035815518fd1ba62c8858f0a86102a00ac0150f5605543dd83ed0dd21eec1f683eb0f56135403780271afa1d04494c5590dd91d063a087cf9a6a08fc6a547bb8f5613543d684cd098e04643de47ad80e236123d5c0710f5632e2390c5090e411eae1f583ed196e1eac3d68a6b194d1eb60378cab047e13543a847ab80de32ac26a8559194e08fc3a8c7410dd31ba430b4555805200642fa85f307722bba00accaf002a053c6b5807107da359200ac06d00d6059400a83e709aa139424484cf80e2129e6b284a387d6358a00ac3e7002a01bc0368029004a00640138497099e1e841f58c031ada34fc66d8d091ac6129c25180e5032e0ee433e85551a4e1d442f7467d8052006433e47a180e235923a8cf770c8238343a881228ee3125c272476d8ab229aa3b4c4330c4d1d4617482e08dd713f4313401581a6033c03586210a3e0bba002c015000a1baa39ac2cb06dd1b4e1b986d28c0f181c25d84c70f55181e3d684bd0f81181626084c70e6e119439a45878b0e181c30287510982131c3b884650f7518162be85790c09181e2ae82210ea21304263877108ca1db22c3c6070c0a15f42c387688c0b0064013821701a2030416b8605047e090469246078af216143b446058182034416b806b0032009c10b8c7100d608f463e44d58c0e135430247759eaa0af2302c60501a6033c038806d0a4229d428f446580e201b423284b28ea31dd411087ce8c0b034c06786050a41181e26a8d8d00da339c0388607093a361a303c607064201b426a8071095e1e8419987508f8b161410b460789aa24a40368071095e01bc6b88d6719ba350c24e83cb0c06181c3b8c7c50ee2088439b4a7588da12ca494c0d3019e24a429044d58c3a034c06784d514e714846b64a6f8a02189a3d7c241047e348a3b4c76904421eba535c019004e085a315c62b045129262808190948f078c50ec291045126fe0108029005e00d46c883e48da3114c1ef45a78ae2247a2d2c2a31e0913be2778dd2881f103c2d385a50da1261606080bf06f6017401b497385d20bb41aa8c84928703ac0424941831a1b540808dd2839b0734404493b88d20eda497c5cb05cd248e1c888438a7e1532404c5070a69171e2e385cf0a9e170c2e586131b920b9a2e3c6a70e460b9c2e386128e0314fc38085948f4f02b413c46458c8a1c3a3a4c4dd07951d16047809103a606223a1c7430e921d123a1c3310e851e8e316847e8f3f143421b479789a612c23a1c32f0e851e2e309878990121c8a3c1c08f0036024c016821704f51dfe047809304f11dbe04780910a1604640c74753811e02443a94749866e1d223b2c5fd0c251d6e30483468eb3025404784368eab14fc2a747538a0e076c0c6474f812a024427e874e849b09342038d51199e0bb469c474f88ce10723a6c6db04f5) (q (ReplayFast.packedGroup 6 0xf0e0dd851e878317fc2fd8a6485fb03c416b428f87260e4440942578aa619142dd4107820e13ba112c8ef065e2602111c56b0da1087617e86f481c316bc06c85b0818317742ea85e30bd207d405dc2970469026604c87b909861ed204cc4c9097e1f02043c4f70c2500662af8a1c800301b404c800100321a4c1f68ce48033000404c80e107d600641f380c100da01ac0e78d9880330f9c1f580c100da01ac0e78029003202ec04383b4841714340c840e180d600040368c68818301b45358b14817701b434983eb19c1018628483e0802b175c2e884b680030a3c00a820b01320004060821d00c1021e243862680c3056c07c83e700de01ac03080290032095c0438043191e31d4636843f06ee065c07080bb08460ed423c84d909ba044c112865d1c1a1254111809e8177010c04380f9032e038405d887c876f139c28d425784ae0f9c535806b076e318a10ec01907ce0304014821d01a60a3c1da84871dca0f0a10ec0c10052034c772842d078502ee3278e851c9a087408f80bb078210ca1e1c3e70c0e03021a6c2110815095e06880cf1d92001a060c099000201ac0608c7d051e082c0ad846504ae005218fc49106d9095e12b828301d203440358027063e022c12f8c76863f01ac644804906e6065c12b80f900c208747428e01122613cc63b81e318e2044c1c6887d1eb2318a10ec663043a197a112c0f90d4618d424b865d044908761e1811e81830004147820b02b600541f3806b08ca065c30e821d018225cc374826106ae09d4631804301c21a5a10ec06b0002322404c806b00020054105828f0b7e325422382570abe16dc30e815b08ca1f3c07c83731536189c18f821d093e02746d583ce843b000414784b900d6324c296821d0ea21cea18fc06b0032022c043808d18ee318c64784311221087600a809900c20a442af844706e6012410e87070b55095e037806b18e9030606880c105a9089612b811280030264112800084af11e42724225802a0264105828f063e0fac01e815b01f20f9c0378061005200641128d111a0a121c12b867d076a326c681842d010e037c7bb81e3069a3452112c099051e005407c83e7044a121c12b8419013a195426a8770883300a400c83b50846039401e806f0cc615bc742864710fa01e464f823f0cfa3272112c50d04490fa622e848a844b0a3c105809907d618740378d47032e039400a803d01f20f9c069806100521404285841909ca35ec24b808d087e0ddc32a86a30cc619ac2798f63044a0f3a18fc50700030f9c1f5800114d630a2000c0010c4d0a3e04c83e7063e0fb41f58a93000235f4313802900321434147431f81320054085806f00d61d041f4849d18ea322425384890f82133418f448987ce034c067807100da00a400c84af09120ed439e851e863f082c3e087c906420c7c30d85870c09129e00a810b00da01ac0ea8160891301c403684af0e42143c26a87bd098e132c3e8420b80d6082c63f44338086021c07c819710fa0384327864b1c9a13d431a82230239082e10580df00d60c9c1f380710f42129c6018ca1076f189c12bc029003210cc494420b80e201bc10584a71a7e3ddc3b68d268417190c2678257002a01b466d80f907ce3804742803d005200641058423085e026c6504257802a02640368cdb01f201bc69f86431c02190401e83e71ad202341bb89191a4e156c33e409d834a127c08f409980e2359404c8a8b002a01c42448d5d07ce12d45358015151600f4038806b04ca155407c809d0d8605ac3218e010ed200a400c820b8ab60ed204ec0e7007a0f9c03886c3048205ac32086431c1a3a1427c876d1a62328c0f180290032027413684230416152c1db409d80e2009c04e87ad04c2099c28982571a3d1556038806d19c5144e038806d199a34ac07c86bc896b0264545807102b6144a244c0711876042c24480d1096a056c1f380d300e200a400c86c30a260e2c1da83b70e7a15642bb84191a6208fc39f87330e72101c33f45139b0a0fbc6bc44898a1a2a0a04cc09900e2344a04cc07100da0264244819719c51226545801501ca00f41f3807100de01b46a48ce31aba03e40b58241050619042aa8e0d0a4a19542448d850e62144a2adc47902250266545801500e201bc0368d651a92338c07c809906ae0d7c3d58f26813301c404c8cfd00e230ec0358265019e009431385011ba50a3e28583b4813301b408583e700d602240b0806d00e2338c0378d49007a03440678061013219042898e0d051e1a0404f409980da01c4671806f1a92039406880cf01823ddc69882d104ea3d341308ca31aa6026419e86511ae5144e0cb80f901ca00f403086410c86191c70686351c02156c32a81130386125c23c85250a2613542724929890e0ed2340c6811ae5087672680f9013e087427a49138116079c279487d81c2026a3dfc60d06311ef63dc84cd0f791eee2f483e08913126c26084c509aa1f42232c06b18d90056244806b18fe0054244815508c91a4e036806b18d118f628780d3019e01c4036806b005200942f285db0c42073c7728dd5096e127c28e87be8aab1a4c03c44898aaa122431e807119711eb6136809c8e6f1c8c30b44898912133a2aac3eb0912005403887bb196d122600a83e7003200a42aa806b076a12240d384870c0d15562aa801502aa01ac0d383e714d6) (ReplayFast.packedGroup 6 0xa62ac802888af0b7c01b444f854a08d20decdd1000d000e0338002805302b42f980290e8e0dec28583bd083d04b616282350016189a014c5f313ae09dc014850b0232189c0038e1d1e6e062a014c9d704ee0b1402c80ad089e12dc2f983b5006a08d400587c70c4e060c0c281870a02016405683b506fa0de401480a1096e023c396850f08ae036c0de812c8e5b0e2c368872c936314444d849d784e20164056844f0b8127564be832f11d91c4e121823d18e5113e22785bf04ed113e2f982a1049e097c06b844f006a1c4c00383850769274e197880c898f0ccc26349d18322063c4e7c1c91ba51b464e889cf0da125164a2897c825b04b40b349b7898e0ccc2ad412d864604b40b049a58d2e23524cdc9df071a285a4ccc153031125063068dca915722ac199863d071a2302455c33311910fa64c9832f11fd0d3e30b894107d218f20dec4e5025e06f42d7834e8e5b1cb430b89df149e285c4f988ab14c11cb638e87250dae18c43968f350a522822396c529148516be39684e4898f16bc4cd89a5098e26da2d7c5af099613244cc49d193be285c2638a60939f132c26489da938f132c4a549c59ac2356c1ae8d0a938734f43d78c7a8d171a2c457c333065a2282345c68b115d268e056879e92cf116c4b346858d0a22c20e8c1d1010926560d785208cfb074433e49818a1a10e24b9c501082125164a98957128a25924a3c5f9146525161c684c71af9250e199899e92833e9c4d84599849210142cc493d9a4234cc2c98d36926f0de41cc45958a7e1652496c3930722270a495c4c313ed229e6df836e8fb312fc51347ad86660cdc3ec47378e6e153a275c4c309d51cde2e78736841718446ca8754815302a41054601914e297a267c2070c01123628584cf0bbe123239ec601066e1eb2300c73d10ad165e1908f0a89bb0ccc478448d8232137424645638a7e165a2a0c5410c0216741108562925304ec0a0818a924312c425984510a3d244e063852089d717ec2754911856a10ca487c46f07a20e22481c44d149524061c586e8917f11bc2f74435880a0e2c21a48ab871a131c6e38f348e07056c38148a78b3a295a43ec44d0835187e1c68db6884f0b64179440788ba101c263838d08fe109c30f86d881db062c0c780ed015d1efe09887be90e7007c01a83b48b63143405485b08da3282426689ce8cab0cdc43942f185b217f417845af8b5e268a2adc55b117e23ac26388d48ab719542ad84cd1169195645c84cb119916be26689948b571b442d744c190fa16ac32a84c090fb22ac453887c915727d450384c5138d229e25f84cb13a11b4619986d090fb276425e8a24898327ec26089cc90db17f42fc892a9073130c45b48138a8216742cb47eb91ca144447143358fd60cd43ea4809835a062a3efc0ef05a91f466bb85271a191ad604886b48f9f07440c880eb02c11f0606c80c705a91d46285811909b61022387c1190ea113b60b484ec892b125438741ed83da08423dec37b083d1ee62fe892c8f6b081c10287de8a93182c2a485ee8f63081c10287e48f5b080c3ff47ab9b2a18423d1c20110711e8626d848c8f3b13f4233805f00b60f821a6ca4b083e113c370834c8ee30e2c3b6c90310851da61c889230def1e8c37b475183a606423a5c05f07711d261c9872e8e830e4c39dc73b0db211fa39fc73f06660cdc436473f90ae0cd4458473d840a1f9a2d4c5a90e351cee2e78842870f12fc2648a20869b00d4010838706f60d3239cc40b0b060ed2399c31b06d11cc652884bb145d1c861c98db48e3f0e04225841a810f117404347078c1215d237cc0331dc1000600087b08da300043ce46c3806200cc12f80d91dc114b60ed852c8cbf035406b865e8d7b0cb44554697865e258a349c333065e24f2345c32f12891a161978946874f0e9c26a46818262122233fc50d0d0d19f60e480da810f15042fc80868cc318b437b465f84be00d4770465d8992132c4ea465b8992132c4eb4659889e16ca32bc71d0c2d195626184cd1389194e23885ee8ca31cbc38e464f8042085a322c44f0b81190e164827c8c7b18f41978333126d18f644c832d114d18ae19688a28c3b167450740d181a200da30dc3a70815181e1d7820f081518160d480da8b630ebc21d45af80021d2a14ac29505ad0ff60b183fd02bd16ae26384c90976274a2aac5551afe149c68845a58bfa22522c3c4c9097623822b4c323180d156e26384c9117d155623e8cbd0a4e3292207c443081d14b62838940838703940e1451b80ce244a289c299121d05be07e816e89ef0a2c33044ef81d2196a17bc03b0cb107ce0f982f68087010c43e44d58a1a383a267c3210e9112be0db85a4879b03ac32b409f80ca027a132c0f10799034e06f8652819f0224310808d168236c459f808b16663d4459884131696178c2ed84ae804f009c068825f004a033c6ea8e3d00da01ac0e7817901fa01c413280290c42034c77082af087e29e4037822d050618f41778523092e06740038e891d261a141aa4107836a041a060c569018112de0268942896b0c8449040058abe0012257c55f0aea1be2253c11907c1125638f86128917076c404448989a612ba243c6f10d1511e6018801d042d0bde17b823688cb07a411b44338b7a240430b44318bda0c52216ce0500f510660288eca800b001431543cf88aa))) (q (q (ReplayFast.packedGroup 6 0xa217cc2f913811ce60d681888433000410c850d0876069c0008219075f15641d7466789ca130454343af8a1a17cc13e869b059a0ebc042865f0062189c3108027064e05344e84219800217cc33382190de707543e386d5031a097431081150a360afe06b8a4b000d086600081a70cce086415f820d0be6139426086f304f20d0454346f39e9a106a15fc1a70002199c10c820d083604b610685f3068204b431382bf064e035c2268f1104b9086632f85470431199e28085070ccd106e20d82788d3709ec13e840b058a151c12f46798c1a22fa333c6d10cce195a33ac1a7000219d401a85590cbd19d60d380010ce90f061e089468ceb0ed400f820f0cbf09ec13e82c504bd193604281608b471fc43f6838d0fdd1086197895688270eb421d433d812a0cf21acc0bf01960b4215fc5f30c4e18847728a4b074210ea12ec6271e6206320e8c0b50841033e06c80ce834f015439f41a181aa38420b9c86b10c1033e06382d080ab00042f980550a0e076c3e3818d0322069c767870480ab0d5c00085b70be6015428586270c42097413082cb02e2388c13c820f041a001c1b68f5104be104c36181d1080a36c432f86451cd209fc19f8dd304aa05cc1ac851f088e033c75a81a11c8d097628581d3034f17cc31385e3004e069c2054055800217cc15f80550c4e09741658e231ded09760e981a7831a0644170864c80ab074c15f800104ba0b2c13c836d0e6a1434280831b0dea06240aa85770ab21b446be81a700a90976368825c8b2706dc1aa451b8366374a1a6c0310de50afe00085f3057e189c2f1840b03a6009e013818d0322024417081011d9e0174003833d86f600da192c325129a132c4ad43258992275a18fc41f0a8a0dec20542bf8da20afa16dc33710c50afe000817104bb140428680290c2e1c7436b851b049b0cc47584029942e00a45304219803e00d439c41bd904a0884500418581f2047a0b8c2cb04f901564cd89f28053299c4ef89f3080e293a000c001096e17cc28580090c4d000600080290aee05c428085070a1a061c0c2818300aa01641da8035043206f440a40558aee12dc20585eb0a8a151c10c805506d60dbc16380c102ce13944a0815f025e0d5210cc2cb063e09da02ac41f096e097402a835f0b8222ac15380d7038b0c6c1aa405586da16fc060831b00aa058425c81c5049a223a0e2c86d0c221c7436b851b06620b6a0d3c66710da185202ac3570292015436881c5043233e46438d451a1e069c6594219864a25120e2ccf118f234ec6838cad034f08fc33c40558da2348468e893d195233bc02a8d2c82e315dc1ab84b7011e16dc2f986270bc6009c193821f08161d1c003835f06c2095410a8e93034e062c0bc813b032a073c07e833d0a4a071433a867b1c4a1a840b8851d043209840508277057e1a54413894e843308642d1433d8bb617940aa82eb0982376c25941a78e8e001c70582e11b6602b412e85a28053000425b85f30052141c0ed87c70ab20c9c74d81a684a3164c12840298ab23d6400084b70be615dc014818702fe189c193823b0c42176c2f2817906360554494846505d6073c11684c1067a248425881bb02e500a62bb8001096e069c286818500520b2c1b6834d0e6a0c6c1aa80d70b6a1b82333c6d70a360cbc3d788d70c5f23041c688c88a3725944ba89530cce255a1a6c2a70dc1069e7ac805706ae16dc2f986270c42096c193823b034e01243ab821104c202b4165834d04aa001c15782810c5e0d841ba822d03163a4c70582bf01ee146c34d47579e320b8601a80310c42374c70580d701f73b94003402980ae0b82000c0fb005200043ab46858d0a18ae199862a8eaf142c2f987570815000601480fb0e7e083402b850b011e0004253cd91094d276e6408d5b048235024b9c6210f8d24c609889410e5622be151823491570a9c2da472d86320c8a249c5f307790be64c9833b12610b8605781bd81de1cb207dc1bd0e7d015607d8054837b00a42bb85f3015a0b8417c85070f8e178c310840b083e09d40de441b84be0a842e0434f8a020d3a1dec62114dd0d3e23a8177069e21f420e434f8a0225cc222841b02ee07ba170c0290aee12dc2f9854508160b8417c87c7064e141c019832303aa14e42ed87030292382c6ea831901aa247a17cc9b705f106f60de85c085f317cc17c83bd015a0d3a17cc0ad0a020d3a170c5450052102c13a80ad0aee17cc2f382e10c4e14043228a4a85c300d401982e10bda0e242e085e70f8e17842f680ad096e06f4227890708a614040c38185030616d406a82a71156248417c89b7196233dc6408d5b1a82342c4e28492915712e41a7c68511560d3c45740298aee00a2126c9311326299c4f9824d149d276630584570bdd103e2c9840e8f5f235c79a88e48e271c4c63787af1a31275e266894890ff2334197895a90d7031406183528e5b1cb42e04029896e00a402c89d701de02bc21782d1052e002c286870a8ca7183432942db90d6223c445887710fe222442c82db010d275e01485f313ae1d1c1bd842f102a031c772838488af0b7422b49d793ae1702431c32f10c5275e01485f313ad06f60de862693af016439680af0a1a276406c80d706a6275a4e1c9c30645276602c872d015e14342da82a713af001c31349c382520582396c0c5018e16d2389c7131385) (ReplayFast.packedGroup 6 0x5c0b085f1004604c4036c58711b1008e089800508fa008c26488930bfa17cc473876d11d1008e25c85f1000a17d42ad80170216058401181670226043c10e83e700da23843fe8a9b025604bc12185f106462d9c5f481110b562d0a10ec5f30be2087426488ef0ffa080c42a421d8be606f63fa88e70406213a087c0050226042c25c801702c217cc0de810f05e506f625c86250be204c42c3853911b1043e25c86250a7212e4085801702c2059c089810f08fa008c2f88323021618942f985f50322251c3d280a1014e20dc0de803d152229ec34783ba821f17c400285f50ab6042c25c801702ce0c8c1ab811308fa058431289df007a06442f985f5128e1e94053883709560f441dd821c800b044c23e84b90216005c0b081670c4a17cc2f885f5021e0ca4191802306ae06444a38837139200141ce87a50142029c0de84ab043a0de41dd421d8be62e246188b5f152209d410b819b17c207a40b68241175906f603684b90be617442eb84ad043a2e245af8a91184a3d6413a821701ca2f241b68be103d20fb41408695175a06f461a421d86ae17cc2fa83bb076600d41f3821705ea0d7c10e8276873b17cc1794005897205844a388370362040c3128191004617c40b3832300da17cc2ea85d10bae00141b685ab073a12b428b8dbf0d82396414d87070b11145e28b8dd2873b12ac1ce45ab8c4a17442eb85ab1ba6145c208844b095900160fe85f106460d7c002839d0dea09da1cec5f313f607ee3da87a3110100161af81fd106e06c4081802300da17542ec85f10bea12ac10e827706aa12bc062827f054e07ec0028059102a00dc1ce86d0800b2d7c5d68c351522309407283ed047e0012194c10b0972005c0b3831b02c204c408985f1065218fe2648565866626b2194c10b0972005c0b3831b02c204c419443db9c6a20b2194c625097214e44d442f594f62d3433a8b84837b090400241138972042c00b816102ce06f417a81130bea0cbc48241138bea04c408942f58bea232c0988890837b17d446b81bd0be217d434b42f384262e4a0dec2d90972042c00b8161037a046c2fe86130e361aac17a82f306720ba40b381610c4a17442eb8337065212b449443298be2059c174832306da086c0b0802300da06e419483bf0bea1c143ed822110e90efe2f985f10b110ca62ea85d10aea115414d86c0837b290c25c810b002e0584036811b02ce17cc2f885f5077e190c4a2812f02620c8c01189fb140e27fc46689150bfa0b640de83db06520bcc19c836d0b5619520deca01037a14f42b282f50c7e1bf24a2c5f513f627d2321c4b90216005c0b081670c4a12ac3218929906e24a2321c5f51196044e18d8942808f0cbc4ac4017802e11f402383ff1851011e0858625096e064200bcb67002e1ecc58f804701f2190c3318e010225005e5b38b930f6e17cc028821703d607841098a5f002d1ede2f98051042e07ac10984b7068209e200bc3ff002e1ece0a28c02802f12e42e885f50bae12cc3d987b7185230ec58f804906e603e400b894494bf0fe413284b704f1290e25c89c8944f17cc2fa89ff104a08144664a1d87de30a2501c1e304530a0c11449fb96ce149c62b49f7885e0eea4efc3f5152106160d1818493af23644d4c333135106ae2e885d7035e06ac25849c98c4a14e24cdc5d10bae04bc25881af02c126062e885d700da01c425946c18c4a1b020eec62503ba14e24a7c49d09363102491c60b06311cbe38383d70b2114262ce85b8870b17d41c243e38e5e18521d6c509075a0f8a1d7c3af006d218e306813109651bae2fa86210dd51a762fd85111b7103ee07d837b000d1a0e49184cb0f5513e622a886284131a0c75c84f90d3a08224a6c50b07c1251e312818a800b111c0024945893a190a49ec0df00f922fe2848408840f20f43fe82070fc922ae100820311dd01e601f807890fb00fc03d4863854e16ca430c60f0b211fbe1428dec8fdb06646614079848601e21e4c377087e0f223e8c03b00f50c2618482ff06cd1eee3e88d74853b07c414e82328f5f03c414b82d68183030440c840a8f430dec43e4799889214a23bac06500ce0bd23b7c2a504711d9e15585bc82cb04c40b2462981ce1dd403e447188e212ca2b1c53f0b9e18a42b1854e8ebf07d411b46e3887e0ddc1e3411f833a047a021c0430dc6027a3abc6d70d9119d60cc86748e8f039c03e442d81ca027c01e842c8033111c0f18018813312e404c87098a161c22379c50b02321e8234dc75f065e1e6233ac0e503823abc03d4495892a16ea2b1c56303fa092413b46678f76102a332c573089d197605689808ca713f43b3463780ca18da006c065001900662af86650031190e0cb81848b570b2416180da894f1bc42a944578cba27242668a02883f09f413d82c304bd106e05086428827023c04a8438875f115c329435382520c52068c0cb01a1069e2f585dd062501560ed86d4805306ec1a94001800200a428584130aee0152096c46708d6374a02ac0550b56069c000812d0d360834014876f041e142c2534219883e001a096c1a70052000428583a30be6156413d827d0c4e209c3658621083e002a014c577000200a4286843b034e00041d780298002069c014827d04f207ac20d4029834e00042f9867500521a6c3798341034e00042f9812d0ccd00a610c85010a0e)) (q (ReplayFast.packedGroup 6 0x9840908b23168e02ce059848e82432c7c0cc802500e617c41658c0300de05840bf832305d202743128121038619dc7268123024f14e40874121833202740f282cb0be2300c19182e904c2149408781230cc639fc27b8b42823b0ba409d82ff15b22b8c5758adf01ca0a2c113410980de0b2c2f88c0306460ba40128271013a01cc312810b02c20bfc08485390a2504265b58bd517720394144822680df0754037410381160612037cc030be20b2c0a0815b029a0c8c174802504e202740378afb15c62b44087817d15aa123c0b78669065637f457582fb05a62b7a059c6631cfe13da037cc030be20b2c0a0815b06460ba40128271013a00fc031851317aa2c8c04581e501f202cc08e866309e60dc42f985f5014e02b41dd8c2d06e60dd461f871f189500960128108808712740024025813a07f413d80250c4a17cc2f885f507ce16fc2c6855d158e316c0818bb500de15c40f8829d18760ba41f583ed1852314c1d98423086e0cf402e8af718060bfc0ad8b1f00862d9a081c0df047e3ddc7018a4681ff017c1dd409d82062e4c137822b0be617d4130809d0652017c1f383bb08462b1c06f8136813b04845c9826f020618942f985f10b6e0f9c2c685bf0aba03fc5638bd10876316c1f5828d013a30ea090c10302132b1c13082f6816f01642f985f5016d040e13a8b9281ff0f9c10e8c28816f0dec4fb409d8e3e311c1ba8425081d02363fb832f100d01b62f982cd03b22afc0478726804b17cc23c8b93004a300c0a68265016e17d42f9809d003a00cc1dc8625004a17c41658c0302aa053429c83e706460ba407f826501ee01b443e810f0c823834046409d84ca0b2c2f88c0306460ba4012814d020203fc05b806d013a2cec58a848f0ade191c50e887c816f03945b3409d859617c4601832305d200940aa814d01fe099407b862500da0fbc43e86411c1a14e4087808d82422c7a036cc03004a00ae0aa8c52804b0b1401880250bb2175c09381090366174416585f104ca01cc0d4815f06460c6411a81b500da18942fa85350ae216bc1628031004a17642eb8127021206cc2e882cb0be2099403981a902be0c8c18c857f0469009603680250286040c4a340258be611e45c98265007e03dc03682c5004a00ac0ec80b7006600740188b1f0ab61904706843d07ee30ec04e8c57089a15fc6238235011a0ddc48c8bb4887b10f403185f30be217d41dc8c290b7e163462d855d0da630ec22584510ae2311c62b8bb5034a0a44220455b84ca00cc00e85f30be217d443e8f7707ce2ed41dc858d0ae2145e61484ad87d630ea05bc0e516ce056c601406d80da314a059c2e9016e02cc0d18227183e0bec5dc412b8be215a2036c26500e6009401585d10bae12e4256899b025601b40ec44ad84ca0b1416584b9004a00ac3128261095a14e4298890908a2300c0a08af7000a30ec24e8b1e895b01cc2f885f509820f9c25685f308f217642eb8517021205045c0851315d1145e0be82f715522ac4289c10f000912b625c85f308f217c4256810f13862e02132c01d059a2a6c04282650802300c2f984790c4a05440ab81450496131e6298361895a043c582849d1719043e2f885f5021e0d8425d84c311a90d8608785f106c2289a087c5f30be2043c51384bf14a2081441d410f8be617c42fa84bb0986043a256c00515ed00662e885d7096617cc5c08bf9181e301c5878bfd174a0dcc24e855f003223741028a288957127424c8b2487ab2c6461f8af1129e00121cec5f106462a221b0c4bf11d50ca62f985f504f608ac3a542f3904e206413d422b806a00843a6421d8c4a17cc2fa83b300be10dc1bd83b880271a8c0068013078d02fe28f80cd01b5014e02980848127032c05f808f01260b5c13c41d188b612fc24041ab811e024433740cd8c4203340648095012207420c2c28b0c6d05ae3bf821082cf13ec20e412f8f56210a086c1d302321e92069c62507b902667a180d2802f005c46a406d8962114425940478be617c42c840238126023c13c8742802f0e4c4634005802e00146014017804612e42f885d7130202643e440058456005c00284b9021617442eb804700da06ac25983d502cd01b6002804706ca008c2fa806d1286008c0368005008e0d942f8863f00460014023836513ad01b62f885f500d9011e01185f10bea011c0b5806d80da232a023c22b002e12e42e885d7008e043408fc3d50965043600281d3000a04342f88565004613244eb410d8bea074c4a1404782d600140ab822b025e005c2fa8a9b007a0bd403d86411c1a047c1fa810d008d047e097803d05ea01ec3208e0d0d9e04bc00b8023000a30ec58f86e301f2027408f8c4718ae2d0c2788da2821b00142f8847d021a2c54090818505d20874609416b800a055c54d85f10be608ac25c80170bae174425983d70b1216dc2e0812f007a0bd403d86411c1a05ac1748113163d05ae00285f106461dbc1ab836105e605aa17ac0e717d10bce3208e0d030a2c7a0b5cbdd1752039c120816b05063d54160422b804600142fa85f10ab6074c26341678c4a03cc35a8166843b0d8419141678ba217642f8851306ca37a4396412f800a074c1f385f1004617d44db411381f20482088c1e3047e08aa087ca0d040a20a2011c1d50009005e00281411805001625c86250a72001408984b90216) (ReplayFast.packedGroup 6 0x13cc23288af027e08443e28199104e02ec04186bb013a027c2448185038e055c18985e70ce209e20e3c4db19aa1eec1ae8cca830b07a4457846501761ccc67289c1098626ba09fc19903d213cc11a80d901aa032c45784650176020c35d83ff00a2027c0fe821b00d604fc09c8145061a0c1c18481290262085c36380370b0a160c23989bf0a46071c4e083c1030a184438d86dd135e08ac22d8463134108ae4d884a0838f14944e28555033a20ac0e38a16833307a4279823501b2035406588af08ca02ec04186bb07fe014404f81fd043601ac27b82170b0a155c2c18199027e05141868307061204a40988473006e26fc29186cd137227140ce822b105620b425f883a845729840e3c3c104550666279846503d208d413f82e9115e02ec1cd8cd509f2337c0748199038e19ec008834489f30d7466f439b99b6055c664404988fa01241cd44f783d213cc22788af104e02ec04e814b0272054466c8cc500d213dc6748cd519a2337c22380e9011606643f744f799ae0d7466944f380a2131a26dcce50a4e3322105c5fb041511d67a8827888e718842f7847508e600da263c1e91c55121e25f84c910590f7e36681670a45067e02b8216833b27e452e8a370976284a084c109033a065c0d18cea821304240ca819f198d04263f68cc080fb01f41ef803d193102761fc81090ae200d404e80c50469112e39785888873111c36941898872062221ec1890322140428d4439949206c21d6c3ad0bd21c620f8c4db03e1058e19181628863183425982a383ea0a8c1e6442f81be1a420bec5eb02f9105e2f085d90bce17b409b4105820a0482207c8db065e25aa1f7c5fd12390fae4b7832f11c1094e3048252869f00c41a743e381be1f421efc03b1279077626f81dc8783183c1e041b1836237e21a7c01d069d0f66282824a85bb0b742a44237846e08d4174827f0c6d0f3e2828538879b177c21843c787fe13521ddc39309920f8a1d2c4db0e510e66328861686f3142c6e24377859607140b8437188ce1bca1b0c4d90e110d1e1c987210cc2153219dc5050a6901661d983b900b23692194ca6514d21674533420989fe105c1d08438808b08f40f1826d01c6011410442ff8c1212ca17dc583000105f61898315054605f2169c32f10d10a16197885c8417130c10541c584263d9410b402988aa0a9c14281bb031a00a434d84f90122071445342bd865e202a15ac8fd065e2642147c951065e22f2014c2a700510a162808507079d05b60cb816c83f30a140fc881c851b22ec145c8b3072622d20fcc1f9050a0e3440b4285851e07e2140c31b1e1509c612186be84cb016c02b818e84bf0e0c1cc425389a60d1a128c6f10d4a24bc2a7422b8c260ad434642278c26263412342238726153210ec4870ea907de23783d9096507d62ef85ed062507c61d288be83b312fc39041c3837614820d7c2a7121506b621787bc82c303a40b041a983661ce20c2c4c30992267a0b7c28102dd047614e8f3904f50446088803f023905f60fa823482df098c15e409d810a210404e4161850e39c2038c37900e105360cd8440824b04946d586e2828f09043a34143851a0942006c00d078d04de0fb825e80f3039c03c413588a602f2090c1b702690476701807c82130fe42b8884107bd02ce0cc82850c6901c61fa822280db249c4dd833b130500964478883099221da00cc025003202cc53b8109029a056c0a08a6d153e29c4002849d09362a54551807100d904260128a89016700642f882cb01660c8c5ab810902b204aa084c2cb0be202cc191801916ae04fc587810915d201ac002849d09362ff4605806d835e01b2059c10900d600642e885d9023a055c0ae814515b22dac58080b3000a127424d831916c22dbc0dd806c823b00645ab811d02b2301a08ec10915d200645ab806b000a04fc00c8b570ba217645878313093a126c0d68bfd181601b6228806c80872e5c5828b8d00862b72084c01902a2052c5ab4019859617c400c82e902070c8c6014019804a2a6c00c810902060b3435c804d1ea209ea084c051013d040e60180251536054457b8019037e314c059c151059617c419182ff000a125c31285f10bea14e42608081013e0fe41b0406f88a601ba04fc5f304a501be3328573006a02f200cc06f003204e40a28ae9037e00641658139028e27240a282c5180e06fc312851317023c840c8406f804a2a6a00cc02515360064601815100dd027601083de80df09845638af70dca2c7a00cc06f0b7e09d413880250ba217641658315073a12dc1e684010d9602741f3801880df09c42df8275004a2a6c365806f013b013452f406f837e18942f985d50ba217c42ba858d049601bc54d8401098d01be0a88155080500962f882cb013a00941388c0306460ba404f82fb00de03942df8bb5044e0a241488bd880df01bc5b3409f80de2d9c60180b302922c7c60180b302aa2bdc0cb80e5013a04242ec85d1059617c460183230166052418c82e9007e17cc07c809f0ade191c03d83e70b1a16fc2b88c1b18b630ec2238102821300941388bd0816700941388bd1004a01cc2f882cb180601bc04e82710646042408e816102fe0ba413081e502422d6c58080b31655048601285f10596300c037809d04e20c8c084811d183602740f2802500e617c41658c0300de05840bf832305d2)))) (q (q (ReplayFast.packedGroup 6 0x9f404b8901085510be29284cd1071026604c842e8a4b236426288b88a470fec27244bb8a0a2162132c97b12c612ec4b740ed84ca03b21ecc9770a0a25e202bc05707b114564ae895f12c21414482414b8296257a282c7650b521502281c731141913fe22e896689ef0a8c41d8831097620a2158c2b10929042627b8108867b0cf425f84c912d102be4e880af0186374a27cca150c3a284227bc4f7141a0e341c889ee89ef0e3c1c889e089eb294c52244f394c2293c2888a3a89e317842f6879689b321b430940fb8c46188400380fb09b106560ca819702f2395c0e744dd8a8e102a26dcd29190608fc6a144d98876292a251cd65094631fa26bc59d1465131e06c8e98801f196c00789ca886b1bc437f8843086a16520eac11903a912860bb8036870f370c1c341d783ae199a24ec5c90905126e2dc852b0a5216f43cc828703363862247c4bf0249075e10781d6891315ec4604487929213144ac44758ab21352239c8cb116a0f1446844158c1e0bea1d3c35300010e9620a88cb098623321b0c75110c1058627a816083ab07542838191014e1e941b084d91276022a1c3c50703aa046426c83a50316022c41b83b10f9e19321a7c38b0216022a182c3a7000103f606280fd1ccd09c61208386829725fc092895481570e2c055413f81aa052a082c4c9027d00ce019834e804f188c013404f860a0412026c27d06b609ea00ec01d0c461884026804f13a10116141804481d300fc13840b381d202ca088c23f0221119609687088157399c2cc865c80bb02ac02e843a801f183c007446391a60cbc4b043358f5a0cd2142c28510960cc444c4285866e0a12227c4d70f1d112646d83331355111e4d9833311cd10c626e893f065e22b2212c2990fbd10660dd880487b309d43e541df83be0f6220bc7f509921fc220ac4c9097e2362204c5fb0bfa246a1f7c7cd07910e1e141862886570cac26487d885730e1c15c43df941e132452b424d849a1ea21ddc9250992245a1c4c389113e0cc442843af872626721cdc0270c4d0e26197833710c9053e0a7815506d50dce02b805b032106960d28190858b0e8c162435d81aa030c16a42bd857a1fea151c48705450b162a183b10589003e266800e86a70eac3a8411f89a6047a1a2c8a9065a226a19ec9590986256a195ca09098627f2189c1df04950c3644483311315072e0e5836a861313642814307860e0cbc19b87d6860f1fa419887d486030cbc3ff42cd8186244a162c5f502ea071a15cc92b13fd0a8e41184c310490a7e29081b50839067e13b819f04f1068600c81a0852b0074053843c851b23c413fc32f1305091e16f8352846f0d2c06d422b9cfa1c5440281bb091507ee056850d031907ce6508d69084a358a077c0ef05ad07a60d98808820f142c1b0811909b2075429981070315075e34d81f2839b1a6c23941af8d3606ba0e3c69b13b106f634d86c6817f1a6c05f41a78d361b020d2c69b0cf9068e34d833c83331a6c34a41858d3636fa06dc69b01b500de34d803682eb1a6c6c8414b8d36035c0e6413f87260eec2e185c50dee1532092c7490c29044e3a486568213273449689dc80931a6c05680c5058a0b3428687a5031e01244d184150cbe00c44e740fd81e60a5207cc4c30d3903de11e8a7e8197077c26f8778818b02b413e40b1853e105a04ec59f0b71022e285840881131324425406b83f606f2024c0910c09004e14688cf071a2312007ca5d0cb62812006c419001a0d0425b8474801b01440f4800d04fe38ac48f400d80a207a4715809d027e01ac02481510116052c1ff83e703d202ec232844f05d235bc6ac8d650892069424f800d024602c4074866b1c9a345c7b180c4801b004c007800c80d701240a881e900a201ac263844f1add01ae02881e91c56022c024815108ca04fc08d809d03d208d421882a301b2035406582e9115e209c05d814b07fe0f9c028806b14e614dc29184e709e204246ac80891a0233f467d8ced093a111c1b980e900190226032808901fa123c331866b1c9a38947b1817501ee111c06281611a2d03de6a9832b1ae503160328447093a1abc0b08d1080d7054408d81a702960ba41f3806b071200dc07b810102120f7c29081991b0e04946c5408b82a601260f484f3046a031435d804901f213cc02881e9042e01cc2c2858303fa086c0c24049811607a4279844f08ca014410b854b05d222bc09f83ff07ce02746c4849d022601246c041138226048c0d18cb480930dcc3318515009232fa07cc1e909e611940288235018a032c09f811b013e01ac0eb860d038d022e0f484f3046a032c232813f0236014404f806b0116183407c81c789661dec2f285ed038d03e627981e90cda08d2045c22b03d213cc0288217017604fc0fe821b00e602742c2858301f20ca404583c1048e263430840f9889e363a045c8af104e36146ba8447034632ec6af8d5701f2022c11b82b9056e2042123c247109108ae0f484f308ca22bc05d8732844f17ec1f741f39b220f820e3c679075d06660cc849d0936361a0cccd85093e36320c2c3290782061415a82270b3a211a0c2c227011904fe2798465030a0c0409f8cda830b04fc0cc852503d213cc11a80d901aa032c23280830d760274028809f00d6085c2ab8185038e07cc239851e838f149406c80d5086214820c2c1e900a2) (q (ReplayFast.packedGroup 6 0x2352017c01b005e0ee4209412f804a1a1205fc4c90d261af412440a187ee15d2035c6f91ba50186709836a804b0284012810d03a601846e1802480c301ac01280a10d6e1bac6cd8007023205e40d6806080d7028428680250232062c0f48227025a11941f084b9071604bc16c402984060c1a012c1d3014236ec0508025015a14340c6802903661bd440287a68053028401280ad00d600a4307854b029612e419580bf06ce0b0c08e844b0cb2268a05fc0ad0a1a06343d2813b02fa0b241618d9b0ed612cc25881b508a202fa0a5c0ad04c216441e383e702960bac04b8d9882fb1e9c06281eb0dd9052e1fd84d4812f2a7c17b8aca80d702b4286818d05961c1437a87a6804b00a416c860f029601ac38e8097004901ae2a586f100d61d520a5c53f0e7a1cda054c117015100a601481df014100a60ed80a1079e0cec25c80290296185c38e86f1066e133c3aa8866805302b438280290dc1052e0ed80a1079e12e42d286110e3a1bc419d87530a1a23ec115843510861c0c2cd838b036a17040c286b28143041c0fe80a10972052c0be81cf1b2e370c11341cf8b86184c38e8251069e129a0bec17d020e07f411d853f039d052e08381fd0b4a365c29f88fa8143041c0fe80a10c2e1c74378855302960e2c2a583608297041c0fe854b0c2e1c740f287370b860cbc37887550295082e01a864e83cb041c0fe86170e3a1bc40d8c75511f505f62a580a102f906be39286310e4618ec38e86390852126a09fc1b5027d02862a580a1020e0a0423c86ef05961bac77b81b1098e146c37081af06f102860f2829305963bdc083854b0f06141c0ed837306ee028437081990915073e0e789f083cb079410542938a960a06109810684932274264889883bf152c0ef8860830b11340c2423b9b2e1cdc2fe83ba84430e4c241420b91da235c08288c8834b1ad40d241d5831a0644080851a836302840bc4107820e002c0d881d504fe274c102832f1e0225f4105821f9b8625c20eac1b1020e07940ea41cf94b6041450841b18362002c0e7824c836307540838421065e06c44b241e588420cbc4be810512c90756083800b04fd073e22781d4838f1d544aa4107801623c4464810711da041446b81d306f2370c0b488e309d61bac472410780162324478810711ae06c61c98535073105f630780cb0b21030619b80b18662228a04bc613066e1692044c3930aa501ae03580890992105c19b87da811301ac10182050111023e153836c811b0cbc24384bf138d003e2f986210e9e119c32982dd0589002e342800b0af6003a029c31b1c85003e0058353001e002c065817d049a0234155849300a6023c1c5832b0782184438e87230dae18ec04b408f8636102c06085dd0a8e091c20f808f0a81025e0d88f351b6a287a029c31b0be6134c306813101c2014c019408d801e071c126817d0636002c065809704ee09240588f5112820ffc1fd83c1011a1c4c151408d8c22276c38e87f90dfe023440982bc838f0a0400741b189f216ec231417d8b06002a04bc22104ed014e2f485e302f900ce1ff840a8017025c007860f0002002c12682c90dd2014c019831b0232074c1bc81b102bd00ce37483a3076217cc31080330e9e119c2a081c70b1d05e6285870e8287001c1af83268017183c0008097001e0ba42f9824d05921ba402988731b66002c1de8f0102860cbc4b2897512fa255c20389528287235c46488ed11ca101c460400b84c217cc0ed87c712e6087c013835b035a08ec00382af001607947058293095e05e419f81cf062e050a16cc53711f5059e0b387a10889088626e849083ff148422a85c0812f025c7214161863639f2070c1d30636059204bc31b001f003c44a832f1219003e007808786022032007c5fd0856003c3428087012e05840ff841b063e184c38d86ab01c107fe1a9833705b6130c2668dc310dd058604b8685001e10ac2fe86110e361aac126841b063e03861788384812f1bac0074087870e003e20a842b0bfa17cc12684930d0a0c7c20d8097001e184c38d86ab05e21f1c1978324801f1054249809709721a1421582d90f1e003c2bd8087065e0382043c4c914b229040438a54812f105421580970816150c0b0832f0a2905862fe86110e3a10ac16c824d012e102c29d869f0a8617cc2f48493063e1a1420d871b0d560bc42ee875f0c1e105437483390f8e11741ec816113d214144f3416188c2117c22d845d0bfa0b64308871b0d561dd439286310e4618ec38e86d70c721a94110839508f60b9c0ff852b0b7a16e4294842903361e640b043d9947e141451e4221890a0b9468d8d2f0442134c50d40e18af6145204bc3390926093421585fd082a184438e86390d0a106c36283d901c215ec04b89e281c3183c2c780e109f20fec24a8c97048634da1ecc38b0c221c7436b8f3513d60e2c308871d0dae121431c860f05ca14942c783fb1a690ce62158493082a17f4308871d05b20ce41c5840b0a761a7c526845d14290ce62fe86110e3a1b5c1ec42f18bc6001c20583390d8a0bc41938eb31dfe09521ecca4d1e6a2852192c3250af60f6426485148a83151c0de80a7083d0cf6197833c8a6f0cdc433442b919217f420a824d11f623f4282842b0af623da29ac4b90f1d149e25c88008a4b15ec04b442b8c261c7431c8097812e0aac3c540978c1e) (ReplayFast.packedGroup 6 0x17cc1098b930bae007c1298f3d1b82034c1ac80cf0be617c42fa8207022600ac0d34047803e175c02383d70479007e2f985f1003e1622049c5f303d9007e00f84970be617442f885d70b1a10041fc84b30272051411a401f8be6006400f8213012e17c40498019004a17cc1c4401f812e007c00c85f30be2084c191839d1a7e2e0411f8334812f007c00c85d912821efc18d81728127081c5c9401f8032007c04984d3005b17cc2f8858c803f0a5c2e885d7017603c400f802d010a08e416881311b9e047c11b4093852e006411c80b10bb205943588716806f045c08a829700321ebc31285f30ba217c42fa85d704c2024c07781e5013e0bcc11880371806055409d853903ee09b479e809707a6100c54d80fb03460bdc07e8ab113f6043c1ed426d87ce011a0efc1d30e69038e071826d0575044e26581de817f18f405f8112820b2754218863d020a08ba089c63d0862044c1cc838b09aa08be15f82d283eb137c20141d78312057a06fc4b90c1e05441f280de839b09d4083408f8536023a0e4c3271dfe0722070c08109b1023615086450b69006e701822e801f15ec007801b011a03840dec04904990386007832f12ae003c040871d0d4a002c0fe832f003615ec2a1860b0dae075c173833301c215dc0de40e181021c7436b832f0e4a18c4391863b01c2179c4b285f303ea187c3c081cc83eb17cc3c281cd860a1f1c4be40e1866e0cbc4b2810b01021c74005832f0e4a18c4391863b0dae03843c08933060a074c18d897d0daa015c73e40e18be6187c1c6878710be11fc070820d039a13fa0ebc00f01021c74197801b0dae1734171848112c906f64b0896d0c3e0a3a00dc60f0af609340008543037a003c040832f0e4618ec00d81cf8ab2075a00dc01b0ece1e52058c31b0e7d003e2bd857711fa003c47188c111621ffc2628910801f02c41848543016206f430580810e4a18c4476842f039e23b421780810e4a18c42948543016206f410688ed0a1e1fac310874f001e13f42338411058a0f841a8831b02a6128c46041cf839e1fac29440b18162020438e86d711c6235c464861f091102c602480b110ad020616d8dc30101077e266887e81c3083c303800a81031a14098831b03be185c25c86130bf217dc30786d107be0f5c3ad868108e211b423781f5079a0f0c11881ef0102038216cc46f0702218a059c2d901650c1616c849a80070b64001430185b218d211ac301180d070e22a81c28443358c2ac8d2681a3034411a4175872608140ba85cb0b9a154433082208517162416e858a84d326ec1d789a6830b0a2c1c7818484cf099c134826d1781099e5bc826716f90c060028ae882230ba408842fb9eaa01fa178c32f04c90bae30d800a85bb138c0f8413f83b6141c0c6813f0a590156056805485b30b643b042db8116185a16cc32f0f350b4e452832d112d0afe1978333126908de1a48236853f3d9413e426f8596164211ec4d310c508ee02f8051080507c619081f08433088c2e4822084030814100887082eb08141c982e70d4e1aa42e782d2820305d408088da82eb08140ba41f18ee60f2a086c19906d9022e293808b0655037e19e80fa8117022c26189d48117022c09784b9021a23b451087c3066e21e406f8708821b133411e8353099a08f4045812f0d0a12e4515840911b6184c19b871d10f61b7c285870902320dc40e9810d08b228640c584ed13c905d6100887a81bf11ac23481e30431022e25c808b0636046428580df0e11022e08c823b0e7e12e404581f104de002c1d58583041a083c0ba423b847610ba0bac09302e9022e0458345065e0ccc49c408b8972130c2fd88ed066626d43b8808a84df111c26184488133090c04c4257863a0c9a10cc3ad001508462fe8426841317ec34142038ba6188c170821104ea09740d986211e5e085c02482be82cf13ec0b341c98c42008410c412d865e25f206fc1d3025a062a03ec0df10b601f20dec719001505ae1378754803700b400d816a832b160417d41778e7a20fc443820111e1052e3b688fa82031fcc101884c816713bc059869881fb0a7c28c40fb874a052a04cc26d013103ce25281e881af0e2c12b406b832a0852024c5f3015a01243d281fb0202366424981cb0a36035c07d4049837a02b428681c90b6213543cf8759074208240c78049041a078c0bb806b0d8603643d382d901e5012602480fc8413082416cc5810609082626a83a10a1a1d6408a81bd03c603f2035c06b041212820dec47505b214342f980ad03a61e940fd8101015206f41cd840a85b302544d142bd857a2622169c5510c5a12720b8c1db0a0e05c41b98376857b0cbc47a42a38ab20eca149c4e70a31081e149820684230dcc1084293852622ac3d88854852720f445588848043008400480c7896e02140638de301f509be0fe8106847b22dc197894a83c7083c1068036808b078c022823d045109261998205101d08ee1998996845713d451841ed84de084a0f4c56b120d030e06a80c305ad079606c8b1681e703cc16b417582ea0f920ebc1e50a1604640eb41e58a8e083420541df89a21e3a0e7c4670c4217d43ce81ec8397143412e412d944604b2052c0a501e904ce1a58133061d06b61a581ca830b0e44461417d88b612f43b4417982f2215419888a082f30cdc16940a983a602a20a5c8eb0b0e))) (q (q (ReplayFast.packedGroup 6 0xe400c8c53000614bc2e0802d00b2311c01a843f00f201bc5c940798be6082a037cb6700322fa417a8063002a00e42db824300f202cc3248c1b0d420664153816f014a09645e8402d96ce00645f480150be617d41bd80b70e9603d45c9819901d2306a001c5f50be6314c2118015003217c427284a917d22c7c0018c4706f602dc3a58ac701322e4a001c01917d200e42e084970be617d4312802f080a10fc21b802d0ada01bc5da8193000501be00a8455007216b405180da808f00645d4824117b9005600a8b1f008e05246014047808e314a00ac11b007200642e085f30ba217c42eb806f0f2e00542b5858c80df00e400c85c10be601bc109807d00fe17c41f5407f8be6103c2cd812f010200643918563146901f600c80390b8217cc037820b00fa315c24f8c3a80fb114c344406f808e00e400c85c10be601f403f80930ada209c037827702ee2e6424f8b8c80ff00642e0859b0c4a17c42fa807f013e028441482bd0bfe14f41a3881f108a10d437d8561093e315a050c5f5105601fc1e0809f091e006406087e7018a208204fc5f3107d01fe2f9857f1e7a20fc2f885f500fe20a40be884480ff17d44158209108d01f601c80190b8201f42b68093106501f62f88047003217cc2fa807d105e20c43f988230782049440d8337018a1f7203ec0190126209c13b8b930be60402023c6250ba2175c25c8531008e046c258807b172612e42e885d7008e046c25885f50c4a14c42f88039003213042bf85f30b82084c1058135080608ec02dc0ff015a0712023c625097214c401c80190b8217cc2f885f5163e315c0238af7000a125c24c84c1187615fc22980bd0a26082c5c940478276300a01fc4bf000900e602380190be617c41df855d0072016c01f8a8517822e8417a807d151d00fe2f8805b00720efc2ae8047003217cc01f8213033e078454d82f5176a08a403ece270c82028403f405b808e016c04b403980322fa401c804700b72a6c1208bb48073027c7ac81eb0db6017c02d80390be6084c1308a9b0c4a10ec2f985f5158e30a40fc83e700f9027e00c8be9007f2a6c0238bb5077e011c0498b93007e15745018e270c8209b40a340938126027c53d824116e9027e12180f6812700645428b7d047e2e82023c5f30be2162454d857104da024c04b8047013d02861f38590808f15b42f9873f06ae084c2ae8c5b18762e4c1438243007e011c32086490d9e1a841e480e3188e02dc563409f8ae215742b6809f1875024e54d8c3b0ada025c2ae85f30be216441f38093013f006417a8c5b087230a2049c019012609f405b8b93188e00fc1f78046812f00645f4409380be027a025c01904ce2aec5588263156d011e1218746803f007c548804b14f5006e4148393103d006600d85f30be200642c8401f808200fc5c4401b803e006c18d8c02803f024c10d801f055617cc2f885f5053a3ce404b8047014202c405d88d511c223ec07d845b0e76005c05f8e67040d02fe10e8244817717c419789928163006c31283128143011c2f985f114c5011e04b82ab0126086c00f85f5044e022c30887231e26091438e86d7003617cc0128047047215fc05088fd145a282c17281d081430aac00f82270f15025e049801b003e18942f885f5062613dc04b85f3004a20fa04bc5f5003e17cc2f888290ffa20f4418884508b60cdc3a087e5103e02b408e40938126006c2f9828b0033006410981771725024e601801b0c4a0c4c00d831b003e17cc2f885f501260fdc62980fb00e60cbc01282648127006c1af8097003e17542e885750b36024c05080b107ce100c0a7814916ce2a6c5da8c1b15ee2c7c176842c816317c42fa852318a502862bf801f055617cc2f885f5097201ec0ce807301ae100a049c6cb0802314c00f85f10bea175c07d80df05e101ce15c8502808f006c04b801f0c4a17cc2ea85d10be217d406a80d9058e0a5c14d828b01423c24629852101f627ec09640378c4a092a00dc01b012e011c39f829701de04740f282970c4a00dc0d2404780321cfa00dc07307ce17cc2f8804700320bf42c480ef0aba02c40498a9b0be2300c5da8bd1158e0c8c0f3828907c60ba400d40b1972601cc023801905ae077406e85f10be616242ae81e505fa0f9c00f85d50ba201ec05885b3014102c60958a9f02222ee2023c073012e011c1688f4f0ba217644358311063204ec0c440738e7e0a6c2e885d5012e18942f985f10bea00642c480a10a7202fc03940978d0a0d94601407b8be617c42fa80fb09ee043c10282b9145d01ce2f8868a805717cc2f8806d17e9007e04b813100e6025c015801f0ba2176418a835f124501ce04b8131003e15c404b802b0bae0bfc039807b01620c6c54440b18c4a17cc2f886cb080209bc25b820708760a0203dc01f0ae2025c01585d7063608f45c08341151101ce2ec802b012e02ec00f85710be617c42eb807300f60c6c11e815f170209bc7a4407b8bb200ac04b80bb00f602c205dc36506c61caa058c09700560c6c5ab407b812e00ac03d831b161d01ee072803f012e00ac17484970be617c40cb81230ade191c03d83e704de05da04bc02b012e00942f9828c812f17c41f4406d85f204bc036402b805617c408140478be20c8c2f9821302ee2e02015c02b0342030a015c5d900560a6414b87be8057011c00c81311806) (ReplayFast.packedGroup 6 0x9440fe8009005e00d2012c12f01021c7437881b103fa1bfc47d801b0a7e02ac421401b804a006a014c03d1e75009639f802501021c74378854b02ee1d5200dc8530e7e0094040871d066e1bc401481b0803300646e181048033141c00483dc802f0b7c498400983a61a12003c0150c42188c79d801b000e031413b81d300a60db41b784c70dea0f0c525818b02a21472003c00903a6188c003818b003600bc31085e30bb6179400a8151096e04e41b582dd0066005c20c87970056303200bc01b03a600bc05685e3096e00cc31180070316054416e815306f204e408580150c42176c2f281ad039a30244908225134a27cc27b817501f5001e00d81d3005e02b416582c30bc6179400a817f1cae006425b82dd0de600cc003831b17060ff400b8bfa800f0b8431085e30bb608cc76e80071b6219642ba828a8033395c0bf86210bb6179400c815f05de0c6c19081cd03921e5c279402f8c460134170818c8037188c0e9801b03a6188c310801506ae014c1b684c71bc207541e180ad04e6292c017821500d6095411682ef055e3a4c76a8067088226f2017c1d30c4618841b681d504e6005402984c707860dbc71883731e76176c2f280c7028a05443cb818b02d20b8476e8f01033e023c0ca857b18ba0ca430084eb09ae28e200dc2750406063200cc6211206050a00ac1db0a0e138418480cb003600640218109002a0c6c0b081ad039a00ba021c01b01960c2400c83b309c2010c2c8401b81961d4c283870b092604fc25b8008802f07f40838225002e081400d4043804605c425b825a8007000c0e540418006097a01fc0030acd00f600183bc8073000c1854037800604da01ac0031b3100be001825c805b000c1c1402b89e604bc115402380061f1a00fc0030c4d007600a801d003e1a140e981ab039d007e342801f0a16007400a81d302320dcc076834d092602ba00fc1bd0029007600a81bd0015000600a860f000100560978431002a009413f40198006141c0ed80551b3202b40fd805d05c2085c0264015804a23c2006c4a31e79001618e81f104ae00740ac871106d5000e00f802b002a12e40028003003218942f985d50ba217c42eb8c0302ae05442e0853907f21624259857500f60034021401f8f66000a00ac01f18a500160018c0302ba314c601800302ba05440a2800500560fe41ea85d70ba21e5c0ab86250a6600542f889fb09562892002c003180600142f9821300a21b6c0a88019053e051407586ef02ae003401585d10bb2066418c8022800b300c001815d0056000c1fc802d18a600140858c03000618940ab8145024e010a016cc03005e000c0ae802c805f00ac60180030ba2175c25c83f902ae05140a88037096601ec56e402b800612dc0018c0302a200ac31281908057300c0ab8002802b300c0018157002a1154015877700b100ae00a802b021600bc0118c030006020c0a284550ba217640cc8319054a036c0da89468047000c0418c03028a057400c85f102c6008c086402f80563cf40178c03000600642f985f102ba2fb42c684b70f6e15742b68acb172e01145dc402f898a0012015cc03000618942fa802b1e7a05740a88afb0a72044a015cc030006051400f8c03005e2bec2fa80030c4a17442eb83f90a7212cc195401f803e300a00acc0300060054015815d006a17d400185f30ba217c42eb814502a21e5c57d807b00e6171c1d24035800617d479e801f022600b60a88afa8057000c312810b032212dc601800302ba042c00a802b18a617d423e89fb10fd00ae2fa802b13f621fc016803f15dd00be0a88002805b0ffc001402b80060ffc616401f82ba000a00acc03000618940ae8532800700e400c85c1002a00b40dd82a706aa175c015801f047a000a016c035005600bc2ec85f1007a1efc016403d803200d45ee802f17520a0c54680e7008e000c1f380390b6e0d5c17d82c0806b00ac01785d90f7e00ac00f80190ba2175c01a836d06d2056c0a084b2805700f431285d70056005401c80190b821154001824b01f900f631285d7007a00ac20e8015007200642e08455017100ae04a80390032170400180150056070c0ee8198805700e400c85c10006007c017857f011a10142cd80150be600ac020805b0a5e100c1c580b7075209e40e2809300961f8438087e280b700dc001402b802a00e400c85c108aa00bc2e885d90be226540ff836d03720c64191802a80830104001801f007a175c0b381f48083005401c80190b82115400186250a3202e4125403d807a00e4001857f002a00642e08455049d00f654d803d008200bc049801904ee0c1a020c0190be617d402f820b00b6084a01ec02f003200f417a8097176a000c1f380390b6e090414181470c921a8431582c0807b00f4020803b15de05fc56040598c4a174c0488095019202d201ac5f30be201b2017c003007200642e0857f0566209c13b8b930be605da00fc01f153500b61918bf4803f000c1fa801f003200e415485c0803f000c01c83e70b6e17cc00f821304c200b40208c28805b025c1388bb4803f007c00183e7007216dc04b8bb5172609ac138400380723cf40018a9b005a000c79e8a9b07da30ea016c0190b8201c450e40039536000c00a8039003217040798c5280073cf400184ad0be617d41d98c2880073cf428b8c3b0be617d4312802f002a)) (q (ReplayFast.packedGroup 6 0x328401d816d000e336a005c009007a0dbc002834118fe009400e80630006015c6508d0906d60a6425a800b001a358c1a881f31ad2169c0f4809b06ea34fc6b7864b0522110c3198301029a10340c98d6d08a20eda005c003000a00f400c82a2800f04f40c440058012004401e8003000a001c1b58019096a004c053801f0052060c0c3815f036e0054005812900c1002e004804f003207c4006800b001d00566d983b506fe0df401c81208027002425a8011007a000c00280070032075c08a80130d0e060400a8873083d0056004836f000a00a4008803d000e0dac14c801903e200340078619001617b401b401384f60012008c00906de0014164803d06d607c40a98295010900161b5836f053200146eb8009007a0064001801107660dbc002836b084a004c25a800d1ac60d440fc81f30402349a008c00506d60dbc212801106de00141ae836b05320b54004803d000600646d98873004e0dac21e8985004600a425a82cd002e0052008c0090af200241b780050f8200f425a802c801f003400d87630029000e01a836f000a0d741b5829900050016004803d0022143433f80050b2e074c054800f06dd006e41a800c8023004400481d30e6a12d401e8581042600641d98d6303f20404693401183be00240e9859709c2160410981f10c32125c00c803d076615f400d8005035a1a1c00880210062091c00b802b001a358c02081f9009e00ba018c30310820104006402f892e0a4c12380170056057c00684db030e0d4428881f313d900ae25b8998804300240e9836f059e165c01e857d03e20e5c11b800d02a61d1200dc00903a60dbc2cb8299092e160400c803d076615f40f88355098e0e5c00684b702a606a2009c00905ba0084009862f0032235a009c0090642004c0178581180a15e401981f10972358c11089371aca00fc00d88df00561b5c79a801080571b24386802b048616f200dc0090642004c2bc84e10b0223b40198d63126e359401f806903e212e41ab8db500361b6436b803111e500fe019801908e500be004803f00321fc401987f303e212e42bc802f0fed004e0048321004200641d98d63004200640c28012807f008400c85a280070b5405180028043002401e8021000a19fa010c00903a60c841b780a90b2e00f4286867f001f002414c832103e200843888593001e057a01ac007006900f616e8008806712d40044019891a0022007c0090d0e131c20c8019001e3b9428e402d872e003200cc1b302f60182005c0090c0600b400c803e80130024197800a806318ec3738304805f36d43ab801b005d0046008801e802b00c46b440019006005400040319ada13a467a402f87e23cf2015c3f31e79009603a8f3c803b01dc79e401b878a3cf200cc4e708ed005e2738dd28023140479d400f8c423cea000c00102f1002e0008992801323fc000c001001200440058dc3001d004600080190012000430783a71e76002c000802513aa03e4015832f043d002e00e8001804a006c197897d0036021c00480250d0a002c000832f002e06541ab8991065e15ec3078f3d0da210cc6c982b7055a1c8c38d87250c761aac318809d0a5214ac0cd81c10cf619cc008830106860194108877c8037021c00480250d0a002c0008017032a0d5c47e88ed11ae132430b87230e4a18ec318875d112a17f42bd8f3d0d5a16e4219809d0a56168415b819b060226f200bc017032a1ee430987250c621c8c31d88fb06ae0cbc47c897d0f220c1200bc57b08ad0006000830d002e01240044001802e002c0048087009221b4000802f1116006c446402f805e0cc44c7402f90da006c1988990802f002c012868506ae002400080e10e4a18c4391863b002e0cbc4be8033099200f4017878d006100f63c9803c805f1c8c31d8509005e255201ec0e10e4a18c4391863b006200f418288f8807b14244c84031860a261a00bc01701c100be3e981ae8037006c25d400b8d0a0c6c005402b8102005e391863b005d002e0128009005612e4089808b1e7a15ec00b80310a020334236803d0092002c0f183d110c500c60048025005600c42d8800b041e00f2018c009004a00ac0898f3d0086022c25c80310a8a0e7c16c890e8087044c79e854705d6083401ec9d509920a12018c02b0116002401281131e7a15ec00b868501a207bc099851f026218342788314802f00c400b402b804a00ac34280810e4a18c44ea82b5007a0aac29581bf06dd00f63c480808067118c27c85b8805f23f447d850911ed00ae0ca8008804b093400a868480371674158401989fa1884385800980120a32000c5830001002600485e5070a0062004c12f0032046400d80190012020438e86f1129a0e2c421824911f5006e040871d0de2154c1c5801b00310026040871d0de20064004810703fa154c1c5801b929a06c40858250803304bc004854b01021c7437886d700360094015802f0432076404482e50032226a017c02b001208ba015c01b01021c7436b86f1005608641c982230112170c172814a80570024083800901021c74378802503fa071a012c0251e56009400480810e3a1bc42a58843065a09a2012cef301021c74378800902d5006e46b832f12c90026012812f01021c74378801b065e002401581fd0eaa263a015c50d015a063c00f82e10099002600d8025025e020438e80ad0216) (ReplayFast.packedGroup 1 0xd0a002419081d3000200241b78003000a015c01e834103e20d5c0058c7f1a12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28207 : (runProg 6 (evenMask 217) (s28207,get4 s28207 0) p28207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h63 h64 h76 h78 h84 h90 h93 h104 h116 h117 h118 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s28207 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5093 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z875,Z5769,Z875,Z875⟩,⟨(R u116 Z1864 116),(R Z6548 u28 28),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z182 76),Z5292,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u7 Z1132 7),Z5980,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6844 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3498⟩,⟨⟨(R u65 Z418 65),(R Z5418 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,Z6174,Z1376,Z1376⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z7388 u40 40) u104 104),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3805⟩,⟨⟨(R u78 Z685 78),(R Z5575 u93 93),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1698 65),(R Z6362 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2703 116),(R (R Z7811 u40 40) u104 104),(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R Z4373 u93 93)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z5796,Z926,Z926⟩,⟨(R Z1923 u117 117),Z6592,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u78 Z287 78),(R (R Z5338 u90 90) u93 93),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1171 71),Z6016,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2212,(R (R (R Z6996 u28 28) u40 40) u104 104),Z2212,Z2212⟩,Z3550⟩,⟨⟨(R Z517 u12 12),(R Z5484 u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u76 Z1439 76),(R (R Z6216 u40 40) u104 104),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2452 u127 127),Z7508,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3861⟩,⟨⟨(R u7 Z720 7),Z5609,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,Z6406,Z1744,Z1744⟩,Z2829,Z4434⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,Z5820,Z976,Z976⟩,⟨(R u7 Z1992 7),Z6642,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3351⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1207,Z6070,Z1207,Z1207⟩,⟨Z2247,Z7173,Z2247,Z2247⟩,Z3645⟩,⟨⟨(R u76 Z578 76),(R Z5516 u93 93),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1574,Z6272,Z1574,Z1574⟩,⟨(R u57 Z2518 57),(R Z7593 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4182 u84 84)⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R Z5652 u63 63) u127 127),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1767,Z6450,Z1767,Z1767⟩,(R (R (R Z2928 u104 104) u118 118) u128 128),Z4594⟩⟩,⟨⟨⟨Z88,(R Z5227 u93 93),Z88,Z88⟩,⟨Z1076,(R (R Z5852 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u57 Z2093 57),Z6708,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3422⟩,⟨⟨(R u7 Z336 7),(R Z5388 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6120,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u76 Z2287 76),(R (R Z7267 u40 40) u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3737⟩,⟨⟨(R u76 Z594 76),(R Z5548 u93 93),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1638,Z6322,Z1638,Z1638⟩,⟨(R Z2634 u52 52),(R Z7737 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩,⟨⟨Z811,Z5715,Z811,Z811⟩,⟨Z1815,Z6502,Z1815,Z1815⟩,(R u121 Z2957 121),(R Z5067 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z885,(R (R Z5773 u63 63) u127 127),Z885,Z885⟩,⟨Z1885,(R Z6556 u28 28),Z1885,Z1885⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5306 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5990 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,(R (R Z6858 u40 40) u104 104),Z2177,Z2177⟩,Z3505⟩,⟨⟨Z436,(R Z5426 u93 93),Z436,Z436⟩,⟨Z1384,Z6184,Z1384,Z1384⟩,⟨(R u126 Z2391 126),(R (R (R Z7448 u28 28) u40 40) u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3823⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5579 u93 93),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1706,Z6370,Z1706,Z1706⟩,⟨(R u116 (R Z2714 u84 84) 116),(R (R Z7826 u40 40) u104 104),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5155 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,Z5802,Z940,Z940⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z6610 u40 40) u104 104),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,Z3317⟩,⟨⟨(R u78 Z291 78),(R Z5343 u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1177,Z6030,Z1177,Z1177⟩,⟨Z2222,Z7091,Z2222,Z2222⟩,Z3569⟩,⟨⟨(R u76 Z522 76),(R Z5499 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u30 Z1455 30),Z6232,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z7528 u28 28),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3866⟩,⟨⟨(R u71 Z733 71),Z5618,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1751,Z6414,Z1751,Z1751⟩,(R Z2849 u63 63),(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R (R Z5831 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R (R Z6656 u40 40) u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3357⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,(R (R Z6084 u40 40) u104 104),Z1222,Z1222⟩,⟨Z2254,(R (R Z7197 u40 40) u104 104),Z2254,Z2254⟩,Z3653⟩,⟨⟨(R u76 Z582 76),(R Z5522 u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1584,Z6284,Z1584,Z1584⟩,⟨(R u121 Z2548 121),(R (R Z7613 u40 40) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨(R u78 (R u76 Z785 76) 78),(R Z5668 u117 117),(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨Z1788,Z6462,Z1788,Z1788⟩,(R u57 Z2945 57),Z4614⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5233 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R (R Z5872 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u121 Z2117 121),(R (R Z6759 u40 40) u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3428⟩,⟨⟨(R u7 Z342 7),(R (R Z5399 u90 90) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,(R Z6130 u28 28),Z1341,Z1341⟩,⟨Z2310,(R (R Z7286 u40 40) u104 104),Z2310,Z2310⟩,Z3760⟩,⟨⟨Z599,(R Z5552 u93 93),Z599,Z599⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z6332 u40 40) u104 104),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2643 116),(R (R (R Z7754 u28 28) u40 40) u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4322⟩,⟨⟨(R u65 Z840 65),(R Z5728 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R (R Z6514 u40 40) u104 104),Z1820,Z1820⟩,(R u121 Z2961 121),(R (R (R Z5074 u84 84) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5785 u63 63) u117 117) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1895,(R Z6568 u28 28),Z1895,Z1895⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5317 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z5998,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2186,(R (R Z6874 u40 40) u104 104),Z2186,Z2186⟩,Z3519⟩,⟨⟨(R (R Z461 u12 12) u14 14),Z5459,(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1389,(R Z6196 u28 28),Z1389,Z1389⟩,⟨Z2402,(R (R Z7463 u40 40) u104 104),Z2402,Z2402⟩,Z3829⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R (R Z5585 u63 63) u93 93) u127 127),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1726,Z6380,Z1726,Z1726⟩,(R u116 (R Z2718 u84 84) 116),(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5163 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,(R (R Z5806 u63 63) u127 127),Z958,Z958⟩,⟨Z1959,Z6618,Z1959,Z1959⟩,Z3321⟩,⟨⟨(R u7 Z302 7),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1195,Z6046,Z1195,Z1195⟩,⟨Z2238,(R Z7133 u28 28),Z2238,Z2238⟩,Z3609⟩,⟨⟨(R u76 Z529 76),(R (R Z5508 u63 63) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6244,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2501 u104 104) u128 128),(R (R Z7547 u40 40) u104 104),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u71 Z742 71),(R (R Z5631 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,Z6424,Z1758,Z1758⟩,(R (R Z2873 u117 117) u127 127),(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5202 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,Z5841,Z1046,Z1046⟩,⟨(R u71 Z2021 71),Z6672,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3376⟩,⟨⟨(R u71 Z328 71),(R Z5377 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1229 u84 84),Z6102,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2275 76),(R (R Z7233 u40 40) u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3668⟩,⟨⟨(R u76 Z586 76),(R Z5529 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6300,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7654,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4278 u90 90)⟩,⟨⟨(R u78 (R u76 Z795 76) 78),Z5673,(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨Z1793,(R (R Z6474 u40 40) u104 104),Z1793,Z1793⟩,(R u121 Z2949 121),Z4666⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5262,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,Z5962,Z1105,Z1105⟩,⟨(R u121 Z2125 121),(R (R Z6801 u40 40) u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3446⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1363 u28 28),Z6142,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2336,Z7339,Z2336,Z2336⟩,Z3776⟩,⟨⟨(R Z621 u14 14),(R (R (R Z5558 u63 63) u93 93) u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1659,Z6340,Z1659,Z1659⟩,⟨(R u116 Z2649 116),(R Z7763 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4334⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6524,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5078 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5138 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5790,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1919,Z6580,Z1919,Z1919⟩,(R u116 Z3105 116)⟩,⟨⟨(R Z268 u14 14),(R (R Z5330 u90 90) u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1163 71),Z6008,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2194,(R (R Z6896 u40 40) u104 104),Z2194,Z2194⟩,Z3545⟩,⟨⟨(R u78 (R u76 Z479 76) 78),Z5473,(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨Z1393,Z6206,Z1393,Z1393⟩,⟨(R Z2448 u127 127),(R Z7491 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3854⟩,⟨⟨(R u7 Z713 7),Z5591,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,Z6390,Z1735,Z1735⟩,(R (R Z2744 u54 54) u61 61),(R (R (R Z4418 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨Z35,(R Z5172 u84 84),Z35,Z35⟩,⟨(R Z968 u84 84),(R (R Z5815 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1975 u118 118),Z6632,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3326⟩,⟨⟨(R u7 Z315 7),(R Z5356 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1202,Z6056,Z1202,Z1202⟩,⟨Z2242,(R (R Z7153 u40 40) u104 104),Z2242,Z2242⟩,Z3632⟩,⟨⟨(R u76 Z574 76),(R Z5512 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1553,Z6260,Z1553,Z1553⟩,⟨(R (R Z2506 u104 104) u128 128),Z7572,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,(R Z4158 u84 84)⟩,⟨⟨(R u71 Z749 71),(R (R Z5637 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1762,Z6434,Z1762,Z1762⟩,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z4562⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5221 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1072 u117 117),(R Z5847 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2083,(R (R Z6680 u40 40) u104 104),Z2083,Z2083⟩,Z3386⟩,⟨⟨(R u71 Z332 71),(R Z5383 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),Z6110,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2281 76),(R Z7250 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3712⟩,⟨⟨(R u76 Z590 76),(R Z5542 u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u30 Z1608 30),(R Z6312 u28 28),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u116 Z2602 116),(R (R (R Z7692 u28 28) u40 40) u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u78 Z799 78),Z5691,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1805,Z6490,Z1805,Z1805⟩,(R u121 Z2953 121),(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5278,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5972,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2136,Z6825,Z2136,Z2136⟩,Z3472⟩,⟨⟨(R u1 Z389 1),(R (R Z5412 u90 90) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1370,(R (R Z6152 u40 40) u104 104),Z1370,Z1370⟩,⟨Z2346,Z7366,Z2346,Z2346⟩,Z3784⟩,⟨⟨(R Z651 u93 93),(R (R Z5568 u93 93) u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1689 65),Z6354,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2694 116),(R (R Z7798 u40 40) u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4356 u117 117)⟩,⟨⟨(R u65 Z856 65),Z5758,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1854 116),(R Z6538 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u57 Z3020 57),(R (R (R Z5084 u84 84) u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z877,(R Z5770 u117 117),Z877,Z877⟩,⟨(R Z1866 u104 104),(R (R (R Z6550 u28 28) u40 40) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u76 Z185 76),(R (R Z5297 u63 63) u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u7 Z1135 7),Z5984,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6845 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3500⟩,⟨⟨(R u65 Z424 65),(R Z5420 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,Z6176,Z1378,Z1378⟩,⟨(R u126 Z2386 126),(R (R Z7406 u40 40) u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3806⟩,⟨⟨(R u78 Z687 78),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1700 65),(R Z6364 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2704 116),(R (R Z7818 u40 40) u104 104),(R u116 Z2704 116),(R u116 Z2704 116)⟩,(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z5148 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z928,Z5799,Z928,Z928⟩,⟨Z1924,Z6600,Z1924,Z1924⟩,(R u126 Z3198 126)⟩,⟨⟨(R u78 Z288 78),(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u71 Z1172 71),Z6018,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2216,(R (R Z7017 u40 40) u104 104),Z2216,Z2216⟩,Z3551⟩,⟨⟨(R Z518 u12 12),(R (R Z5487 u63 63) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6218,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2453 u127 127),(R Z7512 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3862⟩,⟨⟨(R u7 Z722 7),Z5610,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,Z6408,Z1746,Z1746⟩,Z2831,Z4444⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5187 u84 84) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,(R (R Z5822 u63 63) u127 127),Z982,Z982⟩,⟨(R u7 Z1993 7),Z6644,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3352⟩,⟨⟨(R u71 Z320 71),(R Z5363 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,Z6076,Z1210,Z1210⟩,⟨Z2248,Z7179,Z2248,Z2248⟩,Z3647⟩,⟨⟨(R u76 Z579 76),(R (R Z5517 u93 93) u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1577 u63 63),(R (R Z6274 u40 40) u104 104),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2535 121),(R Z7594 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4192 u90 90)⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z5661,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1770,Z6452,Z1770,Z1770⟩,(R u57 Z2939 57),Z4596⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5228 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R (R Z5862 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u57 Z2095 57),(R (R Z6726 u40 40) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3424⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5389 u63 63) u90 90) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 Z1294 30),Z6122,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u76 Z2288 76),(R (R Z7273 u40 40) u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3754⟩,⟨⟨(R u76 Z595 76),(R Z5549 u93 93),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1640,Z6324,Z1640,Z1640⟩,⟨(R Z2635 u52 52),(R (R (R Z7743 u28 28) u40 40) u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4313 u93 93)⟩,⟨⟨(R u1 Z814 1),(R (R Z5716 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1816,Z6504,Z1816,Z1816⟩,(R u121 Z2958 121),(R (R Z5069 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5112 u84 84) u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z887,Z5776,Z887,Z887⟩,⟨Z1888,(R Z6558 u28 28),Z1888,Z1888⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5992 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2180,(R (R Z6864 u40 40) u104 104),Z2180,Z2180⟩,Z3509⟩,⟨⟨Z440,(R (R Z5427 u93 93) u117 117),Z440,Z440⟩,⟨Z1386,Z6188,Z1386,Z1386⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z7449 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3824⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R (R Z5580 u63 63) u93 93) u127 127),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1712,Z6372,Z1712,Z1712⟩,⟨(R u116 (R Z2715 u84 84) 116),(R (R Z7834 u40 40) u104 104),(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,(R Z5803 u117 117),Z941,Z941⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z6612 u40 40) u104 104),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z3318⟩,⟨⟨Z292,(R Z5345 u90 90),Z292,Z292⟩,⟨Z1182,Z6036,Z1182,Z1182⟩,⟨Z2233,(R (R Z7102 u40 40) u104 104),Z2233,Z2233⟩,Z3572⟩,⟨⟨(R u76 Z523 76),(R (R Z5502 u63 63) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1461,Z6234,Z1461,Z1461⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7532,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3868⟩,⟨⟨(R u71 Z736 71),Z5619,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1752,Z6416,Z1752,Z1752⟩,(R Z2850 u63 63),Z4478⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5198 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1027,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1027,Z1027⟩,⟨(R u71 Z2016 71),Z6658,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3372⟩,⟨⟨(R u71 Z325 71),(R Z5373 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1223,Z6086,Z1223,Z1223⟩,⟨Z2256,Z7199,Z2256,Z2256⟩,Z3661⟩,⟨⟨(R u76 Z583 76),(R Z5523 u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1585,Z6292,Z1585,Z1585⟩,⟨Z2560,(R (R Z7623 u40 40) u104 104),Z2560,Z2560⟩,(R Z4266 u90 90)⟩,⟨⟨(R u78 Z787 78),Z5669,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1789,Z6464,Z1789,Z1789⟩,(R u57 Z2946 57),(R (R Z4646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u30 Z1087 30),Z5956,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2119 121),Z6786,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3430⟩,⟨⟨(R u71 Z361 71),(R Z5401 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1352,Z6134,Z1352,Z1352⟩,⟨(R (R Z2318 u46 46) u61 61),Z7298,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3762⟩,⟨⟨Z615,(R Z5553 u93 93),Z615,Z615⟩,⟨(R (R Z1655 u94 94) u128 128),Z6334,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2645 116),(R (R (R Z7759 u28 28) u40 40) u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4328⟩,⟨⟨(R u65 Z843 65),(R (R Z5731 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,(R (R Z6516 u40 40) u104 104),Z1822,Z1822⟩,(R u121 Z2962 121),(R (R Z5075 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5127 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5786,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1897,Z6570,Z1897,Z1897⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5320 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z6000,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2187,(R (R Z6875 u40 40) u104 104),Z2187,Z2187⟩,Z3521⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R Z5463 u63 63) u127 127),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1390,Z6200,Z1390,Z1390⟩,⟨Z2406,(R (R Z7469 u40 40) u104 104),Z2406,Z2406⟩,Z3830⟩,⟨⟨Z705,(R (R (R Z5586 u63 63) u93 93) u127 127),Z705,Z705⟩,⟨Z1729,(R (R Z6382 u40 40) u104 104),Z1729,Z1729⟩,Z2735,(R Z4409 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R (R Z5810 u63 63) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1968,Z6620,Z1968,Z1968⟩,Z3322⟩,⟨⟨(R u7 Z304 7),(R Z5352 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1197,Z6048,Z1197,Z1197⟩,⟨Z2239,Z7141,Z2239,Z2239⟩,Z3610⟩,⟨⟨Z538,(R Z5509 u93 93),Z538,Z538⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6248,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2503 u128 128),Z7553,(R Z2503 u128 128),(R Z2503 u128 128)⟩,(R Z4146 u84 84)⟩,⟨⟨(R u71 Z745 71),Z5632,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1759,Z6428,Z1759,Z1759⟩,(R (R Z2875 u117 117) u127 127),Z4553⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5204 u90 90) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1047,(R (R Z5842 u63 63) u127 127),Z1047,Z1047⟩,⟨(R u71 Z2022 71),(R (R Z6674 u40 40) u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3382⟩,⟨⟨(R u71 Z329 71),(R Z5379 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1230 u84 84),Z6104,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u76 Z2277 76),(R Z7238 u28 28),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3672⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6304,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7668 u40 40) u104 104),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z4284 u90 90)⟩,⟨⟨(R u78 (R u76 Z796 76) 78),Z5678,(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,⟨Z1794,(R (R Z6476 u40 40) u104 104),Z1794,Z1794⟩,(R u121 Z2950 121),(R (R (R Z4717 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨Z141,Z5270,Z141,Z141⟩,⟨Z1108,Z5964,Z1108,Z1108⟩,⟨(R u121 Z2126 121),(R Z6808 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3469⟩,⟨⟨(R u71 Z368 71),(R Z5409 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),Z6144,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2342,(R Z7353 u28 28),Z2342,Z2342⟩,Z3778⟩,⟨⟨(R Z623 u14 14),(R (R Z5562 u93 93) u117 117),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u1 Z1663 1),Z6348,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,(R (R Z7777 u40 40) u104 104),Z2658,Z2658⟩,Z4340⟩,⟨⟨(R u65 Z851 65),(R (R Z5752 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1844 u40 40) u52 52),Z6532,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5079 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5139 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,Z5791,Z917,Z917⟩,⟨(R Z1920 u117 117),(R (R Z6582 u40 40) u104 104),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u116 Z3106 116)⟩,⟨⟨(R Z269 u14 14),(R (R Z5331 u90 90) u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1165 71),(R (R Z6010 u40 40) u104 104),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,(R (R Z6941 u40 40) u104 104),Z2196,Z2196⟩,Z3546⟩,⟨⟨Z493,Z5475,Z493,Z493⟩,⟨(R u76 Z1426 76),Z6208,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2449,Z7493,Z2449,Z2449⟩,Z3858⟩,⟨⟨(R u7 Z714 7),Z5596,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1736,Z6392,Z1736,Z1736⟩,Z2825,(R (R (R Z4419 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5176 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,(R (R Z5816 u63 63) u127 127),Z969,Z969⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z6634 u40 40) u104 104),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,Z3335⟩,⟨⟨(R u7 Z316 7),(R Z5357 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1203,Z6058,Z1203,Z1203⟩,⟨Z2243,(R (R Z7163 u40 40) u104 104),Z2243,Z2243⟩,Z3633⟩,⟨⟨(R u76 Z575 76),(R Z5513 u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1554,Z6262,Z1554,Z1554⟩,⟨Z2507,Z7574,Z2507,Z2507⟩,(R Z4162 u84 84)⟩,⟨⟨(R u71 Z751 71),(R (R Z5642 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1763,Z6436,Z1763,Z1763⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4570⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5222 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2086 57),(R (R Z6686 u40 40) u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3388⟩,⟨⟨(R u71 Z333 71),(R Z5384 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),Z6112,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2283 76),(R (R (R Z7252 u28 28) u40 40) u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3713⟩,⟨⟨(R u76 Z591 76),(R Z5544 u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u30 Z1609 30),Z6314,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2611 u118 118),(R Z7693 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z4308 u90 90)⟩,⟨⟨(R u78 Z800 78),(R (R Z5692 u63 63) u127 127),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1808,Z6492,Z1808,Z1808⟩,(R u121 Z2954 121),(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5279,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5974,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2145,(R Z6829 u28 28),Z2145,Z2145⟩,Z3473⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,Z6154,Z1372,Z1372⟩,⟨(R u126 Z2377 126),(R (R Z7372 u40 40) u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3786⟩,⟨⟨(R u78 Z679 78),(R Z5570 u93 93),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1692 65),Z6356,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2695 116),(R (R Z7803 u40 40) u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z4362⟩,⟨⟨Z859,Z5759,Z859,Z859⟩,⟨(R u116 Z1858 116),(R Z6540 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u57 Z3021 57),(R (R Z5085 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5107 u84 84) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z879,Z5771,Z879,Z879⟩,⟨Z1871,(R (R (R Z6552 u28 28) u40 40) u104 104),Z1871,Z1871⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z190 u84 84),Z5301,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1137 7),Z5986,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6851 u40 40) u104 104),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3501⟩,⟨⟨(R u65 Z427 65),(R Z5421 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,Z6178,Z1379,Z1379⟩,⟨(R u126 Z2388 126),(R (R Z7418 u40 40) u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3820⟩,⟨⟨(R u78 Z693 78),(R (R Z5577 u93 93) u117 117),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1701 65),Z6366,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2706 116),(R (R Z7823 u40 40) u104 104),(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R Z4385 u93 93)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5150 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z930,Z5800,Z930,Z930⟩,⟨Z1931,Z6602,Z1931,Z1931⟩,(R u126 Z3205 126)⟩,⟨⟨Z289,(R Z5341 u90 90),Z289,Z289⟩,⟨(R u71 Z1174 71),Z6020,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2220,(R (R Z7077 u40 40) u104 104),Z2220,Z2220⟩,Z3564⟩,⟨⟨Z519,(R (R Z5493 u63 63) u127 127),Z519,Z519⟩,⟨(R u30 Z1449 30),Z6222,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2454,(R (R Z7517 u40 40) u104 104),Z2454,Z2454⟩,Z3863⟩,⟨⟨(R u7 Z723 7),Z5615,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,(R Z6410 u28 28),Z1749,Z1749⟩,Z2837,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5188 u84 84) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5827 u63 63) u127 127),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),Z6652,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3353⟩,⟨⟨(R u71 Z321 71),(R Z5367 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1212,Z6080,Z1212,Z1212⟩,⟨Z2250,(R Z7192 u28 28),Z2250,Z2250⟩,Z3649⟩,⟨⟨(R u76 Z580 76),(R Z5519 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1578 u63 63),(R (R Z6276 u40 40) u104 104),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2541 121),Z7601,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4200 u93 93)⟩,⟨⟨(R Z782 u14 14),Z5663,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1773,(R Z6456 u28 28),Z1773,Z1773⟩,(R u57 Z2940 57),Z4602⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5229 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1078 30),(R (R Z5868 u63 63) u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2112 121),(R (R Z6743 u40 40) u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3425⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u30 Z1305 30),Z6124,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2289,(R (R Z7283 u40 40) u104 104),Z2289,Z2289⟩,Z3756⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1649,Z6328,Z1649,Z1649⟩,⟨(R Z2637 u52 52),(R (R (R Z7749 u28 28) u40 40) u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4316 u93 93)⟩,⟨⟨(R u1 Z817 1),Z5719,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1817,Z6508,Z1817,Z1817⟩,(R u121 Z2959 121),(R Z5071 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,Z5777,Z897,Z897⟩,⟨Z1893,(R Z6560 u28 28),Z1893,Z1893⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5311 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z5994,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2183,Z6865,Z2183,Z2183⟩,Z3512⟩,⟨⟨Z450,(R (R (R Z5430 u63 63) u93 93) u127 127),Z450,Z450⟩,⟨Z1387,Z6192,Z1387,Z1387⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z7456 u40 40) u104 104),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3827⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z5581 u93 93) u117 117),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1723,Z6374,Z1723,Z1723⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z7843 u40 40) u104 104),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R Z4401 u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5158 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z942,Z5804,Z942,Z942⟩,⟨Z1955,Z6614,Z1955,Z1955⟩,Z3319⟩,⟨⟨(R u78 Z293 78),(R Z5346 u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1189,Z6040,Z1189,Z1189⟩,⟨Z2236,Z7114,Z2236,Z2236⟩,Z3579⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6236,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2481,Z7535,Z2481,Z2481⟩,Z3875⟩,⟨⟨(R u71 Z739 71),Z5623,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1755,Z6418,Z1755,Z1755⟩,Z2858,Z4486⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5199 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,(R (R Z5836 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z6660,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3373⟩,⟨⟨(R u71 Z326 71),(R Z5375 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1224,Z6092,Z1224,Z1224⟩,⟨Z2259,Z7208,Z2259,Z2259⟩,Z3663⟩,⟨⟨(R u76 Z584 76),(R Z5525 u93 93),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1600 u93 93),Z6294,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7643 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R Z4272 u90 90)⟩,⟨⟨(R u78 Z788 78),Z5670,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1790,Z6468,Z1790,Z1790⟩,(R u57 Z2947 57),(R (R Z4648 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5246 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,Z5958,Z1088,Z1088⟩,⟨(R u121 Z2121 121),(R (R Z6788 u40 40) u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3443⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,Z6136,Z1358,Z1358⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7302 u40 40) u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3763⟩,⟨⟨Z618,(R Z5556 u93 93),Z618,Z618⟩,⟨(R (R Z1656 u94 94) u128 128),Z6336,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2646 116),(R (R (R Z7760 u28 28) u40 40) u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4330⟩,⟨⟨(R u65 Z845 65),(R (R Z5737 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,Z6518,Z1827,Z1827⟩,(R u121 Z2963 121),(R (R Z5076 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5128 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),(R (R Z5787 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1899,Z6572,Z1899,Z1899⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),Z6002,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2188,(R (R Z6877 u40 40) u104 104),Z2188,Z2188⟩,Z3522⟩,⟨⟨(R u78 (R u76 Z467 76) 78),Z5466,(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨Z1391,Z6202,Z1391,Z1391⟩,⟨(R Z2427 u63 63),(R (R Z7474 u40 40) u104 104),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3833⟩,⟨⟨(R u7 Z707 7),Z5588,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1730,(R (R Z6384 u40 40) u104 104),Z1730,Z1730⟩,(R (R Z2740 u54 54) u61 61),(R Z4412 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5168 u84 84) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5813 u63 63) u117 117) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6626,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z3323⟩,⟨⟨(R u7 Z306 7),(R Z5353 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1200,Z6052,Z1200,Z1200⟩,⟨Z2240,Z7144,Z2240,Z2240⟩,Z3611⟩,⟨⟨Z545,(R Z5510 u93 93),Z545,Z545⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6252,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z7557 u40 40) u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,(R Z4150 u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z5634 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1760,(R (R Z6430 u40 40) u104 104),Z1760,Z1760⟩,(R (R Z2877 u117 117) u127 127),Z4554⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5206 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1049,Z5844,Z1049,Z1049⟩,⟨(R u71 Z2023 71),(R (R Z6676 u40 40) u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3384⟩,⟨⟨(R u71 Z330 71),(R Z5380 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1231 u84 84),Z6106,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u76 Z2278 76),(R (R Z7243 u40 40) u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3675⟩,⟨⟨(R u76 Z588 76),(R (R Z5538 u93 93) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6308,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u116 Z2589 116),Z7674,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4288 u90 90)⟩,⟨⟨(R u78 (R u76 Z797 76) 78),(R Z5689 u117 117),(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨Z1796,Z6478,Z1796,Z1796⟩,(R u121 Z2951 121),(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨Z157,Z5272,Z157,Z157⟩,⟨Z1114,Z5968,Z1114,Z1114⟩,⟨(R u121 Z2128 121),(R (R Z6813 u40 40) u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3470⟩,⟨⟨(R Z386 u104 104),(R Z5410 u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1365 u28 28),Z6148,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2344,(R (R (R Z7357 u28 28) u40 40) u104 104),Z2344,Z2344⟩,Z3780⟩,⟨⟨Z625,(R (R (R Z5565 u63 63) u93 93) u127 127),Z625,Z625⟩,⟨(R u1 Z1666 1),Z6350,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,(R (R Z7787 u40 40) u104 104),Z2665,Z2665⟩,Z4342⟩,⟨⟨(R u65 Z853 65),Z5754,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1847 116),(R Z6534 u28 28),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5081 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5142 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z919,(R Z5792 u117 117),Z919,Z919⟩,⟨(R Z1921 u117 117),(R (R Z6584 u40 40) u104 104),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u116 Z3117 116)⟩,⟨⟨Z270,(R (R Z5333 u90 90) u93 93),Z270,Z270⟩,⟨(R u71 Z1167 71),(R (R Z6012 u40 40) u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,(R (R Z6954 u40 40) u104 104),Z2198,Z2198⟩,Z3547⟩,⟨⟨(R Z514 u12 12),(R (R Z5480 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1427,Z6212,Z1427,Z1427⟩,⟨(R Z2450 u127 127),Z7497,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3859⟩,⟨⟨(R u7 Z716 7),(R (R Z5607 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1739,Z6400,Z1739,Z1739⟩,Z2826,Z4422⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5181 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,Z5818,Z971,Z971⟩,⟨Z1977,(R (R Z6636 u40 40) u104 104),Z1977,Z1977⟩,Z3337⟩,⟨⟨(R u7 Z317 7),(R Z5360 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1205,Z6060,Z1205,Z1205⟩,⟨Z2244,(R (R Z7164 u40 40) u104 104),Z2244,Z2244⟩,Z3642⟩,⟨⟨(R u76 Z576 76),(R Z5514 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1558,Z6264,Z1558,Z1558⟩,⟨(R u57 Z2509 57),(R Z7578 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4171 u84 84)⟩,⟨⟨Z754,(R (R (R Z5649 u63 63) u117 117) u127 127),Z754,Z754⟩,⟨Z1764,Z6440,Z1764,Z1764⟩,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z4582⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5225 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5850,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),(R (R Z6688 u40 40) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3412⟩,⟨⟨Z334,(R Z5385 u90 90),Z334,Z334⟩,⟨(R u121 Z1276 121),Z6114,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2284 76),(R Z7254 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3716⟩,⟨⟨(R u76 Z592 76),(R Z5546 u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1614,Z6316,Z1614,Z1614⟩,⟨Z2613,(R (R Z7713 u40 40) u104 104),Z2613,Z2613⟩,(R (R (R Z4309 u63 63) u90 90) u127 127)⟩,⟨⟨(R u76 Z802 76),Z5696,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1813,Z6498,Z1813,Z1813⟩,(R u121 Z2955 121),(R Z5064 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z5288 u117 117),Z164,Z164⟩,⟨(R (R Z1128 u94 94) u118 118),Z5976,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2151,(R (R Z6834 u40 40) u104 104),Z2151,Z2151⟩,Z3488⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5416 u63 63) u90 90) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,Z6168,Z1373,Z1373⟩,⟨(R u126 Z2380 126),(R (R Z7378 u40 40) u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3792⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1694 65),Z6358,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2697 116),(R (R Z7808 u40 40) u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R (R Z4365 u63 63) u127 127)⟩,⟨⟨Z864,(R (R Z5760 u63 63) u127 127),Z864,Z864⟩,⟨Z1859,(R Z6542 u28 28),Z1859,Z1859⟩,(R u57 Z3022 57),(R (R Z5086 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5110 u84 84) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,Z5772,Z882,Z882⟩,⟨Z1879,(R Z6554 u28 28),Z1879,Z1879⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5302 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z5988,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2173,Z6852,Z2173,Z2173⟩,Z3503⟩,⟨⟨(R u65 Z431 65),(R Z5423 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,Z6180,Z1381,Z1381⟩,⟨(R u126 (R u78 Z2390 78) 126),Z7430,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3821⟩,⟨⟨(R u78 Z696 78),(R Z5578 u93 93),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1704 65),Z6368,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2709 116),(R (R Z7824 u40 40) u104 104),(R u116 Z2709 116),(R u116 Z2709 116)⟩,(R Z4388 u93 93)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5151 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,(R (R Z5801 u63 63) u127 127),Z938,Z938⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6608,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩,⟨⟨(R u78 Z290 78),(R Z5342 u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1175 71),Z6028,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2221,(R (R Z7090 u40 40) u104 104),Z2221,Z2221⟩,Z3568⟩,⟨⟨(R u76 Z520 76),(R (R Z5498 u63 63) u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u30 Z1450 30),Z6224,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2461,(R (R (R Z7526 u28 28) u40 40) u104 104),Z2461,Z2461⟩,Z3864⟩,⟨⟨(R u7 Z725 7),(R (R Z5616 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,(R Z6412 u28 28),Z1750,Z1750⟩,Z2848,Z4464⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5828 u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),(R (R Z6654 u40 40) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3355⟩,⟨⟨(R u71 Z322 71),(R Z5371 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1217,(R (R Z6082 u40 40) u104 104),Z1217,Z1217⟩,⟨Z2253,Z7193,Z2253,Z2253⟩,Z3651⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1579 u63 63),Z6278,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2542 121),(R (R Z7607 u40 40) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4221⟩,⟨⟨(R Z783 u12 12),Z5665,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1787,Z6460,Z1787,Z1787⟩,(R u57 Z2941 57),Z4603⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5231 u93 93) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1079,Z1079⟩,⟨(R u121 Z2115 121),Z6757,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3427⟩,⟨⟨(R u7 Z340 7),(R Z5397 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6128,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2295,(R (R Z7284 u40 40) u104 104),Z2295,Z2295⟩,Z3759⟩,⟨⟨(R u76 Z598 76),(R Z5551 u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1653 u94 94),(R (R Z6330 u40 40) u104 104),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u116 Z2642 116),(R Z7751 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4319⟩,⟨⟨(R u1 Z823 1),Z5727,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,Z6512,Z1818,Z1818⟩,(R u121 Z2960 121),(R (R (R Z5072 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5123 u84 84) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z909,(R (R Z5782 u63 63) u127 127),Z909,Z909⟩,⟨Z1894,(R Z6566 u28 28),Z1894,Z1894⟩,Z3071⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5312 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z5996,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2185,(R (R Z6869 u40 40) u104 104),Z2185,Z2185⟩,Z3517⟩,⟨⟨Z460,(R (R Z5442 u63 63) u127 127),Z460,Z460⟩,⟨Z1388,(R Z6194 u28 28),Z1388,Z1388⟩,⟨Z2401,Z7457,Z2401,Z2401⟩,Z3828⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1724,Z6376,Z1724,Z1724⟩,⟨(R u116 (R Z2717 u84 84) 116),(R (R Z7845 u40 40) u104 104),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5159 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,Z5805,Z943,Z943⟩,⟨Z1957,Z6616,Z1957,Z1957⟩,Z3320⟩,⟨⟨Z296,(R Z5350 u90 90),Z296,Z296⟩,⟨Z1193,Z6044,Z1193,Z1193⟩,⟨Z2237,(R (R (R Z7132 u28 28) u40 40) u104 104),Z2237,Z2237⟩,Z3608⟩,⟨⟨(R u76 Z526 76),(R (R Z5507 u63 63) u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6240,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2487,Z7542,Z2487,Z2487⟩,Z3881⟩,⟨⟨(R u71 Z740 71),(R (R Z5624 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,Z6420,Z1757,Z1757⟩,(R (R Z2872 u117 117) u127 127),Z4494⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5201 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,(R (R Z5837 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u71 Z2019 71),Z6664,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3375⟩,⟨⟨(R u71 Z327 71),(R Z5376 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1228,Z6100,Z1228,Z1228⟩,⟨(R u76 Z2272 76),Z7232,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3666⟩,⟨⟨(R u76 Z585 76),(R Z5527 u93 93),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6296,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7648 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R Z4276 u90 90)⟩,⟨⟨(R u76 Z790 76),(R (R Z5671 u63 63) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1791,Z6472,Z1791,Z1791⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4654⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5249,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,Z5960,Z1103,Z1103⟩,⟨(R u121 Z2123 121),(R Z6796 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3445⟩,⟨⟨(R u71 Z363 71),(R Z5406 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1359,Z6138,Z1359,Z1359⟩,⟨Z2334,Z7316,Z2334,Z2334⟩,Z3775⟩,⟨⟨(R Z620 u14 14),(R Z5557 u93 93),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6338,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2647 116),(R (R (R Z7762 u28 28) u40 40) u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4332⟩,⟨⟨(R u65 Z847 65),Z5741,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,Z6520,Z1833,Z1833⟩,(R u121 Z2964 121),(R (R Z5077 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5132 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5788 u63 63) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1902,Z6576,Z1902,Z1902⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z247,(R (R Z5329 u90 90) u93 93),Z247,Z247⟩,⟨(R u71 Z1161 71),Z6004,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,Z6880,Z2189,Z2189⟩,Z3524⟩,⟨⟨(R u78 (R u76 Z477 76) 78),(R (R Z5472 u63 63) u127 127),(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨Z1392,Z6204,Z1392,Z1392⟩,⟨Z2438,(R (R Z7479 u40 40) u104 104),Z2438,Z2438⟩,Z3835⟩,⟨⟨(R u7 Z710 7),Z5589,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1734,Z6386,Z1734,Z1734⟩,(R (R Z2741 u54 54) u61 61),(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),Z5814,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6628,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3324⟩,⟨⟨(R u7 Z314 7),(R Z5354 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1201,Z6054,Z1201,Z1201⟩,⟨Z2241,(R (R Z7147 u40 40) u104 104),Z2241,Z2241⟩,Z3613⟩,⟨⟨(R u76 Z573 76),(R Z5511 u93 93),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z6256 u28 28),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2505 u104 104) u128 128),Z7563,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,(R Z4154 u84 84)⟩,⟨⟨(R u71 Z748 71),Z5636,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1761,(R (R Z6432 u40 40) u104 104),Z1761,Z1761⟩,Z2878,Z4555⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1070 u93 93),(R (R Z5846 u63 63) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2024 u104 104),(R (R Z6678 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3385⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1233 u84 84),Z6108,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2279,(R Z7248 u28 28),Z2279,Z2279⟩,Z3708⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1606,(R Z6310 u28 28),Z1606,Z1606⟩,⟨(R u116 Z2590 116),(R (R Z7678 u40 40) u104 104),(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R Z4295 u90 90)⟩,⟨⟨(R u78 Z798 78),Z5690,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1799,Z6484,Z1799,Z1799⟩,(R u121 Z2952 121),(R (R Z5059 u84 84) u93 93)⟩⟩,⟨⟨⟨Z160,(R (R Z5276 u63 63) u127 127),Z160,Z160⟩,⟨(R (R Z1124 u94 94) u118 118),Z5970,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2131,(R (R Z6824 u40 40) u104 104),Z2131,Z2131⟩,Z3471⟩,⟨⟨Z387,(R (R (R Z5411 u63 63) u90 90) u127 127),Z387,Z387⟩,⟨Z1369,(R (R Z6150 u40 40) u104 104),Z1369,Z1369⟩,⟨Z2345,(R Z7358 u28 28),Z2345,Z2345⟩,Z3782⟩,⟨⟨(R u78 Z632 78),(R Z5567 u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u1 Z1672 1),Z6352,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2693 116),(R (R Z7788 u40 40) u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z4344⟩,⟨⟨(R u65 Z854 65),Z5755,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1852 116),(R Z6536 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z3018,(R (R Z5083 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5146 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R (R Z5795 u63 63) u127 127),Z922,Z922⟩,⟨(R Z1922 u117 117),Z6586,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R Z3120 u128 128)⟩,⟨⟨(R Z271 u14 14),(R (R Z5334 u90 90) u93 93),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u71 Z1169 71),Z6014,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,(R (R Z6966 u40 40) u104 104),Z2207,Z2207⟩,Z3548⟩,⟨⟨(R Z515 u12 12),Z5483,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u76 Z1430 76),(R (R Z6214 u40 40) u104 104),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2451 u127 127),Z7505,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3860⟩,⟨⟨(R u7 Z719 7),Z5608,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1741,Z6404,Z1741,Z1741⟩,Z2828,Z4432⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,(R Z5819 u117 117),Z973,Z973⟩,⟨(R u7 Z1990 7),Z6638,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3339⟩,⟨⟨(R u71 Z318 71),(R Z5361 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1206,Z6068,Z1206,Z1206⟩,⟨Z2245,(R (R Z7166 u40 40) u104 104),Z2245,Z2245⟩,Z3644⟩,⟨⟨(R u76 Z577 76),(R Z5515 u93 93),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1564,Z6268,Z1564,Z1564⟩,⟨(R u57 Z2512 57),(R (R (R Z7592 u28 28) u40 40) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4174 u84 84) u117 117)⟩,⟨⟨Z758,(R (R Z5651 u63 63) u127 127),Z758,Z758⟩,⟨Z1765,Z6448,Z1765,Z1765⟩,(R u116 Z2911 116),Z4590⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5226 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5851 u63 63) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2091 57),Z6700,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3413⟩,⟨⟨(R u7 Z335 7),(R Z5387 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z6118,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2286 76),(R (R Z7260 u40 40) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3735⟩,⟨⟨(R u76 Z593 76),(R (R Z5547 u93 93) u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1637,Z6318,Z1637,Z1637⟩,⟨Z2632,(R (R Z7723 u40 40) u104 104),Z2632,Z2632⟩,(R (R (R Z4310 u63 63) u90 90) u127 127)⟩,⟨⟨(R u76 Z803 76),(R (R Z5707 u63 63) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1814,Z6500,Z1814,Z1814⟩,(R u121 Z2956 121),(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5291 u63 63) u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1129,Z5978,Z1129,Z1129⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R (R Z6843 u28 28) u40 40) u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3489⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,Z6172,Z1375,Z1375⟩,⟨(R u126 Z2382 126),Z7384,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3803⟩,⟨⟨(R u78 Z683 78),(R (R Z5573 u93 93) u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1695 65),Z6360,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2698 116),(R (R Z7809 u40 40) u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩,(R Z4372 u93 93)⟩,⟨⟨Z866,Z5768,Z866,Z866⟩,⟨(R u116 Z1860 116),(R Z6544 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z3032 57),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28207 ok28207)
