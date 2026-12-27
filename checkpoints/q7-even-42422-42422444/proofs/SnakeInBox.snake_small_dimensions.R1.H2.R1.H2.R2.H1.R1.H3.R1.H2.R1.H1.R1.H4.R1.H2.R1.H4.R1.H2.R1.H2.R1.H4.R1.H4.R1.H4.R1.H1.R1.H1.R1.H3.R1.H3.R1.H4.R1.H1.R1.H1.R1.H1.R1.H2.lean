import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s38010 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211601) (lf 6493992586751244533782) (lf 155653)) (node (lf 88521223381137) (lf 9150566928849641881624) (lf 88521223381137) (lf 88521223381137)) (node (lf 14161584323) (lf 1116992771602710582) (lf 14161584323) (lf 14161584323)) (node (lf 1035953273856082082) (lf 1130525562193559572) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 221195) (lf 83571944030232) (lf 7453367399271520305184) (lf 221195)) (node (lf 11208532105) (lf 8855301932278463594524) (lf 11208532105) (lf 11208532105)) (node (lf 14027399305) (lf 136355548954736) (lf 14027399305) (lf 14027399305)) (node (lf 131957436235950) (lf 16845717546) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1543675923) (lf 868359) (lf 7674737344151785357360) (lf 1543675923)) (node (lf 62126769446959) (lf 126455380754476) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353743) (lf 1008923970718318668) (lf 132506252353743) (lf 132506252353743)) (node (lf 2105593) (lf 7453205256490795139080) (lf 2105593) (lf 2105593))) (node (node (lf 10268893321) (lf 136348770959466) (lf 10268893321) (lf 10268893321)) (node (lf 1499317) (lf 8855446060660679245876) (lf 1499317) (lf 1499317)) (node (lf 122610245066907) (lf 1080983764853407834) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293467) (lf 7453250294686092181516) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597575) (lf 3457381) (lf 107762206408726) (lf 1597575)) (node (lf 11208532131) (lf 1116976278525526040) (lf 11208532131) (lf 11208532131)) (node (lf 125907571876035) (lf 125357748158536) (lf 125907571876035) (lf 125907571876035)) (node (lf 65428391780391) (lf 1130493676758532122) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 95118293049477) (lf 819749699509993516) (lf 7453232293481722200100) (lf 95118293049477)) (node (lf 94569476931722) (lf 1116978477548535836) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535388921925) (lf 963875880487796800) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057660081) (lf 1130512371275055172) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15944596496403) (lf 1116998269764829248) (lf 114361960628286) (lf 15944596496403)) (node (lf 11879686289) (lf 9150566939844758159404) (lf 11879686289) (lf 11879686289)) (node (lf 14430134467) (lf 123152416637004) (lf 14430134467) (lf 14430134467)) (node (lf 17248952513) (lf 7305703361494888349704) (lf 17248952513) (lf 17248952513))) (node (node (lf 120407060603027) (lf 8486276976612030644248) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685058221) (lf 12214681654) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701915) (lf 1080990362862747750) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260715) (lf 130851279847436) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 7674566195271317061658) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 7084369465202851627036) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56630687948871) (lf 123159664394326) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365720617126) (lf 1130507970812559392) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1187975) (lf 981883684142137396) (lf 7453340380972290916390) (lf 1187975)) (node (lf 103915460010125) (lf 8412724189696705167388) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731147) (lf 1080969471202246720) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 16846143582) (lf 2023635) (lf 2023635))) (node (node (lf 47830433718291) (lf 7114162187) (lf 122059750096976) (lf 47830433718291)) (node (lf 12282388627) (lf 123157382692916) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248573974) (lf 8265123247394833252438) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3547567) (lf 111059801817096) (lf 3547567) (lf 3547567))) (node (node (lf 103914654638221) (lf 10201415704) (lf 103914654638221) (lf 103914654638221)) (node (lf 12886466742) (lf 981884780365316150) (lf 12886466742) (lf 12886466742)) (node (lf 1008928926708973774) (lf 1130512367248523272) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3473719) (lf 6493992585651732906004) (lf 3473719) (lf 3473719)))) (node (node (node (lf 581639) (lf 3383707) (lf 111061009776666) (lf 581639)) (node (lf 8412526040113556504708) (lf 119857237147676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 15033253984) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574823) (lf 1130496976098770982) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5435957257) (lf 12886040640) (lf 7453340383171314171946) (lf 5435957257)) (node (lf 4228243495) (lf 1080949680932519964) (lf 4228243495) (lf 4228243495)) (node (lf 44535523156041) (lf 8855419050058031251528) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523800631) (lf 7674512142180183867400) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143619768341) (lf 1026940568519524363) (lf 18143619768341) (lf 18143619768341)) (node (lf 65424633159703) (lf 963869282075770932) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101255833) (lf 117656200757334) (lf 15101255833) (lf 15101255833)) (node (lf 3293455) (lf 7674521151578461880332) (lf 3293455) (lf 3293455))) (node (node (lf 6375858207) (lf 900803496814116888) (lf 6375858207) (lf 6375858207)) (node (lf 12953559217) (lf 8855419040162426601526) (lf 12953559217) (lf 12953559217)) (node (lf 15101206689) (lf 1130514566540247052) (lf 15101206689) (lf 15101206689)) (node (lf 3227973) (lf 7674755343157132083220) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3424599) (lf 8191102048734865047574) (lf 286739)) (node (lf 123708011454617) (lf 1008889886529028120) (lf 123708011454617) (lf 123708011454617)) (node (lf 15235342531) (lf 119859653066816) (lf 15235342531) (lf 15235342531)) (node (lf 1603336999258325028) (lf 1130493676490096662) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1269899) (lf 1080947482513244184) (lf 7453376406470775062560) (lf 1269899)) (node (lf 11879620745) (lf 8265042150715703230492) (lf 11879620745) (lf 11879620745)) (node (lf 58829979623499) (lf 9150485886046581620800) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407076245678) (lf 1130514568956166192) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5570224147) (lf 16107044875) (lf 114361021104176) (lf 5570224147)) (node (lf 62126769446929) (lf 11543756844) (lf 62126769446929) (lf 62126769446929)) (node (lf 1008921229322158224) (lf 1080981565829988428) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056381) (lf 6272631650169745866760) (lf 2056381) (lf 2056381))) (node (node (lf 10268876937) (lf 7084252369413516525592) (lf 10268876937) (lf 10268876937)) (node (lf 1499289) (lf 1035926878798266420) (lf 1499289) (lf 1499289)) (node (lf 1126021967331803290) (lf 1026943867457142880) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244321) (lf 7453340366678639755276) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335443) (lf 3457383) (lf 108861718052886) (lf 1335443)) (node (lf 11476983971) (lf 94568469331996) (lf 11476983971) (lf 11476983971)) (node (lf 125907571875973) (lf 136352864600136) (lf 125907571875973) (lf 125907571875973)) (node (lf 13208400242012121219110) (lf 1130507970409906202) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 774704907479523466) (lf 94567328743468) (lf 7453340379872779288612) (lf 774704907479523466)) (node (lf 26941055131661) (lf 8412679153700431380508) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 9150566950839874437184) (lf 42336231399437) (lf 42336231399437)) (node (lf 1085498367919390896) (lf 1130514570432561222) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10182728842672787832836) (lf 1008916276754251848) (lf 111063828348996) (lf 10182728842672787832836)) (node (lf 12953460881) (lf 1080958476085968940) (lf 12953460881) (lf 12953460881)) (node (lf 1728709) (lf 1035953265466703948) (lf 1728709) (lf 1728709)) (node (lf 3187075) (lf 7305766411889671651336) (lf 3187075) (lf 3187075))) (node (node (lf 119857170497674) (lf 810731504266543128) (lf 119857170497674) (lf 119857170497674)) (node (lf 1564735) (lf 864791189114060854) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 1117024657439916144) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211569) (lf 82473304375316) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 7453250302382673575962) (lf 11074084997)) (node (lf 99517413499043) (lf 8043600157037493141532) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768159698950) (lf 131955757547606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098538) (lf 1130525562998865952) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695883) (lf 98965107228724) (lf 7674737338654227218470) (lf 1695883)) (node (lf 8707655931444491223180) (lf 9150593952646429409308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448523) (lf 1008916274136842312) (lf 14027448523) (lf 14027448523)) (node (lf 2056371) (lf 5682227753418909384712) (lf 2056371) (lf 2056371))) (node (node (lf 47832446984211) (lf 9060728908) (lf 47832446984211) (lf 47832446984211)) (node (lf 169328347856916) (lf 131953475846196) (lf 169328347856916) (lf 169328347856916)) (node (lf 16577650887) (lf 9150566962934502342742) (lf 16577650887) (lf 16577650887)) (node (lf 3227913) (lf 122054918258696) (lf 3227913) (lf 3227913))) (node (node (lf 846764701413228684) (lf 7379562404179991855128) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1581121) (lf 100062672289846) (lf 1581121) (lf 1581121)) (node (lf 122610177982670) (lf 16845438984) (lf 122610177982670) (lf 122610177982670)) (node (lf 3277119) (lf 6494019607249497178132) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1630343) (lf 3539327) (lf 8191102054232423186464) (lf 1630343)) (node (lf 10846928735012479320070) (lf 10469851164) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1477224663142154308) (lf 126459138850916) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 69826438324327) (lf 1130514568285077542) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9731940489) (lf 622603) (lf 7453376411968333201450) (lf 9731940489)) (node (lf 11879702695) (lf 810742496027377708) (lf 11879702695) (lf 11879702695)) (node (lf 62127843434569) (lf 1008916276150272072) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130791) (lf 7231799291609604079624) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261025489527685140) (lf 119855827992666) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11437512780695877238806) (lf 98963160662068) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843353) (lf 8486511200076538052698) (lf 1843353) (lf 1843353)) (node (lf 3227925) (lf 7453178237092054122508) (lf 3227925) (lf 3227925))) (node (node (lf 53328528793625) (lf 1035911484024651800) (lf 53328528793625) (lf 53328528793625)) (node (lf 17248559265) (lf 1008906380545622070) (lf 17248559265) (lf 17248559265)) (node (lf 1859683) (lf 1130534357749841932) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 114359142055956) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 7674638250666331865110) (lf 1106053)) (node (lf 1008911880453062800) (lf 8486529178191163850776) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1613893) (lf 12885770304) (lf 1613893) (lf 1613893)) (node (lf 129757741859012) (lf 1130507970141470742) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 24740152582149) (lf 10470088732) (lf 7674755349754201849888) (lf 24740152582149)) (node (lf 1400875) (lf 9150485866255372320796) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 1026926274868248640) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 202317723713584) (lf 1130534360165761072) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14161191059) (lf 1106046) (lf 107764890763326) (lf 14161191059)) (node (lf 11216124835161333678096) (lf 1035922479140929580) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1728595) (lf 1026940568519524428) (lf 1728595) (lf 1728595)) (node (lf 140754267504828) (lf 7305658325498614562824) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 10805780617) (lf 8043483061248158040088) (lf 10805780617) (lf 10805780617)) (node (lf 2039989) (lf 105565330604086) (lf 2039989) (lf 2039989)) (node (lf 745501) (lf 1035951068054077536) (lf 745501) (lf 745501)) (node (lf 3162407) (lf 7453376395475658784780) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3457387) (lf 8781559988681230073878) (lf 1089541)) (node (lf 15235113123) (lf 7084360458003596869660) (lf 15235113123) (lf 15235113123)) (node (lf 43435608825923) (lf 15033172044) (lf 43435608825923) (lf 43435608825923)) (node (lf 127008828350631) (lf 1130517866014703642) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253969) (lf 819754097288069172) (lf 8191246171619522560036) (lf 253969)) (node (lf 1351104630041640972) (lf 9150548916650155622428) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12248998395249496195084) (lf 1008911876761583680) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 974947) (lf 1130534361642156102) (lf 974947) (lf 974947))) (node (node (lf 10537345173) (lf 117656804573260) (lf 7674755370644922777670) (lf 10537345173)) (node (lf 8855301943827497320592) (lf 1080958477025542188) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14094467220) (lf 126450951569484) (lf 14094467220) (lf 14094467220)) (node (lf 3252619) (lf 7453367386077380771848) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 105563317338136) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956063) (lf 900819986133090358) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364418639) (lf 1130488177992351752) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375413) (lf 84672327663636) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 7453340374375221149722) (lf 13221601413)) (node (lf 11611185285) (lf 819740901202378780) (lf 11611185285) (lf 11611185285)) (node (lf 127008023044291) (lf 125358956118106) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177901) (lf 1130496975964553252) (lf 16175177901) (lf 16175177901))) (node (node (lf 927837190414745734) (lf 100064618446902) (lf 8191264187117543702566) (lf 927837190414745734)) (node (lf 1433647) (lf 8855464061865049227292) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 109959619117128) (lf 13893198023) (lf 13893198023)) (node (lf 1126035161941164210) (lf 6493884492663606050824) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 118209782161559) (lf 1008923970718318603) (lf 118209782161559) (lf 118209782161559)) (node (lf 99517816152213) (lf 864790089602433076) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 1008923971389489238) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195149) (lf 7453151215494289850380) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 864774698452910104) (lf 2214846487) (lf 2214846487)) (node (lf 175926222913568) (lf 8043744286519220420662) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332689952801) (lf 1130488178260787212) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408193) (lf 7453340371076686266388) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9739988966106397196292) (lf 117656804573195) (lf 7305703374689027883040) (lf 9739988966106397196292)) (node (lf 12282290339) (lf 7379562406379015110684) (lf 12282290339) (lf 12282290339)) (node (lf 13490512069) (lf 15301853284) (lf 13490512069) (lf 13490512069)) (node (lf 69826438291535) (lf 1130534359494672422) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805715081) (lf 14630469643) (lf 111062083518506) (lf 10805715081)) (node (lf 12819226795) (lf 100067101294636) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 1035937873914544200) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577650871) (lf 8191029983444245594120) (lf 16577650871) (lf 16577650871))) (node (node (lf 88520954929301) (lf 123153758814219) (lf 88520954929301) (lf 88520954929301)) (node (lf 12282388631) (lf 9150548929844295155764) (lf 12282388631) (lf 12282388631)) (node (lf 16711950537) (lf 1008926171754922074) (lf 16711950537) (lf 16711950537)) (node (lf 3227927) (lf 7305631306099873546252) (lf 3227927) (lf 3227927))) (node (node (lf 53330676293661) (lf 83571340050456) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033730115) (lf 9150611981338590085174) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 1130493676355878932) (lf 7181492323) (lf 7181492323)) (node (lf 3490121) (lf 6272613643467817746454) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 104463671476246) (lf 1597573)) (node (lf 2885984291) (lf 1035911484293300248) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 13422395464) (lf 55530505183301) (lf 55530505183301)) (node (lf 129757741613220) (lf 1130525562327777302) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 81000834017446539126980612) (lf 981870490002604060) (lf 8191291205416773091360) (lf 81000834017446539126980612)) (node (lf 10994736874783047434250) (lf 1026906483658948636) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 113263322349706) (lf 1116998268757835840) (lf 113263322349706) (lf 113263322349706)) (node (lf 132507192107185) (lf 1130517868430622782) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013756563) (lf 963875882433953856) (lf 8781541996272953114686) (lf 12013756563)) (node (lf 12953460911) (lf 8486466138791496826924) (lf 12953460911) (lf 12953460911)) (node (lf 1794259) (lf 1117012562409111628) (lf 1794259) (lf 1794259)) (node (lf 1720444884563509310) (lf 6494019600652427411464) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10404098780955983101962) (lf 702645111867277336) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1116998272919437464) (lf 119858981978166) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1567305452923486236) (lf 1117018060370149476) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3309863) (lf 8191264172823892541452) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3375473) (lf 130851950936086) (lf 4630585349)) (node (lf 55528894341157) (lf 8264952078723155656732) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 16107044940) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720846534) (lf 1130493677161185312) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647199) (lf 98961147199495) (lf 114360215797796) (lf 647199)) (node (lf 130303739125925) (lf 981870487788011548) (lf 130303739125925) (lf 130303739125925)) (node (lf 6376005711) (lf 1026926276613275712) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 1130534361910591562) (lf 679987) (lf 679987))) (node (node (lf 12147925125) (lf 123151745384459) (lf 122059079008326) (lf 12147925125)) (node (lf 12282405043) (lf 105565196386356) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 8456585292) (lf 65426780905495) (lf 65426780905495)) (node (lf 3350935) (lf 8191246156226359771144) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397525) (lf 119856968712216) (lf 88521223397525) (lf 88521223397525)) (node (lf 96114251527134608588390430) (lf 900819988146356278) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105785658223678075989245982) (lf 1130496974085505032) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522869) (lf 7674566191972782178324) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1105927) (lf 3187075) (lf 7453376403172240179226) (lf 1105927)) (node (lf 15369281669) (lf 105563585773596) (lf 15369281669) (lf 15369281669)) (node (lf 8486466154191170060422) (lf 136354072559706) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856929895) (lf 1130517866685792292) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473613) (lf 1080963975187660854) (lf 122056931524646) (lf 3288473613)) (node (lf 7449485359) (lf 1080949679992946716) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 963880279876485192) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 5682263782215928414216) (lf 8121147479) (lf 8121147479))) (node (node (lf 7896026202252887867526) (lf 1117010364392734806) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 846776247694688404) (lf 8043681235024925491252) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2040023) (lf 8855473100950141190230) (lf 2040023) (lf 2040023)) (node (lf 3162383) (lf 6272568601973985820684) (lf 3162383) (lf 3162383))) (node (node (lf 4228112411) (lf 8486403077401597247512) (lf 4228112411) (lf 4228112411)) (node (lf 12953575585) (lf 963870384271835190) (lf 12953575585) (lf 12953575585)) (node (lf 17248821471) (lf 1130496974353940492) (lf 17248821471) (lf 17248821471)) (node (lf 3547567) (lf 7453376399873705295892) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143287027277830) (lf 810731504870522904) (lf 7453340377673756033056) (lf 9740205143287027277830)) (node (lf 15503646887) (lf 8265006121918684200988) (lf 15503646887) (lf 15503646887)) (node (lf 13490512009) (lf 15436071014) (lf 13490512009) (lf 13490512009)) (node (lf 110621361574202983892762670) (lf 1130512369530224682) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14027071633) (lf 15033171979) (lf 7305793455477668479024) (lf 14027071633)) (node (lf 16040583343) (lf 109962706092076) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 9150666034429723279432) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 25233924214) (lf 7453178234893030866952) (lf 25233924214) (lf 25233924214))) (node (node (lf 88520954929289) (lf 126452897923174) (lf 88520954929289) (lf 88520954929289)) (node (lf 12282290327) (lf 981883681927544884) (lf 12282290327) (lf 12282290327)) (node (lf 6376087627) (lf 1026940570264436826) (lf 6376087627) (lf 6376087627)) (node (lf 3162395) (lf 87970325725196) (lf 3162395) (lf 3162395))) (node (node (lf 87045020344130017658339344) (lf 963853891597418520) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 6644359235) (lf 1116992771199942710) (lf 6644359235) (lf 6644359235)) (node (lf 15369789635) (lf 1130507970007253012) (lf 15369789635) (lf 15369789635)) (node (lf 3342667) (lf 7674566193072293806102) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 7453223278585886048278) (lf 286725)) (node (lf 106113677893777) (lf 981868290106933272) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235326147) (lf 109964048269376) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 1130534358286712852) (lf 1876069) (lf 1876069))) (node (node (lf 352267) (lf 963853892201398296) (lf 7674728328156437577760) (lf 352267)) (node (lf 1450151) (lf 864776898818342940) (lf 1450151) (lf 1450151)) (node (lf 936859236700815496) (lf 16107159664) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1080995317645164718) (lf 1130534359763107882) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1812111379) (lf 868363) (lf 8191246178216592326704) (lf 1812111379)) (node (lf 35737416605713) (lf 11543593004) (lf 35737416605713) (lf 35737416605713)) (node (lf 132506252353737) (lf 1026938369496236108) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056411) (lf 7674566185375712411656) (lf 2056411) (lf 2056411))) (node (node (lf 1253527) (lf 136348502573176) (lf 1253527) (lf 1253527)) (node (lf 1581239) (lf 1008905281033994292) (lf 1581239) (lf 1581239)) (node (lf 122610245001371) (lf 1117012562409242714) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326235) (lf 93467883945996) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1204363) (lf 3539301) (lf 7453376400973216923670) (lf 1204363)) (node (lf 11476967587) (lf 83571340296216) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 126457259802696) (lf 15369543875) (lf 15369543875)) (node (lf 61029808136231) (lf 1130494776270176282) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 6346382602072256233604) (lf 11543085063) (lf 7453250307880231714852) (lf 6346382602072256233604)) (node (lf 95668988559498) (lf 85770363306012) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436448843) (lf 8265123235300205346880) (lf 5436448843) (lf 5436448843)) (node (lf 141303419117745) (lf 1130514570298343492) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 29138736029715) (lf 105562176995392) (lf 122058542137406) (lf 29138736029715)) (node (lf 16174686381) (lf 1035922479409578028) (lf 16174686381) (lf 16174686381)) (node (lf 14430134419) (lf 1080987063388209228) (lf 14430134419) (lf 14430134419)) (node (lf 17248821441) (lf 7453277314084833198088) (lf 17248821441) (lf 17248821441))) (node (node (lf 85772310036618) (lf 774702705905336344) (lf 85772310036618) (lf 85772310036618)) (node (lf 12685058205) (lf 131953610063926) (lf 12685058205) (lf 12685058205)) (node (lf 69825498701911) (lf 1117019159881777254) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309867) (lf 7010438369321756573716) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630814725) (lf 3539313) (lf 87971265249306) (lf 4630814725)) (node (lf 11611185315) (lf 7379517370382741323804) (lf 11611185315) (lf 11611185315)) (node (lf 98530627489893313900199942) (lf 125358687682646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 1130512368859136032) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 1035926879402246196) (lf 104464745218086) (lf 1433745)) (node (lf 130303739076749) (lf 8486511165991677591580) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 105561572851776) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 1130534363252768862) (lf 2023603) (lf 2023603))) (node (node (lf 30238650343447) (lf 9329000524) (lf 130855843250256) (lf 30238650343447)) (node (lf 819754100241744018) (lf 125356405981236) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14430134423) (lf 8412697199984778100822) (lf 14430134423) (lf 14430134423)) (node (lf 3383707) (lf 8781559980984648679432) (lf 3383707) (lf 3383707))) (node (node (lf 103914386137229) (lf 131951596797976) (lf 103914386137229) (lf 103914386137229)) (node (lf 12886466734) (lf 1008906378532192310) (lf 12886466734) (lf 12886466734)) (node (lf 123160269373654) (lf 1130514566271811592) (lf 123160269373654) (lf 123160269373654)) (node (lf 3522871) (lf 7453223277486374420500) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122439) (lf 3408255) (lf 114359544709146) (lf 1122439)) (node (lf 1368103) (lf 123155772080156) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 131956428636256) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856897103) (lf 1130500274633703462) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3288604689) (lf 13422362631) (lf 104465013653546) (lf 3288604689)) (node (lf 7449468967) (lf 1116978477951549468) (lf 7449468967) (lf 7449468967)) (node (lf 53331750412365) (lf 9150566955237920948296) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986798679) (lf 81372987424776) (lf 7986798679) (lf 7986798679))) (node (node (lf 13745439023113) (lf 1026940571136852058) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437260579116744491030) (lf 981883680853688372) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711868617) (lf 9150666042126304673878) (lf 16711868617) (lf 16711868617)) (node (lf 3326223) (lf 82472767504396) (lf 3326223) (lf 3326223))) (node (node (lf 1318945) (lf 981868287690899480) (lf 1318945) (lf 1318945)) (node (lf 12953559201) (lf 981884782781349942) (lf 12953559201) (lf 12953559201)) (node (lf 17248821409) (lf 1130517865075179532) (lf 17248821409) (lf 17248821409)) (node (lf 3162439) (lf 8191264177221939052564) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3178845) (lf 6494019608349008805910) (lf 548883)) (node (lf 864779649611399312) (lf 8855446045267516456984) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 14161633475) (lf 123158187999296) (lf 14161633475) (lf 14161633475)) (node (lf 195719848296484) (lf 1130494776001740822) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1400971) (lf 1116976279532273688) (lf 7674737335355692335136) (lf 1400971)) (node (lf 1351817) (lf 8486403079600620503068) (lf 1351817) (lf 1351817)) (node (lf 58829979639883) (lf 963875879145537600) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 1130517867491098672) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 16644104312) (lf 130853695766576) (lf 10134659219)) (node (lf 11215908654132681342992) (lf 900814488574951468) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1080978823360086160) (lf 1117010363385823308) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2105581) (lf 6493992579054663139336) (lf 2105581) (lf 2105581))) (node (node (lf 10268876937) (lf 7379400274593406222360) (lf 10268876937) (lf 10268876937)) (node (lf 2039991) (lf 98964503085108) (lf 2039991) (lf 2039991)) (node (lf 1126020317460381850) (lf 8855464099248444571744) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277089) (lf 104463000387596) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3539303) (lf 7674755344256643710998) (lf 1597587)) (node (lf 12013854883) (lf 7379472334386467536924) (lf 12013854883) (lf 12013854883)) (node (lf 15369543813) (lf 13422805064) (lf 15369543813) (lf 15369543813)) (node (lf 13208400238163494748198) (lf 1130511268944838682) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 774704907278172292) (lf 963864887317676076) (lf 104464611000356) (lf 774704907278172292)) (node (lf 24741897609229) (lf 8486466129995403804700) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448837) (lf 981890280339488832) (lf 5436448837) (lf 5436448837)) (node (lf 9445818464107209818288) (lf 1130517868967493702) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 99516339626131) (lf 109958276907019) (lf 114362363281476) (lf 99516339626131)) (node (lf 16174817457) (lf 1116987273641803820) (lf 16174817457) (lf 16174817457)) (node (lf 1728661) (lf 125351439925324) (lf 1728661) (lf 1728661)) (node (lf 3195139) (lf 7453340364479616499720) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 100065759117336) (lf 1286173) (lf 1286173)) (node (lf 35738356211759) (lf 864791191127326774) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825364451415) (lf 1130480481410842632) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244337) (lf 7010456383720266088468) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 93468823470106) (lf 13221568645)) (node (lf 125905692565667) (lf 8264961085922410414108) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007083520195) (lf 136353804124246) (lf 127007083520195) (lf 127007083520195)) (node (lf 1630363545428901930) (lf 16845635616) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433735) (lf 12214255623) (lf 8191246172719034187814) (lf 1433735)) (node (lf 8707709976289488486540) (lf 1008892086894460956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448519) (lf 109958276939848) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 5903588682303826657288) (lf 1859795) (lf 1859795))) (node (node (lf 84022336846697872777953286) (lf 8456339467) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387137825643986964) (lf 136351522422836) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430036119) (lf 981902374967394390) (lf 14430036119) (lf 14430036119)) (node (lf 3260681) (lf 8781650052977196253192) (lf 3260681) (lf 3260681))) (node (node (lf 846763051944411276) (lf 7896071238244798824472) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738356162593) (lf 1080963973643862070) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 1130534357481406472) (lf 1843297) (lf 1843297)) (node (lf 3309887) (lf 7453250299084138692628) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122313) (lf 83571943604235) (lf 7305676353091263610912) (lf 1122313)) (node (lf 10847144907794593103878) (lf 131951865233436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12101424440460528091144) (lf 15301689444) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 61030076833871) (lf 1130517866820010022) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10805715085) (lf 1138764) (lf 108863060230186) (lf 10805715085)) (node (lf 12819243183) (lf 8264952087519248678956) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192783) (lf 1035937872572366920) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130775) (lf 7305586267904576503816) (lf 16712130775) (lf 16712130775))) (node (node (lf 1261021641035644936) (lf 119856096428122) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11437512784544503480342) (lf 1080962874132234292) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2040009) (lf 1008926170412744794) (lf 2040009) (lf 2040009)) (node (lf 3277077) (lf 7674539165976971395084) (lf 3277077) (lf 3277077))) (node (node (lf 18143888220177) (lf 83569997873176) (lf 18143888220177) (lf 18143888220177)) (node (lf 9445602264933595480224) (lf 8486529194683838267446) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6913040483) (lf 1130485979774369812) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 122055723565076) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3277151) (lf 96767089967126) (lf 1138821)) (node (lf 1008911880453030032) (lf 1026904285038542872) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 42336097181763) (lf 131954281152576) (lf 42336097181763) (lf 42336097181763)) (node (lf 129757741858980) (lf 1130512368188047382) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 42334217805837) (lf 10470121500) (lf 8191264183819008819232) (lf 42334217805837)) (node (lf 10994466657705893576714) (lf 900805695837372444) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 99740291233317385788735498) (lf 1035933474257207360) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792661942320) (lf 1130511271360757822) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10403111059) (lf 900825487650652224) (lf 7453376422963449479230) (lf 10403111059)) (node (lf 11216124835161333661712) (lf 1116987273641558060) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6107619411) (lf 1035947767908483148) (lf 6107619411) (lf 6107619411)) (node (lf 69826438225983) (lf 7453232278088559411208) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1319065) (lf 8264843990133075312664) (lf 1319065) (lf 1319065)) (node (lf 1581209) (lf 109963377180726) (lf 1581209) (lf 1581209)) (node (lf 794701) (lf 9150666047623862812768) (lf 794701) (lf 794701)) (node (lf 3211559) (lf 8191246158425383026700) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3244399) (lf 8191291199919214952470) (lf 872488965)) (node (lf 8338730055520019054755) (lf 7379508363183486566428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47833655337027) (lf 15301640268) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805726941383) (lf 1130525562596212762) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385041) (lf 864790093830291508) (lf 108862657576996) (lf 385041)) (node (lf 97318390292645) (lf 963856090620674076) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 8486529200181396406336) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 1130517869235929162) (lf 974899) (lf 974899))) (node (node (lf 12147957909) (lf 119852807847943) (lf 111063962566726) (lf 12147957909)) (node (lf 1466419) (lf 1116987274044571692) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1080990361923141708) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 107761266884616) (lf 3260675) (lf 3260675))) (node (node (lf 1946378253) (lf 109961363914776) (lf 1946378253) (lf 1946378253)) (node (lf 69823216672815) (lf 7896107283534492270646) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364418591) (lf 1130491476527284232) (lf 69825364418591) (lf 69825364418591)) (node (lf 3391797) (lf 7010483405318030360596) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 3473785) (lf 104463939911706) (lf 11074183301)) (node (lf 15369347237) (lf 8855256896282189807644) (lf 15369347237) (lf 15369347237)) (node (lf 127008023109831) (lf 126458467762266) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676909) (lf 1130500274499485732) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 100064886882358) (lf 111061815083046) (lf 1187857)) (node (lf 3288719403) (lf 1035913683316555804) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 8043744296414825070664) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 7305541231908302716936) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 1026938371845161046) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058213) (lf 8265006135112823734324) (lf 12685058213) (lf 12685058213)) (node (lf 9076798001593970114710) (lf 8486529212276024311894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244301) (lf 81373255860236) (lf 3244301) (lf 3244301))) (node (node (lf 4228128799) (lf 9150449835259330035736) (lf 4228128799) (lf 4228128799)) (node (lf 12953575613) (lf 8412679167994082541622) (lf 12953575613) (lf 12953575613)) (node (lf 6510223393) (lf 1130491476795719692) (lf 6510223393) (lf 6510223393)) (node (lf 3440961) (lf 104463537258516) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760533807327459983364) (lf 136348502523915) (lf 7453277327278972731424) (lf 79791760533807327459983364)) (node (lf 15503515811) (lf 864776895462899740) (lf 15503515811) (lf 15503515811)) (node (lf 110514274869385) (lf 15435907174) (lf 110514274869385) (lf 110514274869385)) (node (lf 110620845065368920025317422) (lf 1130500274902138922) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879456905) (lf 14630871130) (lf 8781559999676346351658) (lf 11879456905)) (node (lf 16040452267) (lf 8043600165833586163756) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192777) (lf 1080973869248757832) (lf 62128917192777) (lf 62128917192777)) (node (lf 1117028512710705334) (lf 82472499068936) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 84122774184073) (lf 125351439925259) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292327) (lf 963869284760207412) (lf 12819292327) (lf 12819292327)) (node (lf 1117015867253129368) (lf 8486529214475047567450) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3277079) (lf 7453205258689818394636) (lf 3277079) (lf 3277079))) (node (node (lf 35736342700049) (lf 8043744270026546003992) (lf 35736342700049) (lf 35736342700049)) (node (lf 5570601027) (lf 1035927976967716918) (lf 5570601027) (lf 5570601027)) (node (lf 6913024067) (lf 1130494775867523092) (lf 6913024067) (lf 6913024067)) (node (lf 3162443) (lf 6493974572352735019030) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138823) (lf 3375461) (lf 7305793441184017317910) (lf 1138823)) (node (lf 2886000675) (lf 8855473066865280729112) (lf 2886000675) (lf 2886000675)) (node (lf 11953832472922519257092) (lf 117661166649416) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 16845553686) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136398098442) (lf 85769020735499) (lf 114359947362336) (lf 81000834017453136398098442)) (node (lf 96218878664867) (lf 1035913683047907356) (lf 96218878664867) (lf 96218878664867)) (node (lf 119860593516682) (lf 105561572606016) (lf 119860593516682) (lf 119860593516682)) (node (lf 141303419363537) (lf 1130525565012131902) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14161240211) (lf 1035933474257108999) (lf 7674755366246876266558) (lf 14161240211)) (node (lf 16174686383) (lf 9150548925446248644652) (lf 16174686383) (lf 16174686383)) (node (lf 1728707) (lf 119855223881804) (lf 1728707) (lf 1728707)) (node (lf 17249018097) (lf 7453250292487068925960) (lf 17249018097) (lf 17249018097))) (node (node (lf 85232590831888008332066826) (lf 9150287705672744402968) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559221) (lf 123157516910646) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 1117019159479009382) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 111060070252556) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3408241) (lf 7010483408616565243930) (lf 1409392645)) (node (lf 55528894275589) (lf 8486313007608072929308) (lf 55528894275589) (lf 55528894275589)) (node (lf 47834057990211) (lf 16643981388) (lf 47834057990211) (lf 47834057990211)) (node (lf 1108016365720846502) (lf 1130494776672829472) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647215) (lf 98961147199499) (lf 130852890460196) (lf 647215)) (node (lf 97318390243469) (lf 8855419025868775440412) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 1035933474525855808) (lf 7449747535) (lf 7449747535)) (node (lf 1666396739890462770) (lf 1130525566220091472) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6641530511650192507012) (lf 123154631229516) (lf 130855172161606) (lf 6641530511650192507012)) (node (lf 12148170915) (lf 109963242962996) (lf 12148170915) (lf 12148170915)) (node (lf 12618104422856248672326) (lf 1117024657037197388) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3449251) (lf 108860778528776) (lf 3449251) (lf 3449251))) (node (node (lf 88521223397517) (lf 123155503644696) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732696719070564040734) (lf 9150485880549023481910) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025195735) (lf 1130500272620437512) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359031) (lf 8191075026037589147668) (lf 3359031) (lf 3359031)))) (node (node (node (lf 73735) (lf 3219847) (lf 108861986488346) (lf 73735)) (node (lf 99517413499013) (lf 109961632350236) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466157489772093574) (lf 14630764634) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 69826572574827) (lf 1130525563267301412) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5435957261) (lf 1116992772206690358) (lf 130853024677926) (lf 5435957261)) (node (lf 3154468903) (lf 1116978477548781596) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 8265123239698251857992) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 5903624711100845686792) (lf 8121147447) (lf 8121147447))) (node (node (lf 963870386017198214) (lf 117656804900950) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1499191) (lf 8486403092794760036404) (lf 1499191) (lf 1499191)) (node (lf 1761433) (lf 9150621006130030886998) (lf 1761433) (lf 1761433)) (node (lf 3211535) (lf 6493929530858903093260) (lf 3211535) (lf 3211535))) (node (node (lf 6375596059) (lf 900803495471939608) (lf 6375596059) (lf 6375596059)) (node (lf 17248559295) (lf 8265123229802647207990) (lf 17248559295) (lf 17248559295)) (node (lf 15101321377) (lf 1130500272888872972) (lf 15101321377) (lf 15101321377)) (node (lf 3391811) (lf 7674737328758622568468) (lf 3391811) (lf 3391811)))) (node (node (node (lf 13490004101) (lf 819738704125280280) (lf 8191210140623480274976) (lf 13490004101)) (node (lf 127005875364007) (lf 8412580074508629049372) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399365) (lf 16107044970) (lf 14027399365) (lf 14027399365)) (node (lf 132507192058063) (lf 1130514568553513002) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14027202705) (lf 15033524320) (lf 7674728336952530599984) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 11543347244) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901283135817486237712) (lf 1080973870188331080) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 25233924214) (lf 84671522357256) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805780631) (lf 126452293746699) (lf 10805780631) (lf 10805780631)) (node (lf 16577388695) (lf 8855419039062914973748) (lf 16577388695) (lf 16577388695)) (node (lf 6376087579) (lf 1035947768177016922) (lf 6376087579) (lf 6376087579)) (node (lf 3195163) (lf 7453223273088327909388) (lf 3195163) (lf 3195163))) (node (node (lf 87046200935750735069642768) (lf 8265123213309972791320) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97322144410151951708749891) (lf 100064014712886) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15369789603) (lf 1130512368053829652) (lf 15369789603) (lf 15369789603)) (node (lf 3391821) (lf 8191075027137100775446) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 548869) (lf 3342673) (lf 90170020102166) (lf 548869)) (node (lf 123705863938193) (lf 8412724187497681911832) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624729795) (lf 12885524544) (lf 13624729795) (lf 13624729795)) (node (lf 195719848542276) (lf 1130488178931875862) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 614411) (lf 1008889888475185176) (lf 8191237162221244547104) (lf 614411)) (node (lf 1368201) (lf 900805692481929244) (lf 1368201) (lf 1368201)) (node (lf 1663051) (lf 16644030584) (lf 1663051) (lf 1663051)) (node (lf 131957436039342) (lf 1130507971886301232) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1812127763) (lf 1138794) (lf 108863462883376) (lf 1812127763)) (node (lf 62126769446957) (lf 131952938975276) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353681) (lf 1035945568885194828) (lf 132506252353681) (lf 132506252353681)) (node (lf 2105595) (lf 8191075019440519381000) (lf 2105595) (lf 2105595))) (node (node (lf 88520954912905) (lf 6641530511643681980440) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953510041) (lf 8486529193584326639668) (lf 12953510041) (lf 12953510041)) (node (lf 1126021967331868874) (lf 119855224012890) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178785) (lf 7453277316283856453644) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335435) (lf 3359079) (lf 7674737329858134196246) (lf 1335435)) (node (lf 12013838499) (lf 9150666008041444212760) (lf 12013838499) (lf 12013838499)) (node (lf 15369576645) (lf 13422641224) (lf 15369576645) (lf 15369576645)) (node (lf 65427854647335) (lf 1130496975293464602) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 702640716170477700) (lf 11543085067) (lf 93469494558756) (lf 702640716170477700)) (node (lf 1417261) (lf 8043744272225569259548) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 981890278997311552) (lf 44535388921869) (lf 44535388921869)) (node (lf 1153054011731837136) (lf 1130517868833275972) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 29139004497941) (lf 109960223096904) (lf 130854635290686) (lf 29139004497941)) (node (lf 132504104607917) (lf 8855473077860397006892) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569923) (lf 1117015860944044108) (lf 14698569923) (lf 14698569923)) (node (lf 1157561459784024256) (lf 7674638242969750470664) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 119857237680266) (lf 9150359763266782461976) (lf 119857237680266) (lf 119857237680266)) (node (lf 12684992669) (lf 136351656640566) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701903) (lf 1117024657037197418) (lf 69825498701903) (lf 69825498701903)) (node (lf 3391789) (lf 7453160227091591118868) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9463472261) (lf 3359091) (lf 7453223280784909303834) (lf 9463472261)) (node (lf 12148056227) (lf 819740899189112860) (lf 12148056227) (lf 12148056227)) (node (lf 98531217785703672605851654) (lf 126458199326806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 1130514567882424352) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695889) (lf 98965107064884) (lf 7305793449980110340134) (lf 1695889)) (node (lf 6936768500368374268044) (lf 1008892085552283676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731143) (lf 1080969472141819968) (lf 7449731143) (lf 7449731143)) (node (lf 2056419) (lf 16846274670) (lf 2056419) (lf 2056419))) (node (node (lf 47830836387863) (lf 131950455947340) (lf 130856782774366) (lf 47830836387863)) (node (lf 1482805) (lf 126455917625396) (lf 1482805) (lf 1482805)) (node (lf 14967038151) (lf 8486484176279750525014) (lf 14967038151) (lf 14967038151)) (node (lf 3178761) (lf 8191291192222633558024) (lf 3178761) (lf 3178761))) (node (node (lf 720662262378037388) (lf 136349643374616) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105565935550638) (lf 1026920777310109750) (lf 105565935550638) (lf 105565935550638)) (node (lf 123160269373646) (lf 1130517864806744072) (lf 123160269373646) (lf 123160269373646)) (node (lf 3211583) (lf 7453232284685629177876) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1237127) (lf 3441023) (lf 7453223284083444187168) (lf 1237127)) (node (lf 56628540137507) (lf 125354795368476) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120453641) (lf 136354475212896) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856897071) (lf 1130507971215212582) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5436088337) (lf 13422878792) (lf 7453367404769078444074) (lf 5436088337)) (node (lf 7449600047) (lf 98967589650476) (lf 7449600047) (lf 7449600047)) (node (lf 62127843434573) (lf 981894678385999944) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986798647) (lf 6493929528659879837704) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619768329) (lf 1035947770123173978) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578662) (lf 1008905279020564532) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843401) (lf 1117010363788755030) (lf 1843401) (lf 1843401)) (node (lf 3178773) (lf 7010456379322219577356) (lf 3178773) (lf 3178773))) (node (node (lf 18144022470681) (lf 1008889885857775640) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953460897) (lf 8412724203990356328502) (lf 12953460897) (lf 12953460897)) (node (lf 141302345375905) (lf 1130525561656688652) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211591) (lf 111060607123476) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548899) (lf 3195229) (lf 7453250300183650320406) (lf 548899)) (node (lf 1008894837687255184) (lf 9150593950447406153752) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15235375299) (lf 125357211287616) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 1130496975025029142) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1663115) (lf 83571944439832) (lf 8191246169420499304480) (lf 1663115)) (node (lf 1450121) (lf 900805694495195164) (lf 1450121) (lf 1450121)) (node (lf 58829979607107) (lf 981890277923455040) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856716849) (lf 1130525564072607792) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 16643981323) (lf 7305793463174249873470) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 963864884029259820) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8855446076609906933904) (lf 117656200593484) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2105533) (lf 7453223270889304653832) (lf 2105533) (lf 2105533))) (node (node (lf 1253525) (lf 702645109854011416) (lf 1253525) (lf 1253525)) (node (lf 1581237) (lf 9150666023434607001652) (lf 1581237) (lf 1581237)) (node (lf 794715) (lf 1026943868799320160) (lf 794715) (lf 794715)) (node (lf 3195173) (lf 7453367388276404027404) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3391851) (lf 8191264178321450680342) (lf 1597603)) (node (lf 15235080355) (lf 7895981168451274506268) (lf 15235080355) (lf 15235080355)) (node (lf 1026930679425286276) (lf 14362001484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13208400242012120989734) (lf 1130512368456482842) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 139275) (lf 963864887586111532) (lf 7453367401470543560740) (lf 139275)) (node (lf 26941055082509) (lf 963856089278496796) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 8412724209487914467392) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153054011731607728) (lf 1130525565549002822) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10537312403) (lf 1117002667811340360) (lf 122058944790596) (lf 10537312403)) (node (lf 16174686353) (lf 94566456573996) (lf 16174686353) (lf 16174686353)) (node (lf 14161584277) (lf 1080989262411497548) (lf 14161584277) (lf 14161584277)) (node (lf 3219847) (lf 8191210127429340741640) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236565) (lf 819738700165857304) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356211743) (lf 9150449851752004452406) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825364451407) (lf 1130484879457419272) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260721) (lf 7453178241490100633620) (lf 3260721) (lf 3260721)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 7453277323980437848090) (lf 10000375941)) (node (lf 125906229436579) (lf 8412535038512355262492) (lf 125906229436579) (lf 125906229436579)) (node (lf 127007486189767) (lf 14362329174) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630361895557480490) (lf 1130534359092019232) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695879) (lf 12214951990) (lf 108862791794726) (lf 1695879)) (node (lf 8707709974640019669132) (lf 8486529180390187106332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966989007) (lf 1080973869248512072) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 6051162634893771505672) (lf 1859763) (lf 1859763))) (node (node (lf 84023517438318590189256710) (lf 981902375571374166) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347742228) (lf 12080627764) (lf 169328347742228) (lf 169328347742228)) (node (lf 16577650839) (lf 8412724221582542372950) (lf 16577650839) (lf 16577650839)) (node (lf 3293449) (lf 130851011411976) (lf 3293449) (lf 3293449))) (node (node (lf 846764701413179532) (lf 8265006119719660945432) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 175926223028272) (lf 1116992771199696950) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510338129) (lf 1130484879725854732) (lf 6510338129) (lf 6510338129)) (node (lf 3350935) (lf 7453277320681902964756) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271621) (lf 9328754695) (lf 7453250305681208459296) (lf 13745036271621)) (node (lf 10847144912193109417990) (lf 136349911810076) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1477224663142137864) (lf 131956697071716) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 61030076833839) (lf 1130525563401519142) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879456909) (lf 14362402902) (lf 7674755355251759988778) (lf 11879456909)) (node (lf 16040468655) (lf 8486313016404165951532) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 8855473093253559795784) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781975) (lf 7453160220494521352200) (lf 16577781975) (lf 16577781975))) (node (node (lf 1261025489527685128) (lf 1080983764853276679) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12819292339) (lf 98964502839348) (lf 12819292339) (lf 12819292339)) (node (lf 1646745) (lf 8855446081551400173658) (lf 1646745) (lf 1646745)) (node (lf 3162391) (lf 84671790792716) (lf 3162391) (lf 3162391))) (node (node (lf 35736342732825) (lf 1080947480969445400) (lf 35736342732825) (lf 35736342732825)) (node (lf 1597507) (lf 1026920777712959542) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 1130488178797658132) (lf 7181475939) (lf 7181475939)) (node (lf 3408201) (lf 130851816718356) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 7453340372176197894166) (lf 1204357)) (node (lf 1335331) (lf 9150611964845915668504) (lf 1335331) (lf 1335331)) (node (lf 55530236715075) (lf 136352327729216) (lf 55530236715075) (lf 55530236715075)) (node (lf 125909249589412) (lf 1130514567211335702) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 80999653353768227677749252) (lf 864776894657298439) (lf 111061412429856) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 963856087936237596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416439491) (lf 105560230428736) (lf 120410416439491) (lf 120410416439491)) (node (lf 202317723467824) (lf 1130512370872401982) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 12013723795) (lf 105562176585792) (lf 8191246185913173721150) (lf 12013723795)) (node (lf 11879702701) (lf 94566456328236) (lf 11879702701) (lf 11879702701)) (node (lf 5839151171) (lf 119853881704524) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884563640414) (lf 8191102041038283653128) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1253513) (lf 8412417942723020161048) (lf 1253513) (lf 1253513)) (node (lf 2040001) (lf 12214435894) (lf 2040001) (lf 2040001)) (node (lf 794653) (lf 1080989262411546724) (lf 794653) (lf 794653)) (node (lf 3227943) (lf 108861046964236) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 114359276273686) (lf 1409359877)) (node (lf 1351717) (lf 810733699934355484) (lf 1351717) (lf 1351717)) (node (lf 56629748359235) (lf 15435874380) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143297191) (lf 16845586458) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647185) (lf 900818886352863239) (lf 7674755351953225105444) (lf 647185)) (node (lf 97318390292621) (lf 8412697168098940895260) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 1026926275271098432) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 1130525565817438282) (lf 811091) (lf 811091))) (node (node (lf 10537312389) (lf 119856096297036) (lf 8191291226307494019142) (lf 10537312389)) (node (lf 3691421747) (lf 819754093328646196) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 126452293746764) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293443) (lf 7453376393276635529224) (lf 3293443) (lf 3293443))) (node (node (lf 18143888187405) (lf 10201169944) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732417495893667069982) (lf 8043681236124437119030) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 105784551419033653416149022) (lf 1130493675550572552) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424565) (lf 7231844334202947633172) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 7305793443383040573466) (lf 13221666949)) (node (lf 12148056197) (lf 9150404801462079504412) (lf 12148056197) (lf 12148056197)) (node (lf 7896134315035445444742) (lf 14630600794) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131957302001836) (lf 1130507971080994852) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 1140957193) (lf 963870384875814966) (lf 8191291208715307974694) (lf 1140957193)) (node (lf 3288719399) (lf 8855473069064303984668) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 8265105225299742343240) (lf 16040714443) (lf 16040714443)) (node (lf 8523817079) (lf 7453115184498247565320) (lf 8523817079) (lf 8523817079))) (node (node (lf 819738705199775878) (lf 1035945568885194763) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12685058197) (lf 864790092957876276) (lf 12685058197) (lf 12685058197)) (node (lf 1843415) (lf 1026938369899003990) (lf 1843415) (lf 1843415)) (node (lf 3293453) (lf 5903633720499123699724) (lf 3293453) (lf 3293453))) (node (node (lf 6375612447) (lf 900803493458673688) (lf 6375612447) (lf 6375612447)) (node (lf 106115691421873) (lf 8486466144289054965814) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585320401457250336) (lf 1130493675819008012) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473729) (lf 7453367392674450538516) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740205138888510980100) (lf 774702707851493400) (lf 8191147090228696973344) (lf 9740205138888510980100)) (node (lf 12282355879) (lf 7896071240443822080028) (lf 12282355879) (lf 12282355879)) (node (lf 14027399367) (lf 131956831289446) (lf 14027399367) (lf 14027399367)) (node (lf 110621361578709332567638062) (lf 1130507971483648042) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14026940553) (lf 15033171975) (lf 7453340386469849055280) (lf 14026940553)) (node (lf 12819226791) (lf 819749698637578284) (lf 12819226791) (lf 12819226791)) (node (lf 53331750363153) (lf 1117002666804592712) (lf 53331750363153) (lf 53331750363153)) (node (lf 2039929) (lf 5903651732698609958920) (lf 2039929) (lf 2039929))) (node (node (lf 10268893333) (lf 125352782102539) (lf 10268893333) (lf 10268893333)) (node (lf 12819292311) (lf 8265123228703135580212) (lf 12819292311) (lf 12819292311)) (node (lf 1794139) (lf 1026940568922259546) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 7674566187574735667212) (lf 3293463) (lf 3293463))) (node (node (lf 53328528744465) (lf 8265105198911463276568) (lf 53328528744465) (lf 53328528744465)) (node (lf 5033746499) (lf 1035927978309894198) (lf 5033746499) (lf 5033746499)) (node (lf 7181459523) (lf 1130496974890811412) (lf 7181459523) (lf 7181459523)) (node (lf 3195211) (lf 7231844335302459260950) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 7453367393773962166294) (lf 1204359)) (node (lf 3422871587) (lf 1035911485635477528) (lf 3422871587) (lf 3422871587)) (node (lf 11953940559313576148996) (lf 119860189937736) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61029808365639) (lf 1130534358420930582) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 81000834017453136196747268) (lf 85771235967004) (lf 122056528871456) (lf 81000834017453136196747268)) (node (lf 783720904639398026) (lf 85769021128732) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119860392116362) (lf 8412679173491640680512) (lf 119860392116362) (lf 119860392116362)) (node (lf 141303419363505) (lf 16845881406) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7748434236364146507923) (lf 1035933476472012864) (lf 8191264200311683235902) (lf 7748434236364146507923)) (node (lf 132504104607919) (lf 8265123224305089069100) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728659) (lf 1026943867054456908) (lf 1728659) (lf 1728659)) (node (lf 17249018081) (lf 93467615510536) (lf 17249018081) (lf 17249018081))) (node (node (lf 10404368998033204142090) (lf 94568200896536) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12953559213) (lf 125356540198966) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034775) (lf 126452293779558) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 8781559983183671934988) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3441009) (lf 7305631313796454940698) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 810733703289798684) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630151012419) (lf 1032268) (lf 56630151012419) (lf 56630151012419)) (node (lf 1071983720075411622) (lf 1130496975696117792) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81605370723245044590002182) (lf 98965375254580) (lf 7453250308979743342630) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 9150566931048665137180) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302214727) (lf 8855473088855513284672) (lf 5302214727) (lf 5302214727)) (node (lf 2056439) (lf 16846028880) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 125351037075467) (lf 114362765934666) (lf 1237015)) (node (lf 12148170899) (lf 12080218164) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672278) (lf 131949851967564) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3482023) (lf 7674755336560062316552) (lf 3482023) (lf 3482023))) (node (node (lf 86322065875085) (lf 125354526933016) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372719) (lf 900819989488533558) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195727) (lf 1130507969201946632) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408183) (lf 87970862596116) (lf 3408183) (lf 3408183)))) (node (node (node (lf 188423) (lf 3416479) (lf 7674755346455666966554) (lf 188423)) (node (lf 125906229502117) (lf 10469605404) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 125359358771296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856929871) (lf 16845668388) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2214731785) (lf 100064618856502) (lf 7453277332776530870314) (lf 2214731785)) (node (lf 4228243499) (lf 85770363551772) (lf 4228243499) (lf 4228243499)) (node (lf 8781650092566125297862) (lf 8486484168583169130568) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523800679) (lf 7305577260705321746440) (lf 8523800679) (lf 8523800679))) (node (node (lf 963870385950048390) (lf 1008926169741606919) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 30239992635415) (lf 8855337974269622157364) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101255881) (lf 1035945570495938646) (lf 15101255881) (lf 15101255881)) (node (lf 3244303) (lf 7231799293808627335180) (lf 3244303) (lf 3244303))) (node (node (lf 4228112407) (lf 8855337958876459368472) (lf 4228112407) (lf 4228112407)) (node (lf 106115691323553) (lf 8412697182392592056374) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025113761) (lf 1130507969470382092) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178821) (lf 8191246162823429537812) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7379382255801213173892) (lf 10201653272) (lf 104464342564896) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 8486367050803601473564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 16643981418) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192058031) (lf 1130517867088445482) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7674638256168252833928) (lf 15301640203) (lf 107763951239216) (lf 7674638256168252833928)) (node (lf 1450033) (lf 119858310889516) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298487312) (lf 1117002667207360584) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3080313) (lf 7231844327605877866504) (lf 3080313) (lf 3080313))) (node (node (lf 10805780631) (lf 131948912394247) (lf 10805780631) (lf 10805780631)) (node (lf 105015642742935) (lf 981883683269722164) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107521051) (lf 8855473103149164445786) (lf 6107521051) (lf 6107521051)) (node (lf 3244315) (lf 90169349013516) (lf 3244315) (lf 3244315))) (node (node (lf 87046201075363972919820304) (lf 981868288764755992) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13356277955) (lf 9150666024534118629430) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 1130514567077117972) (lf 15504007363) (lf 15504007363)) (node (lf 3440973) (lf 87970996813846) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 286731) (lf 3359063) (lf 7453232285785140805654) (lf 286731)) (node (lf 123708011454621) (lf 8486511163792654336024) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161600707) (lf 117660629778496) (lf 14161600707) (lf 14161600707)) (node (lf 195719848542244) (lf 1130491477466808342) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1155211) (lf 1035911486239457304) (lf 107762877497376) (lf 1155211)) (node (lf 1450149) (lf 8043681221830785957916) (lf 1450149) (lf 1450149)) (node (lf 58829174317131) (lf 900825485704495168) (lf 58829174317131) (lf 58829174317131)) (node (lf 1080995317645164718) (lf 1130512369932877872) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3422740499) (lf 16107044871) (lf 111062486171696) (lf 3422740499)) (node (lf 62125695672337) (lf 136350985551916) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080987069898670280) (lf 117654858416204) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2056429) (lf 87970057289736) (lf 2056429) (lf 2056429))) (node (node (lf 10805780629) (lf 6715317487938654404632) (lf 10805780629) (lf 10805780629)) (node (lf 16711688375) (lf 8855473082258443518004) (lf 16711688375) (lf 16711688375)) (node (lf 1126021967331868826) (lf 1080983765792981082) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211553) (lf 96766418878476) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597579) (lf 3408231) (lf 8191246163922941165590) (lf 1597579)) (node (lf 15235063971) (lf 1116976278928293912) (lf 15235063971) (lf 15235063971)) (node (lf 13490495621) (lf 131954818023496) (lf 13490495621) (lf 13490495621)) (node (lf 13208400242012121219142) (lf 1130500273828397082) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 774698310208405636) (lf 11543863340) (lf 96768029491236) (lf 774698310208405636)) (node (lf 26941055131685) (lf 8265105201110486532124) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167996997) (lf 8855419045659984740416) (lf 5167996997) (lf 5167996997)) (node (lf 1153054011731837104) (lf 1130534361507938372) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 83417800140907063963435012) (lf 963880280480464968) (lf 108864805060676) (lf 83417800140907063963435012)) (node (lf 132503030833297) (lf 1035922480751755308) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 123153758814284) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 96766150443016) (lf 3162371) (lf 3162371))) (node (node (lf 981870491076804746) (lf 98966247473176) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 864795044384964764) (lf 12214845494) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 69825498701855) (lf 136347898544234) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178801) (lf 7674521155976508391444) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000343173) (lf 3391859) (lf 7453232287984164061210) (lf 10000343173)) (node (lf 15369281699) (lf 7896026204447548293148) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768226848774) (lf 14362165334) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545429098570) (lf 1130517866417356832) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433739) (lf 1116991672695062580) (lf 7453376409769309945894) (lf 1433739)) (node (lf 8707709976289488486564) (lf 8855446047466539712540) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449862223) (lf 981894675969966152) (lf 7449862223) (lf 7449862223)) (node (lf 2056403) (lf 5460866824533992112136) (lf 2056403) (lf 2056403))) (node (node (lf 47832447000599) (lf 131950724382796) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347856932) (lf 12080463924) (lf 169328347856932) (lf 169328347856932)) (node (lf 14967038103) (lf 8855419057754612645974) (lf 14967038103) (lf 14967038103)) (node (lf 3211529) (lf 114358336749576) (lf 3211529) (lf 3211529))) (node (node (lf 846764701413228692) (lf 10201579544) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12819284142) (lf 1035927976699068470) (lf 12819284142) (lf 12819284142)) (node (lf 123160269340878) (lf 1130525561388253192) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244351) (lf 8191102047635353419796) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1368199) (lf 3473791) (lf 7453232291282698944544) (lf 1368199)) (node (lf 56628540203047) (lf 126454307012636) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 15033417824) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574799) (lf 1130512369261789222) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5436219409) (lf 13422362635) (lf 107763548586026) (lf 5436219409)) (node (lf 11879702699) (lf 7379508371979579588652) (lf 11879702699) (lf 11879702699)) (node (lf 53331750412361) (lf 9150593976835685220424) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986667575) (lf 7010438362724686807048) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619751945) (lf 119853881704455) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512784544503578646) (lf 1035926877187440692) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2040033) (lf 8412724223781565628506) (lf 2040033) (lf 2040033)) (node (lf 3195157) (lf 7305604284502109274124) (lf 3195157) (lf 3195157))) (node (node (lf 35736342749209) (lf 1026904284635693080) (lf 35736342749209) (lf 35736342749209)) (node (lf 17248559281) (lf 1008906379203444790) (lf 17248559281) (lf 17248559281)) (node (lf 1153045214564843680) (lf 16845471756) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3227975) (lf 8781559987581718446100) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162463) (lf 7453277321781414592534) (lf 77978150488493595035746308)) (node (lf 1008911880453062808) (lf 1008889887871205400) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8338874188302428700867) (lf 126456722931776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497435301) (lf 1130500273559961622) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1155085) (lf 819740903416971292) (lf 108862389141536) (lf 1155085)) (node (lf 96768164659336) (lf 8855337961075482624028) (lf 96768164659336) (lf 96768164659336)) (node (lf 99739700883462732043010058) (lf 1008911876090331200) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 202317723713616) (lf 16845766704) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 12013707411) (lf 16644137080) (lf 7453367415764194721854) (lf 12013707411)) (node (lf 91882494649641645491191824) (lf 1008900880974053420) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1080987069898621072) (lf 1008926169741606988) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1941693) (lf 90169080578056) (lf 1941693) (lf 1941693))) (node (node (lf 10805780617) (lf 7895909108658213191704) (lf 10805780617) (lf 10805780617)) (node (lf 1482905) (lf 1116991672091082804) (lf 1482905) (lf 1482905)) (node (lf 745549) (lf 1035951066711900256) (lf 745549) (lf 745549)) (node (lf 3227941) (lf 107761535320076) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3441003) (lf 111060741341206) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 98966515908636) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 14630469708) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 1130514567479771162) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 139271) (lf 94567328989228) (lf 7453376408669798318116) (lf 139271)) (node (lf 1351106279510458404) (lf 8855401011470265925660) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436448781) (lf 8486511185782886891584) (lf 5436448781) (lf 5436448781)) (node (lf 1153054011597390000) (lf 16845946950) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 12147925139) (lf 109960223506504) (lf 130855037943876) (lf 12147925139)) (node (lf 132504104607889) (lf 9150666019036560490540) (lf 132504104607889) (lf 132504104607889)) (node (lf 1613973) (lf 125352782102604) (lf 1613973) (lf 1613973)) (node (lf 3227907) (lf 104462731952136) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 819738703521300504) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956087) (lf 864791192469504054) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451359) (lf 1130485978969063432) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309873) (lf 7674539170375017906196) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 96767358402586) (lf 11074117765)) (node (lf 12148121765) (lf 8486322014807327686684) (lf 12148121765) (lf 12148121765)) (node (lf 118211393151171) (lf 123159932829786) (lf 118211393151171) (lf 118211393151171)) (node (lf 16175177957) (lf 1130494776941264932) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695919) (lf 900819990092513334) (lf 7674755353052736733222) (lf 1695919)) (node (lf 8707709976289488437388) (lf 1026906484061798428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040730831) (lf 1117002666804346952) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 6272523563778688778248) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279781031942) (lf 1008923973335646294) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170901) (lf 7379562419573154644020) (lf 12148170901) (lf 12148170901)) (node (lf 135804653068487) (lf 8486511197877514797142) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178765) (lf 7010429357724455305228) (lf 3178765) (lf 3178765))) (node (node (lf 2214846491) (lf 8486367048604578218008) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028256) (lf 100064014467126) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510338081) (lf 1130485979237498892) (lf 6510338081) (lf 6510338081)) (node (lf 3375425) (lf 96766955749396) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40133852274697) (lf 9060319243) (lf 8191120068630932701216) (lf 40133852274697)) (node (lf 88859811120685952352403462) (lf 10470015004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614661) (lf 136354743648356) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438324303) (lf 16845684774) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14026940557) (lf 14630838362) (lf 8191264189316566958122) (lf 14026940557)) (node (lf 11745452199) (lf 810742499382820908) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 9150620998433449492552) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781943) (lf 7674521149379438624776) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261025489527668744) (lf 119856096591962) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12282388647) (lf 8486466143189543338036) (lf 12282388647) (lf 12282388647)) (node (lf 2039961) (lf 9150593986731289870426) (lf 2039961) (lf 2039961)) (node (lf 3211543) (lf 7010483400919983849484) (lf 3211543) (lf 3211543))) (node (node (lf 53328528777241) (lf 1116976278525280280) (lf 53328528777241) (lf 53328528777241)) (node (lf 4765294659) (lf 8855464076158700388406) (lf 4765294659) (lf 4765294659)) (node (lf 6778806339) (lf 1130491477332590612) (lf 6778806339) (lf 6778806339)) (node (lf 3457353) (lf 7453178242589612261398) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 8191210135125922136086) (lf 1335429)) (node (lf 2617548835) (lf 1026904286380720152) (lf 2617548835) (lf 2617548835)) (node (lf 55530505150531) (lf 12885934144) (lf 55530505150531) (lf 55530505150531)) (node (lf 1062975421309026468) (lf 1130517865746268182) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 81000833945388945089052676) (lf 85771235721244) (lf 8781559994178788212768) (lf 81000833945388945089052676)) (node (lf 10994736874783114616842) (lf 981870486714155036) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 981897982089117834) (lf 1080969471202000960) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192107217) (lf 1130514569895690302) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161207443) (lf 105562445021248) (lf 108864402407486) (lf 14161207443)) (node (lf 132503030849709) (lf 8043744281021662281772) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761491) (lf 1080983764853276748) (lf 1761491) (lf 1761491)) (node (lf 1720444884563640382) (lf 91268592222216) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1269787) (lf 8486204919017992585240) (lf 1269787) (lf 1269787)) (node (lf 2039961) (lf 117659958689846) (lf 2039961) (lf 2039961)) (node (lf 630813) (lf 1080989263351119972) (lf 630813) (lf 630813)) (node (lf 3260711) (lf 7674755338759085572108) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3309935) (lf 122055857782806) (lf 2483101701)) (node (lf 55528894275619) (lf 8043591149838238384156) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630151028807) (lf 868428) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805189808295) (lf 1130534358689366042) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385055) (lf 900818890580885556) (lf 111061680865316) (lf 385055)) (node (lf 95119232770189) (lf 8486484144393913319452) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 9150611986836148224064) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 16845979722) (lf 811059) (lf 811059))) (node (node (lf 12147990677) (lf 123151745384455) (lf 114362497499206) (lf 12147990677)) (node (lf 3557187603) (lf 819754096684089396) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 131948912394316) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 7674737322161552801800) (lf 3318163) (lf 3318163))) (node (node (lf 2214830093) (lf 117657945423896) (lf 2214830093) (lf 2214830093)) (node (lf 11732696719620923834398) (lf 8486403093894271664182) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 105785658228184424664121374) (lf 1130494775062216712) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3473717) (lf 7453205263087864905748) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221798021) (lf 3539321) (lf 107762474844186) (lf 13221798021)) (node (lf 15369412773) (lf 819740902544556060) (lf 15369412773) (lf 15369412773)) (node (lf 8486430125394151096454) (lf 131956025983066) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 1130514568150859812) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 1035927978913873974) (lf 114360350015526) (lf 2214731789)) (node (lf 4228259887) (lf 1035913684658733084) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 8486466154184659615816) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 76974940848136) (lf 8121147495) (lf 8121147495))) (node (node (lf 963853893275631750) (lf 1080981567373705302) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12148056213) (lf 900818886621462580) (lf 12148056213) (lf 12148056213)) (node (lf 1761481) (lf 8855464093750886432854) (lf 1761481) (lf 1761481)) (node (lf 3326221) (lf 6051207673089068548108) (lf 3326221) (lf 3326221))) (node (node (lf 2080595991) (lf 8265042148516679974936) (lf 2080595991) (lf 2080595991)) (node (lf 12953575601) (lf 963870382929657910) (lf 12953575601) (lf 12953575601)) (node (lf 15101321425) (lf 1130494775330652172) (lf 15101321425) (lf 15101321425)) (node (lf 3522881) (lf 107762072190996) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205143286557491204) (lf 774702708119928856) (lf 96767761055776) (lf 9740205143286557491204)) (node (lf 15503581351) (lf 8043645193033766928412) (lf 15503581351) (lf 15503581351)) (node (lf 114912455614601) (lf 136354877866086) (lf 114912455614601) (lf 114912455614601)) (node (lf 110621361578709332299202606) (lf 1130511270018580522) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879587985) (lf 15033491552) (lf 104465416306736) (lf 11879587985)) (node (lf 16040452263) (lf 105564659515436) (lf 16040452263) (lf 16040452263)) (node (lf 62127843385361) (lf 109959619362888) (lf 62127843385361) (lf 62127843385361)) (node (lf 25233924214) (lf 7305604282303086018568) (lf 25233924214) (lf 25233924214))) (node (node (lf 10268893333) (lf 1117019160485757030) (lf 10268893333) (lf 10268893333)) (node (lf 16577454263) (lf 8412697181293080428596) (lf 16577454263) (lf 16577454263)) (node (lf 6376087635) (lf 8855464095949909688410) (lf 6376087635) (lf 6376087635)) (node (lf 3490073) (lf 8191075021639542636556) (lf 3490073) (lf 3490073))) (node (node (lf 53330676293657) (lf 8486466127796380549144) (lf 53330676293657) (lf 53330676293657)) (node (lf 5570617411) (lf 1080963973644107830) (lf 5570617411) (lf 5570617411)) (node (lf 15504023779) (lf 1130500273425743892) (lf 15504023779) (lf 15504023779)) (node (lf 3244363) (lf 7453205264187376533526) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335431) (lf 3424613) (lf 7674728322658879438870) (lf 1335431)) (node (lf 6644097059) (lf 1080947480969691160) (lf 6644097059) (lf 6644097059)) (node (lf 13490495683) (lf 123158724870216) (lf 13490495683) (lf 13490495683)) (node (lf 56631493189671) (lf 1130491477735243802) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 95118293082253) (lf 1116978478823964700) (lf 130852622024736) (lf 95118293082253)) (node (lf 95669055742090) (lf 1080949679992700956) (lf 95669055742090) (lf 95669055742090)) (node (lf 981897982089117834) (lf 8486466149786613104704) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507191877809) (lf 1130534361105285182) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220629) (lf 105562176831552) (lf 111063425695806) (lf 1220629)) (node (lf 12953460909) (lf 981879283881033772) (lf 12953460909) (lf 12953460909)) (node (lf 14698602707) (lf 1035951066443415628) (lf 14698602707) (lf 14698602707)) (node (lf 17248952545) (lf 7231916385199915925512) (lf 17248952545) (lf 17248952545))) (node (node (lf 10404368998033136959498) (lf 7379472332187444281368) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953559197) (lf 126456051843126) (lf 12953559197) (lf 12953559197)) (node (lf 53332690034767) (lf 9150666050922397696102) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244331) (lf 114358605185036) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 7453205266386399789082) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 100066027552796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687883331) (lf 119861129461846) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108012517094375590) (lf 1130500274231050272) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1187979) (lf 963869285364187188) (lf 7453277330577507614758) (lf 1187979)) (node (lf 130304007577741) (lf 981870489130188828) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989323) (lf 1035933475868033088) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 1130534362313244752) (lf 2023651) (lf 2023651))) (node (node (lf 30238247673875) (lf 125353654517836) (lf 130855440597066) (lf 30238247673875)) (node (lf 12282388643) (lf 119858847760436) (lf 12282388643) (lf 12282388643)) (node (lf 12618104419007622332438) (lf 136347898544204) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3514795) (lf 8191264170624869285896) (lf 3514795) (lf 3514795))) (node (node (lf 88521223348365) (lf 126454038577176) (lf 88521223348365) (lf 88521223348365)) (node (lf 105565935550638) (lf 963870381587398710) (lf 105565935550638) (lf 105565935550638)) (node (lf 122610245099727) (lf 1130511267736879112) (lf 122610245099727) (lf 122610245099727)) (node (lf 3424567) (lf 6272631656766815633428) (lf 3424567) (lf 3424567)))) (node (node (node (lf 319495) (lf 3359103) (lf 8191264180520473935898) (lf 319495)) (node (lf 125906229436549) (lf 117658213859356) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 126458870415456) (lf 1646665) (lf 1646665)) (node (lf 62129856929839) (lf 1130534359360454692) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288473609) (lf 12885426187) (lf 96768432144426) (lf 3288473609)) (node (lf 7449468971) (lf 9150666010240467468316) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 981894677043822664) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 7453151213295266594824) (lf 8523800663) (lf 8523800663))) (node (node (lf 1253401) (lf 1008926172627337306) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 900818889976905780) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950551) (lf 1117010363385987158) (lf 16711950551) (lf 16711950551)) (node (lf 3260687) (lf 7453160222693544607756) (lf 3260687) (lf 3260687))) (node (node (lf 6375596055) (lf 9150485864056349065240) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744817) (lf 8486484158687564480566) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821457) (lf 1130512367516958732) (lf 17248821457) (lf 17248821457)) (node (lf 3195205) (lf 108861583835156) (lf 3195205) (lf 3195205)))) (node (node (node (lf 106507) (lf 900803497418096664) (lf 7305793446681575456800) (lf 106507)) (node (lf 1368229) (lf 864776897476165660) (lf 1368229) (lf 1368229)) (node (lf 13490495625) (lf 1032298) (lf 13490495625) (lf 13490495625)) (node (lf 131957436235982) (lf 1130525563669954602) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1204243) (lf 15435874315) (lf 7453376415266868084784) (lf 1204243)) (node (lf 35737416622125) (lf 123156845821996) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553901350691461298454544) (lf 981902372551442508) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2040055) (lf 7305631303900850290696) (lf 2040055) (lf 2040055))) (node (node (lf 10268893321) (lf 131948912394251) (lf 10268893321) (lf 10268893321)) (node (lf 9076653868811560468630) (lf 8486511179185817124916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 1035947769519194202) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 7453232280287582666764) (lf 3277083) (lf 3277083))) (node (node (lf 87046201075363972919787536) (lf 8855419023669752184856) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624713411) (lf 1080963974583681078) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 1130517865612050452) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 6272631657866327261206) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p38010 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee91592870d7a1b143218ec51d1e0b64383870508be4a4490591d900f637647308e7901b2131439b8db909024a4a39bc033246e01d41358745001a1ca43f1844480f74744948845f24561af436286431d8a3a3c381928300f64a2c39b8ea5811a132424d407b81be03646d5807b1d494a0e94180e701b2378a948c45f24561af4362864323a23a3c7629291252e4a749189282a53b1cdc938c4c924e11cde16c870324f61cdc07180df1b6636c46e191710c8a35ea93dc4c1098a3aa239bd2870e6e4a747544737a53e49f43cc92370e6e370c3f4927aa53f39a494ec64518e51ce63f580bd0e721d8a91bc7910f321ca439b87450fd248da94bd22b252a021c94386bd0d8a190c7628e8f05b2398473c8db9098a037c94b80ef253a033c9388e7b07ea11143f187e90e521cdc3a2879900ea000c135529da3a238949198065078e03441ad84cd04da39fc94dc79503b61cc494cc75d01794a5e383870525271aac949529585e20dd41e35293a50a39f291bd23700e94a4691586bd0d8a190c7628e8f0e0e1c14240928f8d562ca463a528d90921f9a945c45f09024a0a944c799102a1fa2941c083250e1af4362864305b21c1c38286ab25064a2493e87950e621d7463a868d1d5638c475d84c503b602f2944d2851cd54a1e02f80611ccd4a0e16c9283250b1a3463a52838e0639ac755927d098a1e6439b87e9088a111c1fa85331d66134c2e4528184d649fe10a82a29d4b038c05782d91d4a49f48eb8e3aa4fb086c1354ea581ce038c05a80af0f321cdc3f48ea523ae390a752c45f088a0fbc2408e4722e63a9293dc3f5088949e674392778c460fd42245275852a49ce15280a6a4e3021c381849aa4df0a2c16380a6a4db1c0c932526b80520a8a934c05f04d2474c10a8e7305e20a8a933d2111c7d49962a885c8a4c71c0c26084c524c33a248cb8e86a4bf178410951d18112474292ec5db0b89496e2ed8212a4b30f0c598c383078d2ca63468ebc964b2c9459486691661495e8cb8eaca4ab38b48cb8e2ea4a701c4000814aa47b48f405e523fa47e12ec6e25251812a0c2c3a8924f90b61ea2926c08d249713240685243a48602f2662c8490ee132f66628cc10cd232f2924c7070e0a1a9a923c771248b21243ae52438ebe49068c5814aa47f0b649188dc5017a1a3491ec761061e1cdc3d7523b8d1a191463d523983ae076c70c5237800a111291ac6451c2948ce04080831c4948c607380df1b8948be027922d810e029a915c2f524530dcc1e351c3810e06fc8e1522790b21db2912c05d006e03740b2922380e2488605e91cba3961d1290fc8350efd487611482a2a4370b5402f80bd239e1d741e4873107821e541ad8268a433474c1e4921786b60f0290ac087014947ae8f58790a427075c0a55211837647f28cac30b232a09a2907c8590f21483642d877aa4171c2438382cb059e022c1789206a4130b3c903c2230545481642c87e2a407216c3ad520185d60f741e151ff817a472c3c251fd8e0647ee04481a4a38b47140d780871bd147e6394874500e147de1ec83c2a3eb042c0aa51f384d247c63b988350f2d47be0a5807123db1db48f5c8590e8947a642d8766a30301148c051d9811647628f3c08723cb01140535183811a460a8f1c775043609a48f0c7370f31477e10385e6a3bb218c416c85d1059476e3cc80bd0e6e1d828e8c70323a14766178829ea3af0dd48eac3d90781474e10d8268a3a3044c0d451cf8616473605e87a7239721643ac51c98e06039c18587a70e521d6405e84b5096e46fa8e3c3ff0c2147160d581ad035e380c6f491c3809a028a8e0c703098612fc8dfceb1232e3ae241fc0c3078d1cf639e883ea37b1c0c8ddc0890351455e36a91568f870be41e147418d4e1abc2678688845b1d043e1422b845608b436847438e86217a8dcc6d70ded46de36a8718a36b1bec1a491b3909a1ece42e87b28e77213c39d87d307991d0e3a1884b0df514ee37184390a7546c608f8348a35f1b5437d51ada30e00ba8d5c6e10e3146a60fb83cea34f1f3c3ddc8610f75469635c83668f6b1ed41e7873b0fa5468e19a83488eef051c1b3473f8e7e1dda8d0c73b0f7e0d9a403c861100d0cbe42887b4863b0cbc18e80d0a33f00a40158600a33b1b9c29ec1470a79466e18481f307a120e6177829c8a1f1c54347885f10c220e2283c507018a143a8ccc4d723310d461a8810f027546662a285c0a32f02342688405093d46563c8919390b21e9a8c8c4d70aa217028c7c39d0e21463603180f1030a01f28c5c8350ee5462606480cd005d461e11282270da1461603484d108a9460e269849ea303018c07c819122ff120403e517d81e205e4105517b8d4a1abc176917989b603428bbc4cd0b8113f625a84fca2eb03c40bc820ca2e703c4031819108fe01f28b8c57522d245b2407c859101d45be3f188590ffd17962f28710a2db370c2bf8dc6892f02341ff8496a2d7132c034846f07fa115a8b4c5dd099a17128b3c06301ea11f403e44978992125a8b2c4cb08ee11528b1c25f049a00ba8b0c3a50e21457e1cf8710a2bb0bcc14f515b8df2181c8acc84d103b217440e51578df21c5c425915590c2217a8a9c6d90df5454636d86faa29f146c28e802ea29b0c1434a514b84520bbc13e42af860a0aba8a4c4ef09e634928a3c43908d1) (ReplayFast.packedGroup 6 0x1712972c7291d514b8e26184bf24614b860749296a5bf04348de52dd9be2058470452d380ca4b4a96dc6810d121a2c259923ca5b34b5496bc2f924b14b5617e807aa5a70dd40aa52d1831e0f64967c0f104154906920805f0ebe1e5c05e867104dd4b3605e92030f394aee42c879a9bab4aec6ea8dd8a597059403852c98e0639ec8cb8e78a437022c178829f05460a9410a921aa58f0f2418852c58b5e474a961c8490f294b067068df51b724afe0b1814aa57b037c06c8daaa5770ab41548e50a5731e2495bc8490e914ad63818dc3232e370294ac05f25294ace3228e68a5571c0c26084c5246339a48cb8e66a433017405e9247029d476638185330a6e1724736407b80f64aaa5c5c0e7017901ee03d8ec524561c1c38286c50d7a1a9c31d8eb70e06465c7578731a52231d2396c0df01b248c49388daa8e531c0c592462181c6037c6d9407b9d1e01ec071862107b2392a310c07b2556476410d8ec50c8a017c0428e8f05b21c1c38283c106b6474c3c9872d0f3a0a5418183070d4e330203dcec523b2191403d92ab0982021474782d90c4207440eb87290552392c6f392111c691ca610d805f052a1e6c3ce87290e5a1e9c3c992190615188610d805f05b2486c05e82a70eb21d7439487310f4e1e5493e91d30c420d6c1ae83c107920e541c683110cc22e2c6d38347241746cc37c51d9a4164764740520b9d02482c04382a500f64aac76284c1010a3a3c17882a323ee00a410a91bd2566486c0718e4aa56707440eb8e1e80f701ec70d52b18f3a493c1864dd5854e37528c6c04723194a5601a807080f74a5403d52af9cd2188c754407b80f64aaa956c85b0ea147368e6830ca55748ac73745a7a4e21aaa03dc07b0b4e1c0c95591971d6d4aae7628eaf8c463aba954c35b23a54a9e3818e231c5e188c8cb8e2c8b4f47442d38e3492fb021c4be46738e06038c0738e3b22d239aa2d3cec50b4e191403d857d0e0e1c143818672a54b3aac9368ebaa537377c9368de48ce7361433086a71b01169e8e8923300f63b1474782d924561c0c7308e2500be188c73c919724da19cc73d8e7f0982076c2bf80bd0eb21d6c3ae87290e5a1cc43d3877b0fea1e542d3929b04d20d6c1e083c906224a8e33086591b094a6e15287030c4639e48cb8e7b09821c1c3828009001a085c0cd8493091e39440d586590cd2024c6c3896f1bb21aac4b3c0ef0cf3013c05145a780be130416c80bd0eb61cb43fa87590e521e9c90d830d001a1964249407ba3a23b1474782d924561c0c03d919724da169c94a8e611cfe389473d84c7010a19cc02f926d1cfe076c33c80bd239e1d741e4873107821e541ad826c8ce7019406980e301ce037c06c8e3d1cfa36e43398dd88cf349b473f857f03b6021402f91d1054a19e405e80d301ce037c06c8e7d1b72376494b8477251519e6152808500be1d6c3ae872d0e621dec3fa879504da09ac1ad8009001a20fc1e3819b091e031c0d58093015237622d3c07b24da47447628e8f05b248ac2d386790c8a4a3c71189671cd94a3e041805f043649f414a92458f262c0642d879c92cf3b149158e8f00f6169c33c86450e061b1435e857f106718ec6bd4679810649b4381919723a201947178e691d6a076c10d84c72436034c07180e701be03647228eb31b863784339c179008a11dc03e45a7810649b4381919723a20b6415282a7055219cc3468305060e169c7178e691d6a076c02f927d098e476a2d7d2450f29169e38186451602169c02f928f12cd169e26086451602020c94d85a70e621e5493e8e6e8b4f021c381875d106602f433c81db0b4e07542d78e211c6235ac70f8ca5009e03bc10380a29603379472d8ebb010e013c4bec0ef014d19ce93691d105b22c0426086450ce620cc398879512fa39b494ec05f24f925f638387050d4e1c0c4be8d8124fa4a3e2bf8e2296030aa415382a5010649b4381919723a20b646f08e2f1cd2395c75a805f24fa013c26381db0f261e5439687310ef61d7405e80e716023aca936c4d724d92c060438703232e474471782d901de132c051926d03563ad426381db017a066407181031c8a470c6fe407ba3a23b1474782d924561c1c38286c50d7a190c94e807b010e2c0415282a7252231d435580ef24e24a3c32292851cad4a3e93d92870e0635ec33988330e621e5493e8e230afa39a2942c04f014d2c0603d929d010648ac94386bd0d8a190c8e88ec51d1e0b6438387051602388c10d927d0f261cb43ce82950c8a38bc93886ab250a38c2580c70724561af436286431d8a3a3c3828b01251d45d632d8d7e96034a7403d922b0d7a1b143218ec524e23adc38186450afa35ea03dd29d24564a1c35e86c50c8647447628e8f05b2482c03d91751602020c6eb8dd11ba649f407181cf23b545d638184b324f62c96046849a80f701ec7478ec50e0645d459284bb098e131475591691d5945d68e880d301ce037c06c8de31b564a2c2f09174964b482c94e922b0d7a1b143218e8f1d8a1c1c38292a30d562c9415492851bc52c965918b270cb62c92951d28723a20b64381916925362c061548b00a537020c6eb8dd11bca4a6c93e52a18eb221643a7529f80a2029a94ed2951d014a5e043804501454a4e32d8ad6a52331e432d8c72a5170194384928300fa05e40b981c6a5071c2402280470395)) (q (ReplayFast.packedGroup 6 0x1c0c8df53c58e063a5474d91970afe3a5a9e1d2c90afe39fa74fce7505be3a7a989d2330e06316c0cf810526254f0605e93bf8eb221643a28074a77b11940b18072a777058c0a653b980b605940a653b7833216440cf53b5824e45b471b53b39bc237a42bf93b18c8a124a9d7c7030e2615fc55f536785ba4d9a9d6c03908c601d29d5c2dd001600340cf848d05314ea68cb8eb4a74f15f462a53a58a6e48629d1c65d0cce330a93dd27b1d6212f475c53a18eb202f29cfc3cb15ed4e769b682d71ce94e6e9198e252733086c8ed52558e0612fc2619254a72f1c0c25f84c31d2e465c74a5395a72a0b8c1728e64a72b39c41708e9ea4af495c75a5393879632aa9c5c74527154e4631d845aa71f191462a51dba3b609aa9afc703098213149af535da6ba02f29c6c6451ce94e2e22b845f00e94e2609b8530908f217442386baa70f086c1528292a6c31c0c9b083af18b54e163818c08a6ef016c9bb5383a56e1eaa9c0c5451d294dfe02d8078a6fb14cc2e585c2a6f706340e35379809a02929bbc03700e14dd60b280dd05aa47ba9b9c61b0d114dc674182b31cbd254638186bd0e0a1b1c041807f010a38f46ec8e7b2592465c93885370aa6179c73e85d112a14dbe02d9222a6db0b741698e84a3f3016c8fc46358c6a1a229b5c6451d694da601980351bae4bdc6f952e38e064b8a9b3c2e51d054d961e58310a6c7174427f51ef80b6494c40a879904d2002400191eea4a7016c3a6877524a5470626391c08b5f16bc13653618e062e629afce45232e390a9aec75f26b720d43e451f9a3f21d629acc703097e130c70a91971c254d5e25f80bca6ab3a141af8e0ea6a707448fe87090e0602240d4810d03c6073407680ff03560b6c10d808302961db43b98859106a1e143af879703f602f413785cb0e0602240d4801d096619ac06885c505da47047615351820a075c041835f03324cac9a7ccc50ef9480e00780bd24061caa9a6c76105264d2e40a87a2a693394c73992078116481a9a3c37525f54d1617686888567088c159534380ca151c0ab533b83b2020499d47e190921f829a0c22305954cfe08592d2a67b1f343f542b5810e0ad414f533b876a066499cc7cb266f20543c05335a54202f2999c75b01794cc604582eea65f4c5c1e842b381160acc1504df1a57207e217fc6c50d7a0bfa6e6c033006a37c46e693191bed4cb695b8752a65704140a5532985d60f0a993c08305254c9698380bca64746f408681cca6430b9c151531f906a1e820d2c70901121c0c0d291bd021a073404791d1236e37ac0b38e068eaf1f343ab531d812a4c6e3d188150ea94c6604380ed057619e298bc84f0fa50bbe11482ef05454c5640a8734a62738643898e1ca39702f48e58072a3ff47fc0fe5307906a1d7a97ec69f0d094bee1eb83c0909f21444274e5d8ec202f2457ce2923a23842093c1271cba496471a88af1d39487674287090e061c141e483eb035206949088029021a06ac6ee8df900fe036401d80950ea2216c3d4830b05a20b4c1518e74915f474445787090e061c14383921d160630441f581a9034a4844014820705960a8c06785c50e0631fc62a8c610b423b0290ec8af0e121b2435e8707160624041bf8275243a4bea480c90118fd464e3cd9193061522be38487070116021c16588aea4ff017c8e9826924fe389297dc27f058d39760938e5ca5eb4bd41e14e5d96060c7c18a8c11078638d48e88c7f0d921af4141837f17420ebc74e42ff8c7618fc26c8684824f496417f8c7f0d8a1c1c0938e29050e38843098c6b04722d1c1c68381182224061d78ba0824f474417e8c7f0d921b1435e870705060a1c1bf8613174231ac0938c11071a39745a34127854a4bcc8e883af079a384473a8e650fa20b6c1ae87b3024d0bfe63f86c90d8a1af438392591c6a474417f8e85120230441d78ba106fe0e0413f8b471ca6184c11c8c6a92030a949798e7323a2383c74287090e0a0e0c1f58ba125fa0d7c13f8e6285ff0a9497987090e0a0bfc6088383072a0e341f58ba118fa2d1c19a92111baa08d497d4741a3660d1a17fd1d118fe1b2435e87050e0e0c1463d82ff075e2e841bf827904ea1d0217fc30305fe0a9497991d1120624047088e75260e0a9c1548e651caa377410d828b25ee0a646de8df90f3e4be40b188490e9201c2988c20707d54c3e188868b0cfd4c363458680a6171b7c2d18718a6131f0c03d5259a5ea4962983c27f050639541538e84824f0d6c98282a525e639d40418127054e0aac7428ddd051a36f407691d11c22022438181a9242200740158e4103a2489425980d1093e0bb4981ce9709823a7a979c0892605049e04482a51caa0d1c14582871b7a3a140938ddd055239d411182a0824f037c97c91d11c224bdc6fc810102c64a549798126a60b4bd41e3530385424c0601491bca5ff08541504e5d8472397297ec29107ca48446ea8ddb0556394a97dc3470f721f6442b9150824f022438192f71bf2049c0d581a4a5ef022438192f6a5f302243818033006a37746fc92f7821a06f40d352f585f20bac03d51c381d6470a8dbc16502c637bc9088dcc90bf218442f91b6a5e71d9c42d8746a2db38943228e2e964345b46d84b1b964216ac58d52f18d5e1a12977c6c50d7a4bb631f8688a5d7133c06852e985a60b5473052e789b6) (q (ReplayFast.packedGroup 6 0x1cc002803527f6380c3118df2a9170334064870302ae5216015849c9b9b03342bd819700b61c24a42815702be05d403981c7006e3732a04c08103b2016c05e875b10b61dec06780c90af6065c98993d127e60a8c29b82152852382a3f5c75d10921f9c0648465096e016c38194088eaf076406780cd019212dc040805b29161d5c29987eb017a0b741708e6d1cc214dc1518e0b00524f560be81568fd71d5ca4580cf08ca12dc3ac875b0eba216442d88490ffe1dec3f3948327f6186c340868b09fe52242e5817d018a0f94109475789aa076406780c908ca12dc040805b291a02f416e82e127aa39841fa82b5053e110c6eb82a50fd612943ab9404a91b016c3ad875d10b621243bd87e72906110aa45c4d503b212dc26f857b0102016c38187050bce522c05e82dd05c24f547368e611c760ad42e88dd7094a343aa45c465096e15ec02d875b0eba216c424877b0fce520c2218533290e522676085371c35521e06694850306055aa42c1d9010203fc0cf548383b215ec04094818016067a96bd2d71d8951fe05e9247029951f6382870725e30be4978547b8e0651ea977c42f25dd51ee74c91691c8151de17b9476a8f3119425b805b28ee0b4417c82f31cea399410d947908860fb41fa94751d2d51e63f187e910b220543ff879909fe09ac345861b0cfd0df61be83c6a8ef12dc34286890d1645be30d916ea867131421787030b9214cc2e2805b28660fb41fa9475255e512422354758e0651ce046849ea867131438185c90a66171402d84490c4650ca8b7c44722de13faa20c75d10921f9c3ac88590ffe119402d870307ea4fe422186230a66398c2e1868d288151c634691cca8df0b641718e62a8db30dc61e946b8cd230d2400c03307ea129404b87530ea2212442d87e710024df2a34c35f0c8a2e82a33c4cd09ae3aaaa32c06705d20342a09ceb31d7e1914a0954638e0638fc8b48e8aa8c31c0ca2f91691c7a0ad46e9545f9bc60ad473e54459d060ad46f452ed8d8a1af49765413885e1b1435e94131cd515ee2bd870328765112a2ec7050e0e137c25d91bf28b70bdc97854598a8a3aa231ac2f70c69515e1e58c10a8ab1b1435e82ed0d1250bc31f54478e0612cc2e284bd096e511aa29c703289617242a28eb0a8a34a9470b544f80b64f62a26ceb124da3872a0cc1d9010250629edc05b27b5512e26b84db1d61512623294478bae3acaa22c57d1d6d510e02d800500e951062e584fea7334abc9cc52ed85da4bb2a1fc5d71d7d50f626684db1d7d4df602d870308ca110c9be84f8a8770234a1b5439811a1c0ca1bc4d3093550d6381942d1ccd50ce2eb8e6aa8630fd4045805b017a1d7442487e70e06188c22485330b92033c151821523b550be381942d89ae50ae2a285c8a853016ca0b542785ca02040ec805b017a1d7442487e70e0639ec73094291cf249b426b94271c1950a602d870307ea188c22493f90a6639f426685c8a84f1724082835f0a6648629b8c5d70b890bbe3ae88490f2a1d6442c87451d06022c1778e7107524e5402d937105ce085c9bb82a304d2057c00f802906b60d7c0aa8e1ca6e74dcca0dd3311d014dce38184db0b92506ca0e93730a8a508aa12c35f23dd508ea108ea91cf212d49eb8eaaa84310bc25e84b71cf64f5c759541d85ae0b847315373a836136c0ec808100b602f43ae88490fce1e54a0e94211cf24a041799372a8431c0c26d85c90a660764040926d283e3984a0c8e0ca83f1c1438382f30d0a4f7c357528180b6399c73c808b05e64a02a0ec70309b6172429985c500b64f541fa84490886186c232868905e6175c73e53d5885e39ec9eb93d4a8371c0c26d85c90d8a1af417686890a8a18faa0cc10506be48622bdc57b1d81505e31191daa82b19a463d54138c8650463118c72856b0b9c15a540b853200240cc4675a8161a3433a940f811a016c3818465280e1964a075407811a1c0ca03540f89fe1674a045407a80e4feaa06c35b078d4f860468703099203ec9f0849ea817016c232808d0e0616aca04c443280f0fb424e53ad80b63ac49d68ea6a80b00cc04c540382f6497a9c5c05b01160bbc1518e69003e00b410a822305c6395c05e80370eb2476c42c861b27164abaa00c05b23a54ffe95b879ea7fb135439453f9896a016c1fa93f8a7f7016c9fcc46508894fde8e98791246e4fd642c861b0f4e4f8c340529f854a4a7a9f9c05b05de0a8c736822305c24efc72d53f181be03546ed53ef8ffe13ea9f6c5d111f54fae26786850d3e4f7c9f593ed01a2019c03492eea7db3a24384870727d94f7e04582a3003e4f7a9f6c0871bc20b2c15488a6a7d73a2473d83a90e121c1438380f901de39141f5939f9bc20b2c154939ea7bf1c24383808b053e0a8c068822327bd4fa625c80e100b6119427f859d088d4f9e221807327cb14cc0af8156a7c71a2c18853e1804203429efc0ef059d4f7604582f3054600b438184d5093d4f6e34493d98c36476a9eac05b1cf63acc04582ef05e603849ea53d7899e1b1435e808b05de0bcc97653d585461194734822305c2395c9dfc0bd006e4efa9e9c6850c6a3a1c34f8eaaa7a33b0c29b8e1ca79f3874082819e890f121c61753cd9c2238549d593b0a7971c4c9b551c59c9a4714152819f00120a4a9e4c76301794f1e70c857f1c293a7e9b38e9ea37f) (ReplayFast.packedGroup 6 0x11346e69395017a1d7c41a88130af61c0c8e2842f232e0bbc2dc8c552796316a2dcc703232e10bc03481d90102124c2dc92c905ce4e2a249cebb1cfe03ec24945b980d202040ec8dcd0af61c0c36286bd0e2616e44b7853326fa03441738e7d2702117c9c853818af61c0c23a8ce4a6fb065c38480fb01da03dca2f8e47039206bc9d742ef83b2020402d80bd0eb6216c3fa879d0ef615ec3818ebf05de46fc07d821b2756123c479819d0526024c0d582a5015237a28e2d395000a15ec38186c50d7a190c9898ddf0eb6216c3ce877b03b215ec0408ebf05de03ec10d819d033e0a4c8e28103054a380c0d991c31bd1373697682ed0d0a01a434f83271cd639f4170821b27b51136002857b0e0611349ca8dcd270e132c75d8ea11d7d373636286bd085e190c737857b0e0637346efc62318a537360ec808100b602f43ad885b0fea1e743bd857b1d7e0bbc2648eb709234eac0ce8597091d113600284cf1d7900162268491000a3994226857b0e0637342e485c528aa14cc2e58ec527021c0c36286bd085e119422386230c861f8c6bf8d7b10b2196c3ff84fe9b9b15ec04084d709b6134c74a8ec51d2e188c1fa93f91bbe1f943abc85b0fe900162268005092312cc25b84bb096a51548df4005889a1c0c00285c928aa4e542a284908927022c17380d089231c0c2e4853328aa02040ec805b017a1d7442487e7088e399ca0c85471c25111e02d8465088d00160ec844d0af6020402d84d709b6134c9ca80bd0eb21d6c3ae885910b621243ff87f50fce00147338e691ce20fd4a48937c800b02040ec805b017a1d6c42d87f50f3a1d6442c874f09a6135c06780c90af6124c232944b1d521d5c248848f0c8a00146e644938102076402d80bd0eb6216c3fa879d0eb221643a286bd09b61b1426b864309a603342bd84931d521d5ca21848e892702040ec805b017a1d7442487e70eb6216c3bd875910b21d142bd8703033e314c07f800b00020414311844300e64f9470e444d892639dc2268e9c9cef1c0c25c84b524ad113622684930af61c0c9f99395262639dc9ecce6d1d4239c273bc703232e02040ec805b017a1d6c42d87f50af639dc9ec949318b652640ec80810af61d6c42d877b033e03fc034948b279e05f4a4ac54b02ad524e3af883510261d6c42d87f503b215ec040949705dd4f6622f80690102076402d83ed001a4f6422b4e778e06465c3ad885b0fea1dec3ac88590e8a07642bd808100b6524c73b8c5b033a067c0d5800100e6057ca4a9499a7625262a4ad49d291539de381919700d21d7c41a88130eb6216c3fa81d90af6020417794950e2616dc6728e7705ce4e2c193848f09e2361a73bd2c9091e11c42508e76a93b03dc9ea53f38e064bb4176868900d2465c30d93f31cde07642bd808100b61c0c17080bd0eb6216c3fa8eb7091e12946f388f3293703b4068548180b602f43ac88590e8a01d400191daa7e74fcc737432781160a7c19380d0a7e700340ec808100b60b848ed444d892615ec040805b0e06032406784b3089a3a6c74a81db232e136474b93951d8a02f43ac875b10b2216c3a787f51bbe00149f98e750c8a128c24853f3856a0a7c6ee82a5094a02626efd3b1091e39d425282b51bb9113625984930af6020402d870303b2377c9ca80bd0eb61d7c42d88350fea204c9c39197089a4fcca4094972762316ca4cc7131d69525e38194950e2616dc2768d1aa92b3ad473f848f056a12946f254818926016c2bd8ddf096602040ec9395017a1d6c42d877b29014fce3ad885b0f3a1dec0ec8081237e0bbc9d59494889b1c0c8cb875b10b61fd426f857b0e0a1c1ca49949527e61c4c6c28ce5089a35fc32c86a51b0d4fce0ec84b3019e03242bd808127e552563ad885b0fea1dec0ec84b3018a03242bd8081237e123c25084a5033a3a9c6f481ab00a202929f9d3f31d6a4ec473f45b98e2616e2a49c75910b21d14a2153d587ca082a9c3c57b26271c0c7568eb11d431c4c62d4ddf83b212cc06780c90102135426c8ea91cce0b8405e87590eb6216442d874f0ef61e743fa8757091e00149d58dcd9cf20ad414f8ddf054a02623abc2e1018a032404084a1094a3a846ef82b500a239e49c380a6892715ec040805b0e061b1435e842f096e11943ab92ed272a190c2498e9b1cca3b140ed8623017a35fc6bd87590eba196c42c88490ffe1f9c27f85a3088d124e217875725da4e5423284b70af602040cb805b0e06076405e875b0eba216c424877b0fce111c299849301ee3734046849f004200ac06882e727aa4c4a6e6c75d10921f9c3ad885b0fea1af421786c50c8612dc2bd80811b9a4fec76292af0c46123ca48d3b1094a523e73082b51bad373638183f5087e3ad475c87131afd124e02d84b708ca10bc976875d10921f9c223875b10b61fd43bd875910b21ffc3a281d90d7a1b14321870329162c9426f87050bce119425b842f0af602046e693fb255e188c2498e6d1c7619649b1548b89be1c142f3857b0e063b0c72694098ba2313a6e6c57b0102016c381800500160fd421f8073033639140f78d68888f10bc221844707da0fd4a3a92af1d711d5e3ab8e9c8fd7377415a8e748eaf119425b842f09be0bf4040805b03b21d5c9ca84dd017a1d643ad875d10b2216c42487450ef61f9c3f5853328123734a45815f02e2)))) (q (q (ReplayFast.packedGroup 6 0x2f43ad885b0ef61e743fa93ab0946123a72ac4df00f20c4c381916f1caa07640eb93911d2a45d69328e109cab01e426f831322de0014040805b22ea3994a0f82d51cea086ca2786890cfe031c061868b239a0a9415482a71bba4a1472a517589be001438287070d5e020402d84df00f20c4c16b80bd0eb6216c3fa877b0eb221643a2916f0af61c0c33f9239033e315c005800909de513c2479230a2df15ec040805b0192033c26d84d92722399c74a82e1017a1d643ae885910921e9c3ca916f0c361a0434591cd06220a949b0829f06b6474c73c516f9cce016c93e92808627001404087050e0e3a1474381d909b2507c31a8e731cc6507410d944f0d5e19fa03cc4df000a15ec38186c50d7a1c14383842f06261aac03c922b1d8a190c9d7929f1cc6188c05bd1751af501e626f80050e0a1c1c18986ab016e11942bd805b0e0648a403c93911d8a17242e2868d275e14cc2e5916e80f30c4c03c933127b501e626f80050e0a1c1c18986ab016e10bc2bd808100b61b1435e93950c8601e405e81d91d8a4ebc7424079885e1af43628643272a137c38287070d56119438187590eba216442487450fce1e5422385330b924e2c9d793d100ca01e29d7c68d253d01e6299805b1ce24f4403a80790006057c134835b02b54e2e21786bd0d8a190c3818e851cc63a4474692f18e26188c6bf4313816e137c00287050e0e4bc400284df016e13ec381831303b24e442e485c50a66172ca3c44fb8e0a1c1ca2d431388ca0014040805b06264db427d4313800a0c4c9ec941d05aa39929a4c08100b613ee05e875b10b61dec3ac88590e8a4f2a189c0051d0a39cc9ee82f3293102de26f80050af61c0c3828707016e4cc4189922b0d5648a427d81d927223b1473a84d30d1a4c3674b86451b0113ee2bd8005016e4cc4189922b09be1c1438386ab24523a7c232808100b602f43ac88590ffe3b1434684ff0b2613ea91cc57b0102016c9d752298e063a4462a8c5b06fb196c62b4313816e033c26d831327220df491c4313816e033c9148312a4d33a3429b8e0e8627135406784df000a020402d87050e0e0c4c9b6938aa32b06ac052431389aa02dc99880cf09be0014040805b0e0a1c1c73a8e7305ae4e2a05bc465085e137c002857b0d8a1af43828707016e1aac3218313232a0764762929f0d1a49a4742529f8e06361c6c086691af949a602d8e6324d2188c91b5195800a02dc03d8005016e0c4c040805b017a10bc35e86c50c86137c38287070d56119494f91951cda39c42699441255e1cc294fc005062615ec8ca8e651d4239c28cac0812902188c76247e39d0a3a847484313a8de3b1205bc0cf08ca001402d84db062602dc0ed93911cda3a341e183c707920d6c3f193f71cfd1f8e06780c905460a7c10a82a523290c4e26d80cf000a020402d929f078e0d6c1898e6d1d1a0b5405e92c527e90c4e002831305221f8c97482db1cc51f8e18980cf253e0f1c1ad84d50102016c05e875d10921e543f194011cd11f8e040805b017a1d7442487e70eb221643ff84650af60fd49fc84430c3614cc340868b09fe172c9f24313819e4a7c1e183c909aa032423280050102016c9df82a3053e00a410a8223054a4fd49a482d51cd2393c01b80750e8a1d2442c88490fc61eac9fc83130c364c329a4c0cf019a0014040805b1d124d241fa803700ea1d1442c87e30e4e110c00785330a6e040c7078df702ee055a9fac0cf019211941e183c9277e0a7c152805b017a1d744248795239e49a606783c706b603249348e62a77f016c7398e6105aa02f4a4093f50eb14a7e26d8ec109aa033c0648465000a020402d929f291a0a8c11194991cca3a1472a82d5277d526626f80050102016c3828707283a4e2e05e938b292f186c9c6c6af0d014a7e26a80c5019e032423280050102016c9b680bd0eb24e2c42c861b0ffe1a0434584ff09f64e3474b8e85094a12848e68ddd253e3a4aa46c0050af6020402d8e731cea0b5c05e875b291a216c29985370ef6521c70654938e523aca972c4b3096e12ec25a91bf0c6a4b92a33d46728ee522ca488ea1271d524674c84cb1d29522ea3b8ebf09963ac2a41ce7d099639e2a3bc4cf09b23aaaa21c0bd0eae1d6aa1fc4db099e3aea9c7c7031d5a39fc7619197271e3ad2a19c46500b61c0c2e485c50a66172ca3b53fb894a24d29f9c3f527614f963818c5b189e168c61f4ea18e063a829edce9f27b3020402d80bd0eb6216c3bd875910b21d1423293cb8af64ebe0cf800100e94ea62e685b6a72307640ed8e9aa71b15ec381948d0b46316a002c28300094e2e3ae88490fce1d6c42d877b27f24feca418e96800b4df40025381800601c29bec2eb238b0f5c1e145af8b5e02f26e6c2db23a51136381808b271a25aa177c2ed25f9001674e80050af61c0c17784b3089a1724a2a85450b731c0c2598b2524f51136381844d23823b0c26284c127524c4a226c4b30e064bb41768685232e1a7c75d84bf1d650bbe0ec80050102016c177844d28aa4e5405e875d10921f9c2dc9433286a0bbc002844d03b2020402d9455272a02f43ae88490fce16e4a1987030b8a1724299859b2832175ca2845b98e0650fc2e2444d8af61c0c36286bd099a135c26d943d28ce39ac3218dde85df0764002857b01021c0c2268dcd27b20764040805b000a) (ReplayFast.packedGroup 6 0xa4c15282a9054e378c26780d101de379a6f1cdff1bc6396427d8053018a028a05bc0792462020402d8e4f272a02f43ac875b0eba216442d88490e8a1dec3ca80b71d6215ec03c829128ce4e543818c550e5245bc8bad2b31ce145be03c9231010215ec0cf800101fe1c0c4778c5b00b6474c93e807106b649940af8155279d3ac605b80792462020402d8e4f272a02f43af883510261d6442c8745000a15ec7588e991d2a524473a806927be030c8b7916b1d2600e403a845f08b6142429985450b9616d474d516f8d8a1af431d4eb1816e393c002857b0e0a1c1c7588e71286a45bc7364eb1816e01e4918808100b6393c9ca8e9f000a15ec38187050e0e48ac930808b22ea48a406580cf0c363ac49328d850cb21a9c6c352658e0619a462a4eb19d3e020402d80bd0eb221643a28eb1250201d422f92c508b5498605b8e4f1d3e01e4002857b0e121c0c38282fb1d064b2473c9467090a01a4a13938f0e2625bc06880f907d64e4c71e522b8e061c143838e7d0d563afc914861b25464a7a914c08b017a1d6442c87a70b5e476c1ad821526c20a848dfc2a5061545d604591751d3d02de03c92310102016c7279395017a1d6c42d879d0ef61d6442c87451d3e00142bd842f237e02dc35e86c50c8615ec040870318aa316c479819f033a314c0048103035619a41498e03275a0a9415480551bd239be07780a2816f1af472786c5085e190c9ca807924623a7c2bd808100b61c0c05b8e651cea3b1404586231af6476c6bf82150cb6377e15082a5239902de737857b00f2393c35e86c5085e190c918808100b64e5405e875d10921e543ac88590f4e3a7c6ef808b016e1a2c8e68311054a4d84150835b042a09a205bc6bd0d8a10bc321857b0e063b1431180b7253d377e3818ddf1d0545d61519175053d46fe35e86c5085e190c38187050e0e39ac3558ebf0c4602dc6be4e4f80f248c4002922b237e4db49148e9d0102016c05e875b10b61e743bd807928ee3a7c2bd870318b623cc0cf819d001206ac14982a505520a9c727923980b602f43ae88490f2a1d6442c87a723a6513c1d7930ea45301e4918808100b600148df936d017a1d7442487950eb221643d3922b28ee3a7c2bd8e6b1d32086c8e9944f06b619fc9b093e2a37f01e4918922b28ee00148df941f1ce946fe8df8079246248aca3b8e9f000a15ec040805b0d921af416b80bd0eb221643d3941f2692117c914868b06224d941e493611c7a0dfc07c9402a45301e4a3b9228a46307640e7947b272148ae9159231000a4db474f857b0102016c38180bd0eb6216c3bd879d247223cc0cf819d001206ac14982a505520a9c727cdd712ce393a91cc75d10921e543ac88590f4e133c02d91d324fa0d6c30d867f0d160c449b08e9ca46301e475e522b885e46fc9eb8e80a4531a14061850aa37f3a7c03c8e6b1cfa3a64170808b05e60a8c14f81d922eb08541529230a2df1c4c35387031b0a1b1435e8ea79b0e196431d8d7e9d3f00147474079800a15ec38186c90d7a137c03c84b3096e12ec25a8e77237e5174a3e8ea7232e49b474b8e9f1cd13a9e25b84b51cee50e47544e9f86fe385472ac35f17310c4e381926080f30014189807b09be0014382870706261aac2bd87031caa49941898ea726623a7c040805b0af601e426f80050e0a1c1c3558e55250a076405e875b10b61fd43ce877b0eb221643a2870324513a9e91c8e5509be0014382870706261aac03c857b0e0645bc75381d903ae45d49c84ea786264e5472a84df000a1c1438386ab00f215ec040805b1d4e3b1473292850d1a4ebc045861b239a476c15292fe9d4f0c4c72a84df000a1c1438386ab0af61c0c932922b01160c4c9ca808100b602f43ac88590e8a15ec03c84df000a1c1438386ab1caa45bc03492391ce24a0403a845f08ce3a9c1fe8455258b14cc2a594191c394a06040805b017a1d6c42d877b0af600c400080030066066c9188de903560a94055522b86264e54040805b017a1d6c42d87f50f3a1dec381857b00f2137c00287050e0e1aac72a916f232e48e491585c9286a514ca1385510a6650649e652399caa137c00287050e0e0c4c35580790af648e49988e9f250a076494052858e063b1474a8e750d1a465c98652818102016c05e875b10b61fd43ce877b0eb221643a2933109be0014382870706261aac03c857b0e064a0426b938f1d4248a2940c7031d6249963468c56a473395426f80050e0a1c1c18986ab00f215ec8b784d727221c0c2bd80790626137c00287050e0e1aac72a916f232e4e5406780c90102016c91c8ec51d2e1a346c091cd0c8a0a9414f8e74a47315ec03c831309be001438287070d5645bc26b80cf019248ac151829f042a0a949188e71243639b2918c08100b602f43ae88490f2a15ec8e7826906b64d82915c08100b602f43ad885b0fea1e743bd875910b21d1426f80050e0a1c1c18986ab00f215ec381938f243648a68df8e83275648e462b84ef091d486e381868d0e26361a8b7c6c50d7a3ac432193ae9cab137c00287050e0e0c4c355857b24510c4e03c84df06260be41e38373000a3954a3e82f9078e0d6c040805b09b613647338ead05aa076c90d80bd258a39e272ace8709b251f2189c07909be00142bd808100b60c4c72a933109f64e7426d84d509b24e447548e951cf2)) (q (ReplayFast.packedGroup 6 0x1ca68e881a91c2a03fc1af93a489270bbc17680050e121c0c3948493266239f471292e5011247f40d4810d10665194421c0ed01ee0732419c0051c4a47447068703011206a40868df502c600d4093805b09aa136c26c84871cfe15ec3f5c48d0fc7119429b807308861ce6902874485df133c17745b9800a1c0c7148e750173022405c449385da124c976868500d20c9c74044938e520bb400280c909aa136c26c84930af6121c05a82e10b711ca606a80e128bd16e625982ed016e3af22bdc0050e0638b405c8e78892700143818e2301723982243c0050e0638bc73d80b9a4d606a205bc005024e122405840b583ba078470c91d11c6502c6042846500b601bc05e861b0eb21a0442c868b27dd01be02d80850e724fe2002c00501ba037c03780b11c7e01ec17c91f681634df4037c00501c2037c06e857b00de02c4a3187e31d1902c674e857b000a037c06a80e100de02c405b82e927c202d4069870318aa23cca3284cd01723a849b540b980de3b1205bc0b50af6001406f80d501c201bc05880d30e061b1435e80b71bba3b1404392711d2e19146c289690172132c068831b1b02198441940b99cca3b1438186c50d7a190c74a86231af502de05a82910af6001406f80d501c201bc05880dd0e06315405b842f232e02e47508645271e45a472240b98e060014069857b11e623bc06e80e100de037c06a80b10172034418d831918ae3024349844d90861f643eb83d0816f1c0c2bd806f18b6315436286bd016d02e63818c5b18aa1b1435e84cb016f190c62986691d8902d600280df1d1e001406a87eb2836001406a948f01ba0384a30806f288a15ec06987030d8a1af405a80b7262601a424987131b0a25bc068831b1d4d02de38186c50d7a10bc311864312ca35fc3898492816b15ec00280df01aa038403780b10e061b1435e84cb0c864e1c3118d7f0e263b02058c7031d163a6475f945f1d42315475d86451d66134ca49406f800a037c069857b0e0602dc26782ef27e23a1404388ef01a20bdc731806f1d0e02e49158b990e524d52037c0b7099e0bbc00280df01a64fc404387030af63a1447780d105ee398c9388e89016a02c4040805b07ea02e49158b9926aa0e4c0ad89b902aa14cc03780ff0886067c90687e4817302dc26782ef000a038406f844d0af61c0c06993f1010e23bc06882f71cc6037471f80b10166020402d86c90d7a0d6c1bf91d3070605ec9308798816f001403cc0e11d790016002807900f60df403cc0b7000a15ec38487030e0a01e48e08e591cde02e462a8c5b0cde3b0c8b483eb1c9a08261e58c08817302dc03c87032606465c2dc40799c9e02dc2598079017218d417b93fd04123a5425e8e9684134ff42bd870327d6121c62a40b9816e12cc381925701724e5c74d942b1d2902e692b8079245200142bd87090e061b2435e8705017245a41f5922b18120dfc1e5926d1c8502e610487030af6393c477925700f248a405b8e6d1d5a02e45cc922b06be3864394c3930177152c0ad40b98af61c0c73680b90176020402d835b23a60e0c1c48799181220541e587811c92067407c85a58356082a104c0b70966495c394857b0e06316c05b85a5189e16c461f84bf25c623bc00287090e0a3aa49318b9924560d7c1f5820704120e349ac8a6113722cfc0aa8125021637f2931c6c90d7a152c1bf5261902a082c3c081ab0339495e03c92291c9e02dc26184bd000a15ec92b9439288d495e14887090e061c1c75a927105963794918c2a915f901e605b84b300f200142bd87030d921af474c84fb1cd648c475591971d6612fca2892a506be0dfc5cc5231816e01e425e84c31d6650e475d5229816e12cc03c800524520bdc9e993fd097a3a22914c0051d0a01e474580b70af61c2438186c90d7a1c149148e87062612fc746916924da0fac1bf922ba6c24e12914c0b7000a12f42618e8928723a32727c0b7096600142bd87090e061c1472791c11cb239bc74f84c509823ac48b485b907d64d7c8cb8e9722df0f2c9c24eb18e06495a74fc70326e23b0a737c0b700f21c0c75f84c10b72465c7594e59a4c63a42727c0b7000a378c73a8e4f2592121425f93731cfd393e2619421287239fa6f1c4b3283d11367458e7305e64f7a05bc005016e01ec05b837d8cae4b5a05bce9f00f200142bd808100b61c0c91880b726624e7405e875b10b61dec3ce87f51bc6393c72c837d1d323b1474a91971d2e113432293b1001600340cd829503560a941548ddd01de02a21bed467273a48c4040870318aa23cc0cf819d06fa0024081810503560a4c15282a9054e1ca473793cd1d4219149c7926d1d5139667278de300f248c4040805b1d3e001405b9331273a02f43ad885b0fea15ec3818e591d323b149f98ea51d2d39667278de300f248c4040805b1d3e001405b9331273a02f43ae88490fce1d6c42d87f50f3a1dec2bd870318aa316c479819f033a002c004810303560a4c15282a9054e0df472c8e6f1d4219a476084490a661722737ce031bd2397c0298e6e9cb31c0c2bd88f318b6020406284cd09923b049d987130146380c0298e5e86fb1c0c62d8c550e0a1c1c355837d1d7d393ea0d80b69bc701e4918808100b63a7c00280b726624e7405e875b10b61e743bd941b05ee019c03c80050af6020438188f3033e067400481030356) (q (ReplayFast.packedGroup 6 0x388c717857b0c460fd415984491c421fa410b88150f3209aa223c6bd016e1b142178643272a13f4002805b0e0602d42238485011a127c01583ed07fe46f47158e371c664a9c23184c50e2611144bd87e710921d7405e80d500f249c46e844478d7a02dc362842f0c864e5427e8005024e1b24363927b088e25a48e8849b06fe154c1738729010645d432292af1d6a38543898e76a2eb1c0c04481a901fe474400280b51c3a4f44738835f243245b606e80d5187d25a635e86c5085e190c0028e311c6e388c719857b01f61c4c311808b05ce25e40684447816e10bc93d8005016a4e5427e812700b61c0c36486bd01c245b404491d10352126c1bf80ff021a0b9c3948969010602f43ae88490fce1dc42238ea70a6e48d28b6c0e1085e49ec0028e371c4638bc311806e89371c24381849a8af700149da44fd8506001427e8ead016a033c06480b7024e1c0c9ca857b291645b48e881a9005203fc08682a3290619148ba919727c23aaa8bac48700f2132c754516d9c62132c7164ead819e032400281270e061334a1e84d31c623acc0d4864500520a8c73e457b8d7a02dc362842f0c8613f406780050d8e15ec9f08ebf1c6239ac75d862323a21c4c70b85531cef14dc6ae457b800a02d405b9395019e032409387030d921af42bd91d103520dfc01480ff021a0a8c24380dd01aa1ca461f86451c8a48446f047298d7a1b1421786431cfe1cdc394457b8966033c0648005024e38dc7118e2f22da021415a82a31ba2085406a942889fb0a0c00284fd0af602d405b93951ced15ee06780c9000a049ca25942f09a615ec3228ea89cef038425980cf0192016c3818e7723a206a401480ff021a0a8c2438485232e4b247338e131bf6020c1af81632485121e2598005024e016c2438083017a1d7442487711d4e19147348e1518a637f2753c05b1c3a380c6298e70890f12cc06780c900b601ac2438e611c1a02141af80bd248e4b0273bc0e10966033c0648005024e016c3818e2d1c6e465c8b68e2f05660ad414f80851c42374415280bd006e129495080988fc7119407084b3019e032402d806f090e38546fe8083006a058c8e544fd816e13f414184dd819e032438181a900520a8c08680ff23a2001409386c90d7a0dfc26e84d30fc639be0ee8e1d1c2a393e3228e0c8fc74d9c07084b3000a049c02d87e30e6e020c05e875d10921dc48ba805b0c4638747018c5386be4afa3f1c42f0d7a1b1432180e10966033c064805b00de3ae473484871c2a37f410d80830fc5137621780c90e0606a401584df093a137261fce4d242237a24b4c005016a10bc35e86c50c864d9c02d8ec31cfe39b470c8e010106188c10d87e386be058c9208bf48e6f3a0c3118e608e533a0c7308e0d0e260d7c5fa44fd81c212cc002812700b638dc17284fd266248cc8b684d3016a38cc05e87130eb21d743af8859109220d43ff87e71026503c9d444fd800a38dc172846501c212cc0938e230c4613f48b684d3092513f6002805b056a1cdc6e84493800a38dc7118623085e1af4362864305ca038426f84b300b602d426e8e330e2625ec05e875d10921f9ca0340b7800a1c2438182ed05de01e405b8e291d3202248fe81a9003a04342498005115e38a43818089035204346fc816325f2016c25984d509b6136474b8e9b1d2a0fd43f140b785de0bb400287090e061ca427e8729016e00144b78c3f12d24bb4629942f1ced25a617689690d09314e17687290d0a1a2430d80b705de01e4002805b0d921af49768069285e0c9c18e80b524560dfc8e88e2305c24e6a61fc2ed0d0a10bc4b492ec92df1c0c0448087011a37449fd8e2e92d30cb4a324729816e0bbc00287030d7a1b1c26d84d912d21ca4718943f23a225bc70b4969800a136c05a84d909660324177807905da016c2bd808305ba02f43ac88590e8a25a24b7c5530a6e30fa394c2830e5120ce29b93ba8e53001426d80b509aa12cc06482ef00f20bb438188331cd2121c7178eb505c2020c3944833800a136c05a84b301920bb438187eb23a206a401482a310660b74421c2e11cc120ce1fa808508ca0bbc03c805b017a1d7442487e72912110a3f5c0051c6902de177807905da00143848703016e38a474c808923fa06a400e810d092600144578e290e0602240d4810d1bf2058c97c812700b612cc26a84db09b23a5c74d87eb1d2902de177807905da00143848703106602dc27ece31093702248fe81a9003a0434249c84301a102de1778079106600143848703016e124c31a8e2d011247f40d49465021a210a249c2ef00f220cc00281270e064bb48cb8493011238bc24488ea89271c0c177807910664bb48cb8069016e0bb4342849305ba020c002805b28aa034405a8e7701ee02f43ac88590ffe3adc34582ef00f20014093848909fa3b042e88e4a816f0bb4177807910661a1434586890c36124c16e8083000a016c381842f096e4bb4a1980b5017a02dc3ac875d10b221243ff87e727d238cc75a8089093520ce00284db016a136426a84b30192124c16e808305de0bb402d8703017a1d643ae885910921d143b88969106638c4a1f91d10352385c07f810d0a6e4eec6ff4969800a016c3818e2d23a206a4709810d1bf6259601a88ef82c601c2419c00500b61c0c05b8e2f1d6a47440d48e1501fe043429b93bb1bf9) (ReplayFast.packedGroup 6 0x6949bb80711c4200c401c8223005e0ff471541a580d2057ca4a407980de02dc002812700f24cc42bd91d10936121c737857b0e0602240d4810d23a24d9c217927b00b613f40d28e7b1c2a37f4041803502c602f43ac88590e8a01cc23294491d5a17120d2c703011206a407f91d126ce0014093805b010a1ca405e875d10921dc422385c90b8a14cc2ed81a50299111e9b3805b010a02f43ac88590f0a1d14002812723a21ca43818089035204348fe81ab099a3ab422388010c8a46dc61f83cb03f113f62bd8703011206a408680ff23a210bc93d8005024e016c27e8085017a1d7442487710e521fac32293d12776380a3f5c05b1bea20cc73f47299c9e387227ec05b1cf638546fe8eb50106058c29b947e890f3a2473986451d2101e603780050fd6474403c80b50fc613747564079816e01bc9ca87eb0e0602240d4810d01fe00a48e8849b085e49ec17480790b9217142ed855d0bae15840d289b308ca512475f8e6b010a50c473b407980de4e5405b87eb0112474424d8703035200a407f810d05d210bc93d805b12aa02f43ae88490ee213f403780b7272a1fac8e889550e0602240d480ff0d921af41bf849b085e49ec03c848725e60a9439449558d8e1af421785530d8a190c0428eb91c2a3ad4957853712a91ca621786bd0d8a190c02d9175239a188c94844879d124d547079269010a486203cc7eb0112474424d8703035200a407f810d05d210bc93d805b00f21ca44bd808327310ba606782a3090d01be05b80050e0601bc6ff82e900ce13ec17b86351c5a02248fe81a901a2043475842e99bfe01bc05b8ebd23a21f8c05b806f1bfe3af404491d123fa126c38181a9003a04346fd82f301fe507402d8dd10b9214cc70c8e611c1637cc734808302c605343b6877310b220d43a2875f05d202f270cc06f0e0637442e280b71bfe3af404491d1093606a400e810d0056507438287071c3219fc4b484572397140c3574e1980de1c0c6e885c90a6602dc6ff8ebd011247448fe849b035200740868dfb05e603fca0e805b0c36472c93e808304361e64a2788150e9a1dd41748e151c030d7c0a742e98d921af41bf80b7000a049c38487030e0a12d424582e9245645a41f54dd1816e01bc6ff8ebd011247448fe849b0e0606a400e810d1bf60bcca0e805b1ba239849b48e0b1be639b4041816325c6488a6e8c0b700de37fc75e808923a247f424d8703035200740868dfb05e600aca0e91cb12d238647008dd09c3319fc382870708ae11d43574e018436020c02d861b289e49f425f87991c32380440a835f02c6494a6fdc7050e0e1a140688eb10d5d25a670989691bf53ac63848eb0a39737d44b48e0c9d7b507400287031c5e38b4711942b000a507c712821b010a389c06f8703016a38cc92a92390af2316a6ffc06f016e1c2438187eb011247f40d4801d021a37fc27d82f701a23ac607c80ef039937fe03787eb23a21f8c05b849b0e0602240d4810d283a4bbc17980791bd739a46e8ce151bfa25a61af816323dd1f8e002870303ba074c05a925d1c0d126e06e80df24ce4fc203cc3f5097a0214a0e8703011206a408680ff23a2016c05e87590eb61d7442c885b10921d1439587710f2a01e424d84fd9c1637cc8ec93ba89371c0c04481a9021a03fc8e8805b0436003c01a8deb01630d7c8e940798e0602240d4810d23a237d470680b11cc101be05b800500b61c0c06480cf0966133c26d84d900f202d403791d1035200a408682a30b72126c7548e131bf6021401a81632445126e05b80cf01921c0c03781a900520a8c2dc810d23a2001426d80b5099e126c30d84fc8b734db49ce8e7289fb1f8c75e449b8e0a1c1c9c6444780f2016c6fa8e0d1cfa00d49de42e980f239ac70b8dff0163058c94a406f800a136c05a84cf00f2136425980c5019e032402d8e271c5e38c47198e2d05ae0214058806f08ca0fd405e84a1094a186c3ac875d1c563744340885910920144053868b0ffe1f9c15284ff26c6110c96d85cb1c3e14dc1e48e050306084a05bc005024e016c38180b705d238a44578ec5011206a497c802b021a37e40b1844701060b7c3228e97232e127c74a84b30992134c03c8e991d3611940ef91ca888f0ba42dc82e71ce90ba605b870309fa111c99882e909362c942bd444789fa0014381844712d202348cb849f1c5a00ac0d44969888e02dc9ca84fd000a049c38186c90d7a25a404491d10352126c1bf80ff021a0b9c75885c922da478c3229458a3c7474473d8e0d03ba39da8b6c05b1c3a3a0c73881dd06be478c7534eb185ce474400280b512f639dc7588e691c2a1c4c1af8ba69cef1c0c04481a9021a03fc8e88005024e016c04284c10c8a39846fa8e0d02c60d7c0a58773106a1d7c05e80dd01aa38f49088dd892f7001405a8703011206a408680ff23a2016c7418ec31d4e020c8e08773106a1d7c8b680bc92d30014716857b00d2022c173829f06420342223c0b7272a13f4002805b0e06111c2e4853312d21214046849f005a00ac1f691bd1c6e388c95384c508921fa440a87992642001402d927d1c4925a627e8703088e172429985c5016e4e54002812712d2126c17385d70ac215742ed8079034a25ec4d984652892191473e497b834a4744002812700b638747418e711c9a0d7c9a94969885e49ec002805b1c6e))))) (q (q (q (ReplayFast.packedGroup 6 0xdfc00282ed05de13740938e291c5e36c47118e051c62018c079835f09fa1364068849112dd13f67118e0506be1c0c35e86c700f238b42a98e330a6e15e45e844dd816e1374034842f09b250bc17782ed0d921af41bf8703093603cc068808709fa3a5c9e28e9927f6377227ec703119a23cc48288eb278e12241af8e6889bb01e4146849a893f12245ca449b8d921af41bf80050e0636dc6d78dbd16423952248c48911a50c4e18c80d082fb0c6c06840b7816e0c4c14680050e061b1435e8db71b86372c3228c55164249b432194111b8102de03282ed016e03dc0be92ed01a249b414680050e062c84479417d800a111c26d8005092205f41468dc6892300141468dc282fb136494384b3016e0c4c17492330922216c3ad87e50f26204405e828d02f9124e31f868082fb15fc26c928709660bbc03280050e0636dc6e28dc107ea316c24985b50a6605f4954815a8927168c24f44918afe136425982ef0fea0df42488e991d2a0fd424784a509423774749804522e51246259849286fb1fd43ce877b0afe00142488dbc816f0bbc176806505d20014382837d024e38bc6d88e311c3e03cc07280b725da0344936896f0bce38cc24485d112750df617782ed06260ba4919837d25da1a24936861b093639b475a8e491d76017c10d84b501ca476a24dc2ef0e0a49b42f382ed00ca001424d8b210afe03cc7598e4527da034224dc2ef0e0a49b42f3854b27c90df6177831305d248cc25984db09b202dc24d84dd06fa3924072943e89bb3acc0728e4486fb0df494387050bce1c0c2bf849318b6313c42d85a30fca06044dc81f51c86391c1fa849f89ea110a24dce9901ca3902249c7f50f3a1dec2bf849086fb00146d980e51b890c4e002828d1b710ba617482dd05b63992174c8431ce902de26c928709b612cc1779233017a02dc174837d0625111e1468db086fb136c74e835b000a48ac1468b20862712cc26c9287017a1d74424879501920bb4189927f1c450bfe17f8292862712cc26c9287017a1d7442487950eb6216c3bd84db000a0bfc14682691b6d0bfe004821b033e39a42bf8e6c85d30bb419582ff0d0102de3af883510261d6c42d877b096639d473d8e251cfa39fc71e857f0ba216d42999486800f136c27d4005800e001405b807a834b20d43b540b786fa001203cc4db25d901be3228ec4800f4df4002c0050e06001c7148089035200ac037849d1d2d01be0028007115e38a43818089035204346fc8163016e126c97c8127010a01bc73293311cea16e43228ec500f24dbc0ef81d11d36390426d916909f501e625984bd0c6a3a52037c085000a001c4578e290e0602240d4810d1bf2058c8fe81ab016e126c97c92950e8e216c3a8806f03be074474d8e4128f648446ee84a5012d01be05b80071d0a00144578e290e0602240d4810d1bf2058c24d92950e8a21643b6875905aa021407f805b017a053425984bf0a66172474d4007816e0014381806f011a001c03393310b724ff403c9437016901e63819197011a001403c82e91c5901e6381808d034a01e4174d485035101e6002805b0e06389c70292331c6e037c26280bd0eb21d743b08859109220543ff87e7106e01e4a3a83ed07fe38ac23184430a6614dc2e48e32834b001402d91d11c4e48cc71b80df098a02f43ac875d0ec2216442488150e8a1ffc3f3883700f251d401583ed07fe38ac01c846327cd01e60028e37098a389c06f87050e0e13242698e310d5638cc33a921a800f1c0c0378005000e02d426985c90a8e1f8a003c0b7283a1c0c0379197011a12140028007062638b473380df23a206a40868968800f02dc03780790e06465c04686c90d7a1b1c00391d103520dfc015849f09ba13242698e171cd63afc75d855306be1c4c29b8bd8800f507403c8485000a016c71b8e271c464a9c26280df034a51d41ff8e2b08c6520491b800704d5069600284c909a6124c7184079800a1354a3a802b237a38d2037c005024e01bc0d293310af64744737806f034a4cc42bd8703011206a408680b7093647449b3807900b60ba47548e151bfa39ec01a8163010647e405e84b3238250ac75a42e980de0694998857b0e0602240d4810d016e126c8e8936700b6021417480bd096649ec25f84c128563b0a174c005024e4cc4394805b0eb221643a282e90c8a25946fa42e98eb221643a2805b12ca380a0d2c07900de02dc0028703272a06948e882e903ba02d4a168e1285d302dc0378079272a069438180890352043424d91d11bd601bc9ca80b700f2069404491d109361c0c0d4802901fe043417486c90d7a0dfc22384fd097e130425a8e9f1d7d13f697980850e0602240d4810d01fe126c8e8805b017a1d643ae885910921d143b88ea709fa1fac9b48e0b11de37ca3f5c08500b602f43ae88490f2a1d6442c87a70e9e0a940028127061a473c32c936123b609b42448003042e0d7c04c8e09056e373a27ec05b1c1e37dc6298e62888f1c0c04481a9021a03fc8e88e7722d906960028e370af6389c7178e2d1c46021426081a503ba02d49368e04834b037c0458005024e016c05e87590eba216442487450f4e1e540d28e0506be16bc1348659042a377a0d2c0df011600140d2802902160a841518ded054a030c94a830d0616057c0b3868d0792387c92f8e30834b01a4045800500b6) (ReplayFast.packedGroup 6 0x5448b484470ac219d48c080f90e0645a403c941d03b202040028db709362c846e3805f043612fc1be817b10b61e4c3e28733255248aa399c065010e076404083c9076a0d6c0aa801501fe067c3bf88350f4249cc149467580f250740ec80810e121c0c38382cb0e6619d415480d915fa228c581857f091639b405e821b26991cce0028703164248c46d5456181f21c0c8b480050e121c1c6dd8e8d0afe23cc14582c71ca62bf415591e51bb5111e07c870322d250740ec80050e121c1c6dc8e731cc239fc02f84bf0afe111c04387ea888f00146dc818f01f202046ec80d9017a1d643ad885910b61d3c3bd84470bc20832223c0d9010206ac0cd828b0002375404a415180f21c24381870507d6054473187371c750546382870900f20fac04884cf283a0204381870700be08242e285c90b9614cc39980ef088e086c3fa881102a21dcc3f187c90ed60c0c149879f10921e5413483af0ac22c223f1c6c90d7a12f424587e31c851f2610d805f03b2020405e94190eb61d74703885b109249b43bd879d0fce1f247214811800a1c0c400cdb30e6f0f2c608873718111fd603c809104125074382870907d6133c38185c50b961ccc0778087000a1c1c6dd87eb808a49ba3f1cc1124da0dfc48047c9a7560a4c22182a508be4a2c94b44478e06133c2e487050e120fac0028db91ce638f41e5876b02a3011403180870d921b1435e86c724560dfc0a9815124da459c207828b088d1cce02f81d901021c2438382cb03921ca410d8733056a1f246e982a901b22c0c149848b25991f2615a877387961dae608873789123012399c0051b7638fc6ed81af14520aac1458e528e53076404087031ce6376471e81af01b20f2c27ec1fd14fe29dc3c5848b26490bfe3af80bc8413017c382870900f20faca0e81d9010208247408e8f093e15fc72483cb01c6304424580bd0eb6216c3bd879d05fe0a9c1458e5a893f1c1438483eb0e0630241e58e4a856b1c0c6048afd07960aa46e94209800a1c0c6dd8db316420822048c0790e121c1c15a849f012213f4053c0a70ac30a2c16344fd9cc6398473587090e0e0b2c6eb84a505522bea048c49f00f2398c15a80630e121c0c38283eb012238ec0748045079630242bf85611cd9127e03c82b50e06127c27e84db24b918d625a8b8a814f011404380f1014d13f627e8045010e03c4384870724dd13f638487030e0e0b2c27e86750c6a3a2c75d82a90afe2bf233ac7090e0e0b2c3818ddb1bca15fc57e828b1ba918d638184a515f630bc154857f1d1913f63818dd91cfe39f42bf84fc893f01e415a8063283a1c24381870507d602440748045093e158626d85c50b9215762b0855d00f9127e02f81d90102127c10d85b90eb6216c3ce8293054a13722dcc5b91d16391c75d80e326ad16e625a80bd01ce039471f44dd808a03a4916449f8e0a179c3818e731c7a39fc73e8327879615fc2e88ca281231c14384807907d61c0c36486bd03920c9c26d85c90a8e0dfc04843278e121c1c16587030e0a179c193857f14c230bc6278c0915fa024c0f88dd2856b50740ec8081000a36dc6e28db91b76017c07384b5043602f43ad875f10b620d43bd879d0f920a4c15282a9054e36ac6da8087009e0ad48e180eb1b5a028c08181ab03310ad60ec80050e0636cc15a83cb09b617241da835f0a8e36ba223c233005d0bbe02f935081231c240e48091088e0d7c7358e3b05de375a223ce071c2e0bbc6e743279bca392475d82ef835e129452e42b58e0a179c00287031642371c6e294091b6502463818ba1093e2e6203cc079000a111a03cce9d010201e4048808b05ce0a8c00f829f054a0ad415981d905de12441468005064e370a248c0fb09960342193c0051b9613046db805f09210bbe04081d900f249ec943809101160b9c151801f053e0a9415a82b305de137407d84cd01a10bbe03c828d0d7a1b1432180050e0636dc6e58dc116424bc46e34079800a111c04882ef09b2001403c863485df022c17382a3003e0c9c3424079810201e4177809101160b9c14f82a5056a0acc14892872846137614684dc89fb129461744dd800a370c248c0051b6e37146da8dab05c200f425280db016f4cd404c40918d8a1af40488079276a07640eb93911d2e399473a8ec51c2249b4322864328223a5203cc0b71c52077405a80791c0902de0ec81d72722384403cd26d00f102469198005016e12449da84dd0b7218d436486bd06fe0ba438180911cd2385475c805f043604141af8ba717421c4c3348eb504de135c2e487990a6620543ba814e812310bc36486bd06fe0ba438184fd01e602442be8c550e5219141af8e7081231c0c46588cd17322e84245857f0e52191424681051ce23b0ca25821b0b9214cca0c814f0ee61dc441a88490e661e843be800f052606640188091054a06ac0518de88b7300142dc8635851a36f22dcc6bd09221b1432186c9016e0dfc2dc8e691c2a3ae4957835f173d16e626e84910d921af405b837f051a13f22bdca6f147e0ebc52c44fd800a36dc6d794691b95137624893b50d921af405b837f05d200143818db91cea39ec7308e0d1d06017c082835f09ba10bc27e84d70b9214cc0a78773106a1e5c1448e51042e09a227ec7031cfe4f0c3898be289bb1c0c36286bd1cf2190c39b857d17bd124636486bd016e)) (q (ReplayFast.packedGroup 6 0x111c1f5806f2662001438384871b863a247228151079601140748c1718220df42498eb90cb61a9c6094493808a4cc4384870709b613ec2498281058d124e07a922c890f01bc22387050e120fac14280050e0620046dd4447850601ba15ac0051b910a4e9668298814f022c8ae406f80de38d2048c04b22cd01be0378e9c80f30bcc344406f810201e4002870303b25074048806f052645a40538dc31cd23a2475c8eb300be12ec073868d017a1d6442c87a70ffe111c0c780f100c6082c10992830b960ad2223d2c71d11029e03c809100de0a4c3819169014e3b1474784c10e0a1c1c355941d03b2020400284471b6e19cc735806301e2063c346820b04264a0c2e5807d08be13fc40287cd0ec6241c31a444780f202440378703052645a438287070d56029c7628e8f088e03c40c7925a888f1c0c8b480050d921af46e2868d088e03ac243837f1b5e0d7c5d1448782f6496a223c0051b8a36ac2528c38856b01f422f84fe814f1c14383870322d21aaca0e81d901021b1435e83c9014e3a3c31d8b29056a19cc73583110f5e20543b0849b0c690ad61c182b51b422ffc757835f24da386a15ad4150e6108560028db924763712053c3c90e0645a40028dcb1d2239c475f80f1051612d40738e5f042a029c6f482a5054e4a5c7418207056a1712193c00516423a846e342939d6e01e40488ec50d8a1af438287070d4e18ec1498ec0817701a405d42938e0615fc389929f1b0a19646bf42159cbe036415680a684130a9c57e40a79ce2017c8e7406f8e0a1c2403c83eb012250740ec8081000a1c0c0378dc31cd23a2475c8e4500be0f2c07180a70116085475a820905261714243878b106a1d7c3d680bd27464d92149c4b3093d08267448e4501c6020438487031bc2072410481af019e2a0c53f85c50cde172c8ff42159d721c4c60b40a79d1239141e580051b86018c75c87050e120fac38382fb02a2021c02280e91822305c1be80d10cb613343558c1280df1c14384807907d60244a0e81d901020014381806f014e085414983271c7636cc726804501d2111c02f935f0116033c266829f1c8e0a940739470864f022ca0e81d90102001438183cb01c6124c7388db725560c9c2e284870f1620d43af80bd09370174943926d1c150c9e73886c50d7a1c1438384cd09ae1aac7358643064d124e07183cb01160764040870300be124c26080bd0eb221643c2849b093e121c2e2449f80be022c067829f054a473a24dc1d90102038c02f84c1017a1d7442487e707960014381849b0b9214cca0c8daf24da49dc6e0449b8116001406784cd053e0a9491f449380be038c1e5808b03b2020400287031b960ad42e285c90a66121c3c4878b109220d43b8875f017a12f4a2681051c01121e2e580e9008a46540fe42b580be022c067943d053e0a948e442938b3650740ec80810e121c0c0e48209019e17142e485cb0a660a4c71d8e4d26be374c02f80d9017a50643ae8e07109249b43f392771c850a4e0ec80810796038c15a8dd7035e225414942b583b2020402f8293035e37a42609419017a373c3ae929b10920fd431187e708910a4e38184fc842b01e40488e4b0e0a1c241f58703079608542be8ca51956196c9248ca6842b3b0c2bf916e814f1c1438483eb283a076404080050e0636ec7318e3f1cb23a4402f80a71d1a0a4c02280e9042a111a135c05f04d5085602f8e3f0116033c26684d705463a2c743821501ca505a149c05f03b202043818ddb01ae02f43ae88490fce082406785c90a665064707926d24f1082604587090e0e482414f40a7a83a076404087030d921af42bf8713245632ac1bf817f140607dc0f985b7017a4c1c409406f8e0a1c2403c83eb012250740ec80810d8a1af438382fb0526029c1048063056a021c07480d1099a135c35592870c86124c24386350eb6216c3bd879d00de00242be819e80df01bc14c44939d0638f473e83cb064f1a3465e42b580f20244382870907d60a4c0e483270e0e0b2c2be82b4890f504c7554327a83a1c0c7308e3d1bb2017c1e581af0e52163453b4209800a372c6dc8db30c8a515a053c07901220a4c10480a685271c0c24393a6812301e438487070122022c179829f0546007c11182cf052603ac06884d9099e1b1435e87050e0e1abc249429381220bcc045829f054a01e4a0e81d901020a4c7348e891c8a017c1e580e31bc6473a149c07901221c1c384808b05e60a7c1518223059e085400f82a5283a076404080051bc60a4c26d80d101d2126c6dd42938e0a1c241f5941d03b202043818293093603a406884cf09b2179c943849f1cd638ec1938e6c893f02040ec941d0b721d7442487950e0a1c1ca4b826a893700146db8db30c42017c1e591ce8527001438187051b7638fc74680e90afe034426785e728123a2a053ce6d0afe127a048c079283a076404080050e121c1c0488dc31cd239ec02f821b0936029c149447381ce12e405e42939cf63a240028dc30e121c0c38382cb1bc20aa406c8afd05262c243ce885b0eb602f42d68eb522d23acc25b8afb1d5213842568af908e63a8a24dc0051b863a2438487030e0a0fac72283cb02a203a4022837d09b6111e2e285c900c615721bec7031812305c0028dc300c63ad42d585a1180e157460541519cf63a243848707273d024603c87030122) (q (ReplayFast.packedGroup 6 0xc3e02d91c311de3f120cfc10503b2037c02d808305ae10c40cf8199035611cc868848b02ca419c075830e8917076406f805b05ae4cac3b688590e8a016c0419253102a1e8c9c08298861f057c187447388e648640a785ad0eea121c1dd44738b5616a49ae83ba8863016c041877d0efe212441a87710f424cac14b816502c60a9483391c31f890ede10a83b706be40ba209c081035606fc0cc81031f490ee62f0850c876f0b8402f83b71df241348248fef01be020c10d81dd26ea474c8f7903f0f2a058c4248fad0f3e470c1528294876f0b8402f808108620764170808721ba403478d937501be41b48f780eb02c63f2c0df9378861f176c1064215882608542ba83b9091642fc85e8f13208e3dfc16b808300b6037c0ec803305520a5c3ce87a310b620543ad87a90f8a1d5405e9405012a06ac0d781b120ce3f140c383b721a20c3c1e4849a861f0b5c18784e522d2433a1dbc0df00b60b5c05e84730b5a433c1db83c909271784107448b86be122c7f743b98826124c2098215010207641dc90bf217a3c4c8038f7f05ae016c06f810500660aa414b879f0f3a1e8c424885b102a1dc43e287552656053c1da83bb012a057c0b285ab079206ac83390d10937176c10743b983b2020402f82e107723c8c86e900f1f0a086c08280d500660a643cf879d1092216c39787710f2a1d6c007814f04de02f41f6843d0a66186c25990ff08bb01a422e43b985c2017c04083b90863086c14c879f10921e548e943b985c207640408575201a3c6c7c0937501be41b48f7815f077210c42ed84ff042646642e080f921d214cc87684b7283110c601990ef01be126c0ec82e126ea41b402f8081086223742f090ed08e612e43ac94190b5e216429985370c361d14874807508be119c22c83fd21c90ee617081d901020f241dc855d21dd0ee608282e100be0764040849b07721f1c3e58849102a1dc43b0814f0b5202f224dc2e10b5a16aca0c443185c210c4a0c85ad0b3e2fa2218c5ab0b3a2fa2209d0c121ea41448708f2b202a3e2402f82d50102086c06f81d7020a00cc1548295251e1e7c3ce87a30c36212442d88150e5e1d243ad87a90eaa003c03a80bd061a0264209843109d2443c889916b2235085624d82150927411c8268f692092017c170807f093d085624d808103b2124c0ec808105c2085486e900f04360414193c19f05d3123414c421585c2076404083270792138406f82e909f64dd483682150abb13fc2ed84fc89ff017c25984d709b616bc874862321e513860ec80811dda0ed40829339033d0c9e10a8b9105c2017c0ec8081079613ec08283271e363e0483680df23de00cc0af85db041e084c0d580f9033643b43be877b0ef2212442d88590e921d6c3a78075017a138404b44fd8b8a171c28f858a864f0b8402f81d901020c9a27dc2e100be02048068f5f093f474c1549245052d126e24d904706be3fba24dc08103b2122c249d0bf217a401c7bf82d7020a0aa40cf8297091b4c7c3bf448b83b2020402f82e106be403c776900d1ebe037c10d803305520a643cf879d0f46212442d88150e921d6c3d4875500e201d405e830d061602540f6845f09661a2c2748ff7205603e42854487902a1f2a174c2e100be07641da82e923a50c9e8e9819f266e1e62174c79510921f1a10ac589173106a63308d7a82a31f343fc4127a6fa001a04ec8590ef1001e0a8800723a2001404e8dc31d2e3a2470a82850516507402e8e691cae0d7c10b82690f3220543aa8127242247f46f081ab032f01fc06c82ad007a0252093c00702a202740028dc3050a39a474b91d11c2a0d7c36486bd06fe3a24384870507d639141e58b90813b065c09391d101121c2438186c90d7a1c1c10a8063050a0a2c1bf806f064e4844078818f23fa06a416781ab03720054979835900fa0ba470d809d1baa121c1e48207243a021438181dd091a473c25984bf09161714736835f15e5123606c8de6890f084c1bec5710731027617487070e120b3c03786c90d7a0dfc04287031cc637dc6ed8e531ce64d5402082ab042e09a45798799091220543aa809c864f3a74382870907d6474436486bd06fe02140cb81272456122c24691d100de507419380890e0606a407f810d06fa38ec71c8def06be085c0208269088f003c98a879886fb1c0c04481a9021a47f40d581dd283a4744037837d01c60f2c05e91cf0eb20a9442c92f30f0a07e40b092dd054e37d21bec06f1cc637dc7299355042e47cc0a54327a3a2381c7078e0903a6038c1e591cf054a0a9c9798e0c842b00146de8dbb064e0b5c10a4327810a47f40dc81ab2422474400287031b7636bc95e8dab1b5a0b5c02e81dd00760c9c04a875110b61d6c31a80bd1b8a12fc8b48dc6864f001415282a925e636e210ad1d1000a36ec3108daf1b6607741e592df1b5a04040b0800523a236bc02e80850e0647f40d581f90f121e2c42488350ee21d7c0a680bd0a6612cc25f85c91b8d052e080816102950826031917e82a30a3415a406f80ba017c7054007800a01bc00382851b61001e037800506fa01bc1428487088e05440379331042a001c13f80051b761c2438187071b6a0b1c1044007800a2c848b88006842b00146dd8dc30e061c143838dcb064e45a43558214890f506c037415182a201bc002837d850a36f20a8c7050e12) (ReplayFast.packedGroup 6 0x5e6071810302ce06b401a929502ab1d1c42d8767025102c6058817903fe055482690bf21ba3e1404081d905c2086c14c87a3102a1e040bf875d00ca1daa0aac2d7087a05548238f69209240fc03f82a9043615f20aac1d9093e017c0aa8f1b1f0241b406f8033079606bc1dc8fcb0cf2057c39946799be201c20aac2d700ca086c0c1866f02a9127e04082d7217a3c4c8338f7f01be06bc01982a9093d10f621e90f0817b130c05e91db0eb21d6c42c885b0e8a1cac03a8435001d10f63af82d700ca020c21e8fad208e3be47b4803500be086c06f82a9052a1e7c3ce87a31092216c40a87490f2a1ea43aa873123a60c2c04a815f02420eb40aa802b0cf110f63af82d700ca07643b0843d0ed705ec0aa443d85ae020c10d82990f3a216c3ad879f10921e543a4872f00be076401580ff05d21d8c06f80bd24fa12cc30d876b036200d40078075087a117c22b8f908ed7186c2598f510066003c03a843d08be115c7ec47639dbe06c476a476181063dfc7e282a9020606c414b848d03311d7e032817123e907fe05881ff209a42fc86e808103b20b8410d82990f4620543c086730ebb41cc3a88fcd02ea1d443998fcc8ea3020408181ad033119ce032817b02aa005407f867283ff07fc8784733821610ee03281548773037c0b381ad1be24a520ffc17901620ee40c180650e6610ec77c903f03fe47d47d64737809a48520ffc3cb03a6037c10d805f01060b5c0438167252a1d143a4885910921d643cd87890f5602f414a81ff03f24d9415282a709d606ac822896720b910ee032873723ea10ea39bc2d70106086c14c879d10b61d6c3cf88490f2a1d2439781d900be040c17481ad1e02037c01a80bd24fa003c03a84b30c360fb421a845f08ae422221dc2d70106086c14c879d10b61ea43ad879f10921e540ec805f00ca3b7c7db80df079602f493e93650966186c34586631fce1a1c061843b02a91cce16b80651e26411c83380df03b20f2c39491f51f891ca60b381ad0aba07e21dcc17901620ee40bd87288e63037c94a472984360b5c032815502b6005401580ff021619cc7d6872903c2151c82f47299df200d406f821b01d6020c16b808700ca49d433cc21b00be020c3cf879d1092216c39787490f2a1d6c007807524fa02f421a845f0c3612cc22b90588ceb0e74163467381d6021c8ca82e8877305e40588f13208e05ec0ec80eb00ca05540ad80ff02163f141dc8561806a037c02d80830792082c10981ab03321df4424874900ea152c2f090c708ca433a1dcc03501fe00540ec80df00b603ac04182d7091606ac0cc877d0ef6212442d87490eb61ea403a80bd0622117c259868b09d20ee4867443b81fe005404182d7010e0a64174879d0356216c05187a9237d05e60bc910682ff020407f810b033206c47e64179816210ec87882d70106086c0bc856102fe3da481f82a90afb0a543ce885b0f5215f2337c0ff02160ba431ac635035e06b47a846359ee606c47db417f843605fc15482a70b5f0a2c7bd417f82fe0b5c04182990f3a216c3d4879f10921e3c2be8f7301b216e40d885af008e3eda2dcc08305321e8c40a875505d2000404a457d85ae15f22d7c1ab1ee606c47db810b02760d141ab9065007a08f22b0c5af0436020c16b828b208a0a9c2b082948b5f086c04182d7053216bc17480ff00ca05fc0aa45af81d206ac94b82a50ac115f607183cb061515863ce885b0f52158407190948ac30b5c18583cb212905e610d808305ae0194078817902aa03fc08585610afa3da47d680d9055200ec2d2c2950f3a1e8c42d88150f521d541858095079216922bec1790436020c16b82e9053206ac3ce917d10b61ea41e4828b07c60e34162857d0b5b0aa41538f7a8afb0c2c4ce8ae501b204947a8456180ca05e40aa801501fe008c10d82d7014a06ac83082e9810607641748198814b03c4052443b85ae42f482381d90876419c286c3cb01c60b5c286455d81061e2c3c3883510b61e843bd940a8a1b020c14590a104320a9c27fd19305311396927879c8877020c032817902aa008c00a80ff02163f1421d8f7f01b20aa401d81b1093f4c7414b443b81e2029410ac0f1010606ac0cc877f106a1e8493982968163085488f80b1209a42fc86e900f0102076408282e104360d7c14c879f0f3a1e8c424885b102a1dc43e2878109f60ed40cc815f079207b40d592cf20e502c616b849f030a02c4824900d1f0202040ec810506be10ec14590a28877036402f8063042e0ab401e82690f321e4440a88590ec21cd43aa87750f4e02f40078099029e0c341f6843b09ca14cc874916521d9061616b90bd208e401c7bf808303b2041406c82a9052e1e743d1885b102a1ea43c08199035606bc0d890671f8a03c40c2830b0792082a24fc49f21e202c610d808300be0b5c14c879f10921e54058902e89f7076402f835f2655127e24f904689c317748bb449fa00e04140ec90bd01060b5c24d81ab03321dfc41a87a10532086414590a0893701140749214842b085488f448b810e03ac05243b783ae037c3a488490f1216340fd4327810e49ca187c081064d085610a83b7217e42f47899047200e020c0ec8105061e4eda218c083010e0a6414b8219054a19e4850430f81be016c04182d70efa1dfc42488350e921e8414c829700060a9418792cb20cd)))) (q (q (ReplayFast.packedGroup 6 0x86c16983d925a2210410981bf052a3f943cf90b700821e3c961823d04d20d141ad837c801f003c06c82c91ee6217476a42c9801e425405282c9051e039c79e80d30eda0f640c988590f8a179410942c9814a0a2c0c8804501a64b4416481c1061248b41638651143d0b261ec89d0801f434c169830d001e3dcc78082a9036706cc430400f8436017c169808310ba3b5415487f5052a186c3cf934b198a4b0c3aa826906b60b243af8eed03ae04140a68e5d0a6611042598f3508ba0fb41fe800f007e3cc2164ced50ec60b2476f48d3835623362d682d3216e207c7cd485d90ba0a2c2d6818f1345217614582c4859300ec04a42c585921c3c162430da1a60c3484a821b010603ac8e181bf054a13fc1e4818704150c36869830d10ba3c02465c2d325620a5242ec85d1f6d2256259866301a20be484b485d82062172430c28b20c9217602280e90516419441c885b8356485241cc21b05a60a9c41c8294906f020c1e484ff054a4b841cf81c6861b434c052883706191ffe3ff84f890b3013c07582c10382028a186cedf01d60c3415282a70f5348bc786430d87b2040c0c9821b05a60a543cf92c304d20d6c58087a9061a1db4075820b042606ac0e088391e1a1f142f287611e7a1a347a148398f3e1da441c4837908220da428c0eb245921263578a1e908b1e548f8879090870be40684841808a03ac1934837a1a6086c1698083052a13fc1e4883690730104094483784360b4c3cf92c304d20d6c3c7804501d60a2c0c7821300fa3f9485b8041047a0d141be483587920efa3d5c2d301060c2c27f87ab000620ce95b8070876f04140b281cf0e8a02741db819a90630134055482987b60f02412c219006e0a549ff8070904300d40aa8070903f00f410c8819812a4c6c14a481781060a9c10c84fe902b47b403841b3807a086414a934b0eaa06ca201c7d7079d100620184010da11f1602782c324591df603891ed0f211d8617c83c48e531eec3d845b9836202c22b0c0d9007a0ab440a450d81f21422218d2210e6106ce0d98094876b0a543cf92c30f2907fe0aa873082ff01340bf418586b60612058c10305d10296052800701620d6c0ff90f521ba0a5e16e819e842b4b0c13441ffa1e2029416a800701620d6c0cfc21b030b1e543c98b010531029600380b106b6411c86090bd217e0b740ec80a51efe1d8415480d9052e1e7c3d08b0126964adc9ad87a90eaa1e6c1e483cb20ce061c0c28f1300661fe404a81ab041603e4867830d09de01d20c2cf7f01b242f41549047030a0a2c8be90a1035608642dc40a5a08e43040ec90bd05ba42fc00380b106b6029478980df033e419c1e583b50e521f147e28b01009a0a6414b8009054a4cec0d580aa833f411c0cf900702f6411c0ec821503fe06fc7e241ffa08e07640ff821581d60b74105843107921e849ad83b483ff00d4823810301d6067c80380df00b6076416e80810356066499d877d241a0f242b092b72666084c0ab8075096600ac08b845f08aa162c86385c90bc2130c23290d4814b021c82390c103b242f416e90bf0a1a011483380a503fe3f14081821488e707842394729839e1ca227fc2d309fd16e616e85b8902b01fc92840b780fe02da409c05f23b520460309236901b074491242e985ba0ba2405c59b12a1202616b9364900b0b84a0c414b83a2052a248c069092120060e893b88ff707449ba47f980fe50123fac2db251d1fce0028b2080eb016c03a407180b601c203bc05b00ed01ce02d8072833302040cc426980be09a204cc07f01310a560418294833702040cd444580c2111204ac07f0129110e030844288930184224419d81020672137c05f04dd09b602f826c829f01740a7414d80ba0532247c085091d025e03f8096813701fc04d429981060a6214bc083052d1fc642888088f7f21443df47ef90a2207a1fdc85d07f51fae42e87fa8f4b21743d2472f90921cba3c7c8490f1d1da642487688fcf21649d0472790b21c9a3ecc8590fe51f5e3ec87d68f731f643dc47e39032205a3efc8190fe11f6e42088308f9b210441447cb90821fba3e4c84110411aee43086ba8f8f218441247af902a20da3d1c83510251e2e41a878a8e6b216c39a472b90b61caa3cec85b0fbd1e3642d878c8d77211435d45999016166239ac80d0b310fee3ed83fa801f1cd4007472f8e5e003a395c72b001d1c9e393800e8cf3037402d86788f37076416e83b48f33016c0e780df02ce00d40d686788f2b017c6e64791820a01749094751839e1d423c3c08b10710d4602983508157021c0554499811a126224ec08d093909f6033827c8547022c151429d81160a7214fc08b053d0a8604582a08b0f1c0c2c345898e0616222c5c7030b151616381858488af01a422b415b80ca056a0aec06502b901f6031807c8147021c05140a9810e02a20acc06502b1055e0328156834702240d141a78112069a22cc06908b1116e034845a88ab01a422a4127890a049a05ac1d901691e1600292b48f0305d499f477f880a46123bdc04b22e51de6033914a8eeb00146e54773800a371a3b8c0051b891db60028dc28ed700146e04767800a36fa3aec0051b751d6e0028db88eb300146db4749800a36d22bec0051b65127e0028dae891700146d5443d800a36c21dcc0051b7907fe022817f837e122a058c0b1223d) (ReplayFast.packedGroup 6 0xfcc3e881ab205e0edc03880390a5e44a23e8c2a510611eae016842c8dcb003c81f43f3839e038c10d805f05a6020c14a87f507e61e7c580861b20564adc6629333020a4dfc40084b3086e117c299845b22610ed61da906088f3086c16981670dc90ed618690d303661db405283b503110fce1698083052a232c3cf8b01256e4ccc274937e876b0b4c3d48781205e05943fd83f306b642dc1da81c308f11ea60bc8fe4861b434c10d82d3036602940078ef9207e0f640bf8fad061a3fbc0b186e58e621a1e3a292bb053106ce88381b321e1158e25984bb01a20be487941b3a0c201ac0c44195805209820c4c00f21a602940ca81890186031407480ef1e7a038c0e7821b00be0b4c04181b31cba4784a068268836712e425b8f3f1e6a15142e4852b0b15062605290d3001e06540c4804d01c6073c10d805f05a6020c0d9876d009a0b4c2b18f0d076a070c193876d04360b4c14a879f258609a41ad8826876b013410d80a310c20a941ad83b48ac712cc10d82a70fea232c30d868b0cc63d0c17c868683b7076c0d9447990521b920edc4b3096e12ec79a8f4300d2210a0c4c04d039e062403e828b0902038c10d805f05a6020c23c81db036511e6169884083b7038c10d82d304d20d6c89e84b703b611e485741db83b6205a0d9ce5d26961f420cac1b302be06540748562832b06cc0af80e304360b4c0ca8edf041206b408188391e1a013c0fc87d08f2f05349a7819a8ea3175c2a284750b821154203858a83f3073c3d0878b03f106ce07181cf00be0b4c04181b3018603a40778edf1e7a06b42b181611dda0dd40ad83bf0a96151c1e48f351e7e130c2e891fe8ac7030c1e3820986b60dd44228eec8367078c10d82d30366082414a82a5054e158c76f8f0d02c2013c77680a306ea071c1cf83c08ac7038c0f18045106e01f4970828b1f86071c0b083a320060dd40ad8563073113ae2a3815a84131e8490f87511fc906ce10d82d303660a5415282a709d608243d444eb854a078c8f38f0d009e028c0e3870f0e1a0e7c4e88305109106ce07181cf04360b4c3cf87a125861e2c134835b036613ac104c045041106ce10d82d30f3e4b0c134835b01c6073c3d0878b036613ae76f81ad03f307e40edc3c9078106ce10d80e3008a0a2c0d98327119506ce169805f01c6020c0e78b0126661e843c58fe5035a07ec27581b281770d6c90c400fa1a6086c169800f01be02ec0ed8f73055200cc14a934b0eaa1e5a0edc0a503b6030c8fb47978ff2165c04a474d8436483c11fc26906b60efa0edc0bb001e434c05281db030e037c10d82d3017a086c02f808307b21e041098f5f03ae17842ed8f971f3212e472e91e1047d169690b884483b7064c0ed42c98c3611747c841db814a02ec00790d3043602f47a881db06b61e548f0874d0e62058c1ba8f5e83b7475405240bd81be0b4c04182a90066169205dc00f01be434c10d805f05a6020c05280bb059202f47db878103b63fdc06180c501de075c0829091078e0d6c3ca87930f2e47849068b012316397414a814f09720a9429990930b9220c42d4c5750b51076e05d80a501060b4c869821b001e037c16480bd03b63eda2d4c1ab033513fe23a850a83b71e047fb810503ae013406f821b00be0b4c04181db06b61e543c9879723c24834580918b1cba0a540a784b3054a14cc05181ab033615d42d488ea83b71e047fb804d010e037c19381d70436017c16980830fea0a5427f88cb16020f24999889501960efa05ec15f00be040c01a81631fee0dd40ad854b0a8e422484981db01790b2605d800f21a602943d582c8906b0fbc84447ab80be1e047fb884506b61e047fb810503ae0fcc83280df000a0b4c04188d3018603143d581ab106a1d14913809d0fce05340cd85a90a6615d4475c5c9212520d603880390a5e42023d5c0df10620a9441a87aa91a7013c43081c3104f209c916448d8332123414c48278586209a430c83110570b0c160882790521c42164c0bb001e0fcc832804f21a6086c16980a51f6e040c39880350e8a1d1c90792bb23d209a414a835b054a04a40d5883f014502ee00790d3014a02ec16447c5a30e098205dc15f01d60f64109820b038202ec07580050bc61b963e287108be74adc03a43fb83ae4ccc25c85db1fc502ee1ec821b05a602ec3a2920f047f485c13440bb81d6057c1ec820b037e084c2f0815f01be0ea44308103006a058c03a823f08ce0fec23282a7200642bc1ba80ba87f7086c02f82d301061fd414a88cb0f3e4b0c39782690be610d4372868d0c4e209c41583fb045a469211fc23f2169218606f821b1f863f8415380370fea232c03a861b0d1a117c23384651fce3f547ec84d910bb0ff422b42c983260b2242cc1ab025121063c98b010fa30c9c14a43f381be0b4c1538824859303ac1ec820b035606fc16480eb0f8a082c0e08213000a0df62f1871085930b241538fc302061cc40aac03502a90b2606f821b05a6209414a8fc30f3e4adc39841b39fc242d40818838801f0b4c052800f05923dcc78082a901b206ca164c2c901b23e6a164cf410516234c968400fa12a003c1648f40861b0dd41e0423f8436017c1698083054e205c02087f5052a1e7c3c792c30e5e08fc11e82690be60cd437283cf0fa2207442383f30c090b2605290d3051603ac0af804500fa)) (q (ReplayFast.packedGroup 6 0x6b4780455d86be2112000c00121e1066617680d08003434c00780010aba06622d7c74509721f9a2aec55d0e8a483c3ca835b25f5167e026922c8abb4ddc14390b6833300040cc800f21a60b6c10d868726ee0a1c82243e187c21c420bac05302160d5c0ba813a89c73dec2dc8fc284133d7c2dc8fa482f70f940bd820a8333000486982db0436003c0cc81d904123e2401984e2841307642d682db043608248e18fd1006a138e34380708333434c00082db0436066414c82db0106017c3cf8b01256e4b0c999807126fe4a7425980390066117c21b861b1f1a21747c84199801e434c000819909c60b6c10d868726ed066616d821b0106017c0cc829903561e7c5809319256e4b0c999937700e24dfc94e84b30072117c21b861b215a217485744e3850e42a2104c2a5057620948544001a1a6003c0008173051a0822246d3471dd90bbe0d7823f81360a1c786420987ae0bac10483be831f004490a4179839e075c7fb417185b6086c041805f25324b0c11f409d87ba0bac1df835b1089000686982db0436020c02f800f02e203cc07680f701f63be47958f011daa16b479e81af0aba123414c809d03f60004580874f2666138c04b4171801e05c40b9c28d1df105c686982db0436003c0c781710b5a05cc1468f2b1e020ba404e855d00021d3c0bc4173811e0b6c10d81ab035e18d47809079008e0a643cf8cc50f1e13ec7fb866f02e60a2409d9065068a00f4155823c82e30b6c10d8171051a3cac2dc82ef05323b7c776879f0b5e1d7a0b8c08f05b6086c0d5828d1e561d8c14c879f198a13ec1f28eed02e2082a0c7d0d305b6086c041805f001e063c2ee85ad08ee3cac76a8f0105de021c2ae82991dda07ec3d08b0100ca172c90f9333033a12cc2ba859f1e7e46440688f3505da13147a145dd831e434c10d800f08ee3cac76a82e905de040c7768edf02e206fc9ea45afa5860b220c7c18f21a60b6c10d808300be11dc7958ed503b2021c14c879f1602331499984fb09663bb403280d088ef0a34007418f8356434c16d821b001e063c23b8f2b1e0206b414c8edf0f3e33144e084fb02ea3bb223bc5ad05da0b6c10d808300be16bc2ee8f891f3a18d402382990f3e2c04662933309f613147af8f9102e611dc03e45af85da0b6c10d805f0bba16bc7cb45dd83561b922d6c1d9039e41e20c7c00f05da0b6c10d808300be0f9410885ad0bba063c7958f431e7e07642638292831f063c10545ad8416003c17680830d4216bc3728f2b0b5a3d0a372c31525c11a860c78f3c8b5f020c7c48f9d0b5b076425d82928b531a8c35087108ac7033c2844199813a1d14038800100060ba204ec2dd013a4aec0cc800905311386076804f057648b20ccc1d9033111e61d28651059910c61f7844287e7042c0ae43b582ae00ac22a42c986b61e520fcc2f922f106263b48752817b4ae40fd40a589ae1152007c00f220d026e155881e801f062405290d3001e418404d80bd1f0207e40b381651f961e0480641f9806606bc0e780e300e21d1c3a592ad0f1605e604b859303f502f616a821b02f200cc05e417982f23d443c082d501c602040e78f5f020a07e401c8f8d02f214bc7a841f982ca086c02f80710e8a489c90787e70e4e200494e84b307da14cc22082c8813743c40e780e305aa086c0fc83f300020ed404d8430876b0fcc0b083b51daa3b7c01f852f1e610ed6000821b039e038c16a809b876a0aa40d782950f424d2c90f87550336163c04d43f384360b5405e8ed505aa086c05e83b58b5e038c11a881703da23320fcc0e303c607e41da843107e61e047af81af05162332218ced51dda00ec3c08ede83f3086c16a843103f10fce16a863507e616bc01d828b1f8507e60718ed5055206bc0fc82948863038c16a828b0b5a3e6c0d7881f216d0fce153881f00823d421dac21b05aa3e6c05ec0e3035e0aa440c400fa1a60b540c480a5001e41247b4903f04360aa406c82950f3e4d2c95b8755076a3be4019807100ea1fe4465815f09de02f407c905c876b0a2c96890450356207a007c00f21e106260c49106864f132c22a41ff8326082a0d9c4cb0a1106260d9876d014a062485e90491e36017c16a808101be07fc7e58781201a075c082817f20da1fec1ad832721da0ed4851804d105625f21dac16500be085c9bb8037101a1d143a3872b0966489c90783ed029a09ac299843f0c36117487443278f02403482481d70102021c1da883f064d0ed60b287e70e8a01c401c852f21c907fe8248103006a0ed483681ad02ce07fa1dac3b521da03bc01a90490206037c04082d500be0f648eb900d03ae058c3be873106b61d14913809d0fce0534299876121e6131c87785dd09c216a410843b581be412404082d500be021c1da906d039e059c3cc873107921d143f3832707b7030c1e143b581be412404082d500be021c075832723ae40340eb816308610c9e2b184b700d243a2186c2c305821c420fcc79f03f233141ad879083130ed407790d30366029418681891df211e47d6804d0f023fbc0b281d1064d06261da830d21a602940c487a90f020fcc02681cf01de0c9e19380e301de086c02f82d301060a54465879f16021a2c95b933326fe12cc22f850a876f0f6c38843b5a0c20ed407586e521a602940c487a90f020edc1f9c165205d0ede3d4878101a6) (q (ReplayFast.packedGroup 6 0x1a12059c119034502c62a18584815b1b448c3802f0bf2098204dc51f0b761612036c10d0372068a018c1a323f6046c2c24001800243c2007c05124590006000800f21a600c4069868701ba038403680d5015a42447b982db0436017c0af80b101363fdc08582990f3e4b0c059409b809a1a84002809b20f20f5c90a81c30e221a8c38085df0e4902c681f800503b63edc058934720f102c6081808302be0ba414c81ab024a1e7c98c878f0e5e419411e82a5014600540288179106a4202056c0ad1f2e00140af83e5016240ac0b18fe1238606fc15f82bd06fa083a058d05d05b6475c0c2911a815b0f940bd4031a1a600040af80b1006202b481f816702ca3eb47f7878120a2074c0b841798a9611d40ac82dd064d05c6085934320be0b6c02f808302ae152c82c84c31cba478408580b3859210ea056c0310162434c000800f01660664056823f0f0205e417580fb212a059481683d702e212cc17740ad801e000486980b100620664059829302be02b4085843b06b6067a056c5ad01f6086c02f81d9015a12cc14b8165205a0bbe26384c32062408c34f84fe852f0b6c10d805f01063fdc1bd9092852700c4007800121a602c411f8198833f0b6c0cf423f800a175c26684fc83334df40cc80b2841318bc31986d0833316b416d821b00be020c0af8199021610ec1ad8209052e446c88e84b9052508260af9342833316b416d821b00be020c0ec80ad033208fc082816506be0c3c23990928333086c16d81d905321e8490f85ad00be02b42598199041205940f6902b033a12dc2ba942b2045082610d82db096642447fb84b7020a422418785450aea17220ecd07902ca40520ccc2db0436017c056829909661e849ad879b06be40ac25b90230a8a172407fc5190b1502ce0ed80b3268e0b6c10d805f0b5a082405684b301f6076c032815f0332059c2dc8f7301fe021c84980d1098e0bb484b41998b5a082405684b303b6057c07f81d90a9611d41da40ff8bae4d0c2a385c101fe15d418740b380be086c16d81db268e16b410480ad0966076c03280b302ce16e48488f730976021c0768199212d02ce25981db00ca057c7f080b309763f9c9a182ed0046526c33740b381663f82104cfd102ce41e20edc1db1fee059c7d241db82c605947db40318062418204dc21b05b60a643cf92c303b500c6007800121a602c40189201013505ce30086d08137057c1f280f705b6082c0d581bf02e60b6c10d82e9053204143cf92c30c6a3d7c04d8287200500c601883e5041107667e88fe31fb2076426180ac841303dc0bdc15f24bd00c607b815f07ca00c410982eb23ae40bc0eb81631fc2176c0b880b389723f8a018c2db0436017c01880b31fa23e240d88173850e124a059c3e501ee0a6458080b3041205ec0d58287086902ce041815f02c602cc7f081ab07f6083a018c3e501ee057c0b9801500620144177911b1fa2443c0b18467202a01d421d874506b6483c3ca42ef85b6086c0af81d905321e7c3d0820b2586487c0ed8185082505ce1f28172847f40ac25c902c83b70d7c3ca417381ee00140af820b042607042f186a10e2102ce082816305d23f42058d0d30436000400780b308ee3be478080b11df205cc0e781db1e560bac1eb8171096608fc7a184c7098a3cfc3a88f34847f0bac97e41db82e60b6c0e7821b00be057c056823f05323bb43cf87a125864d6c177821b05b6042c0ed8065096603ec04380d083b70bb421d8f4306b609bc33883ba82e73cf41ee8f2b05b605cc07682ee82e70b6c0b981cf03b60bbe1778ed483b70b6c10d805f0106021c0ed4173809a014c76a81731e190f760e7821b00be057c05684b9096e3cfc79a823f1dda042c2a88156847f086c16d82990f424d6c082835f05d207b43cd40b19e023b7c2ee8161091a02c20b9c1af013502ce86982db0002057c00780f702e608fc059437b820a0d7c239830e816703dc10d815f051a3be405981ab01620f7492f4173801e03dc86982db0002057c0b9823f88ee0f9410581ab037e08fc76a4173801e0004869817307ca0dec07b821b02be0a341058213035602c417593471dda075c2ed8f3f097205c2249cf89013642a221ac2e909c6040c04d8f5086f70a3479e42dd86e20dec0c3c409080e1b42059c3e502be124a056c08305ba0a4a000c00121e101de8f5826a80034184000868701aa01dc7cd409d8326084a03bc0010d0e0374869800f00ee02740bf83d70f0216947fb409d80ee000434380e101ba001486980b3001e425410d91c3037e0a9415f82bd052a1e7c66292c30f2a0d6c3af809d07ca061c2f2820e813b446c27d902a80ef000434390d3001e01dc06e90950166034c1ee82eb0e9a1d948eb809d015a00d40818128813b02747d240ad835607fa03bc0010d0e038406e90d3043602b4059805f0aba3edc8488103006a0a643cf92b725861cbc1f68077253a117c21a861b0e4e42222aec0010d0e434c00780d30166038437283e5280615720c2c21b030a19ca2aec0d30166038437280ad0aba040c01a911f0436017c14c879f256e3314961872f00ee13ec94e83ed08be10d430d90230e4f132c22b455d9fa215747d246e58436446c7f0810305320ba43cf81ab198a13ec0bd902a8d430afc9164687801e0a347a046358f2a0d6c3af40b19e5602c476f45dd9dbe) (ReplayFast.packedGroup 6 0x70e32086bf0c790276060809c834b117c50f418f8386028a094c58300d20194094820d204d04a62c1880500d204a47ef41898182063a094c4f509da160c2df84e70326057c0608069002200d4080820d211a06247c9885b00ce01a48658035025206943a593770e6242c41439102831306d40c4420d841a21fa4a2c945207a06c47b84945836a06b47b34805831a139e106845f001a15ca106c5bf08ce160c27384ed09ea13cc22f806900ca14cc580815f197a0834297901b02ca41fa106cc13018201a40338065004200441068a3f042606e41f483d9128a10b480d90c5221a201482a49458e22193c4a24cbd960216fc2c1806900ca32f40b19028997b160c61fc0691fbd2c8644c86fc9603156c590486f8daa1c522dfc4ed0b06018c0348f3910de139c27a80cd1602057c0c681931dba3bfc2df85330b8d16fe031806900ca3bac0e8810100ce3c4406585bf05c20b5479491c51e412c06034858300c6019c78880651dd6139c27a845f001a03042b985330ba63bfc106821307b23ca40ee835f05c2201477b81bb03723b4c76e807f020248623cbc2170fed160e279858309da25122c1c4e709da119403184611e6614bc7718b0110fe14cc5e880cd0182156c3cb87210426160a3cbcb0110fe018c232855b08c23ccc22f875717a214bc7718533182603343888a3f0b072e440b085830b891d5e01080110c9e10b22c1c46500c61184799852f1dc62f4458085831722064c594458383a215d40808797029a3bec3b785830eae30fc7a04ca7a886123a652c01d2375314e0668021093130fe1fa848e9827033403187030b8a1dca4b4c7b3068d259e4b38edb1d8e06bc76c496792ce3b2c0d88ef492cf06d40d68ec890ff03342e34189812e0624094400d8ab200320c2c0631dc500364b48967001a06140a3856b0716233a0c2c967182500364b38395018225a40af821310fe033403285c71ff5000e00680030309304e2b5892690ff15ac43f496792ce03345f1c5c716012f4603280631de52e460318f069717193c3084b29910a2c862768880827f050c09f9202960301a4031913914b311947a449a38ca61c42287c6dd0cc2143a4b3c0cd12ce268a4dcceef02c23b824d1c96902be03044d189690ad6018c4dc8a1f1e8926e64dc8165213928fe0608213073e083250fc0cd018214224dcc065206d268e1ca821292f743644b7d1390c4645124b4c56f10f9259e2ac85c692cb1f5c43449558b2622024a8c7b3069121fe494887f03ee244a483c16502ce3e9a409c88710fe10e4441481180d2019c401c5f70c7d1fde16a88128be7204413544f989f217cc4014045808a03a403e47e1896a1284247841b0fc21fda482c4d908ad240606280c30d1123ce1ff94728b0316048dd414f83ae04140a746ad881a1b42354c6a90e161ab2477c1bd09f91e5e0eb8105035a05843cb48eb8856014c30b42c985921bf2469c1cd021a46ea466c4d5081a1262465c06502ae008c0684899909a207430248978a2e225637886d091271c8c8c748618bda181242fc51f0b0a138c2a9485d88321812424c8490f92181c35886b70df246cc1a548498f6e214c1a586b30df12116387870b2621210e76282f90d01167e38781c90b3e071a420c5f70c2120e619e812f06b120de32c85f10c8d10862108429005d20d61d783ce9057014405548298fde20f223bc4771045209e043808b0ca609741664825849e0b1240fc82511f61e844498591103d01de03b8074904b163440fc0ff11e5206e277868e903302340448588902f205c7b084a11eb9205e25284a9203d200644c858f112d1fe632787108fa3165c2c889348f5f0cd409283488f53021c04481ca8f430e7c04380890f4119de26086770f5e39723d0c20703911dde373877681ff023404480fe8f1f0e843c7479b8e7a1a3a3ccc65105951e462f686068f1f093c1664755810e02243a8c7550ea23ecc0d88f6e8efb468443247558eaa40ea3b2c76506cd1da637d8765845a215a3b1c08d0112147c2c54761810e02240e4475f836a06b47b547559f5606d47b24751835a06bc7a7422f845e08c4368474f81060b4c72e474d92fa0e9490a474589820fd431184488e730b840f092988dcb1b7438b46a389b2116a024c04900f91a863308cf88d0f217c42546738bda456a2a7d1590df11026290854f08121b42338c555042519be2f686088c971a4431ac73d10a50dae164915086c70d8c359836a85d70bac1df4095a65a0252317c1192375177622f85088b831cac3a345bf80ba51fa0c8c0f1032201f22dcc5fd0b5b1bbc36844e585a60c2c272932682bb044c0ae45a589ae116a271c4d109c5157615f80ed245915462f5860689ff1f1c40d44fd821a068a27dc65b0e2d138e202845689271c6c388448d8c9e1aba23bc7b9068d11ce28c8530888b1bc42a944358e420cac35344138e3e1c421fdc335075e0d9a1cdc39b0e210f7632d864a876b1c3c38686a486fb1c84388437b88221812187c1350a610bbe2fd85f9005d0ba628c858485bb0214041864a857b0af42f342c9a62e0f3a15ec20501a10a6609b8358852f0214041823e8527213c417423f8bda193211ec2f1078d076e04380eb01a107661fe847108a9067e077819980a248520c2c44502f71ce403a4179a44e1d3a0b8c5bf0a3e1612081c0c50186)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb5404c84370ea6050c10a41558ad2156c0aa819317220a740aa83f7019a04a44a7853717c50fde22f83f70c4913d6993934b0e9d07ee0e8810109ea33143c481fb036a3e3a002c0dd000a1a1c40a84f589ea44b20aac15508be0fde2b48a1e82ab0a7400480350326057c3a380dd02aa01c401a810107ed05562328f9f01ba00d403881b502a91d1e232909a8483074406e803504811cc62aa856911051a1e3ef80cd01820044284850b0e9a104a2d7c537110513d60ef853702990fde3a391e90182004442c9214853b117c00483f709ea36bc0c9829d0f1a058c435868707b202742ed816300d2019c02c90cd226e441489c82d501c21cc40ef85ae8d0f1e340348067219a44dc882911705aa0384343463d860a0f4214ec29d07ca117c0348daf0c7a1d2e8938467226d18f606580c1004200443ab83310ca610b22c1c2870c250a762c183e500d2018c3b580cb0182007c0c9809d0416178c38883a5053a0a1c0348065205242cc8758f9502c60aac43a41c18182064c04e820b0bc6070438845838182004490a855d245a0e941f2806900c61dac38885e3013913d60348583211d07760ee84f48b07160c09483f70e96002406e80350c7a1e32094c5cb02511e360348065205119e60e886788b071d2c2c183f70012019403490250202059c06e882082ab04040b381548e9700240d581b500d206247ca463d83a209022c1c58303a2019403481d5204e175c0d2458388be0334060850907ee00240b380dd006a160c41987888b07172c1fb800902ce0374034801d03f606ac2c181a3128917762ef87108b0706ac0c441298ba204a204bc1b501ae025a1f3c41108e5052636585308013117c06680c1001214240a441858a2e14c20a4c3e702920612224cefd1e06118477f418580d2018c79d800b9e6611847a3400982920f9c034806300123cec0318f3300c6002c2f08f06801711843124009829201a40318f3b08be0614160800b0b36078c38585e700121c2c06680c10c7a142a004c14900c6002476b418f80d2019c376863e8017061416083e70292063c38885df089214dc005444980ca018c774826588c23bba005c55507ce05240c282c10892063c388871f0e461c044ad895912321b5437d88530e7a255c4388185098607540a4805904ca24c40c684ef11061a3c0f9800a8583166c066806900ca018c010801d0d8e1af4381849f28ea46f42a985370fe62532083c6350d1d00262b383e70292018c79980d700fe06141f38149089207545e885370986018c02c83ef007e0b041438f271dc60b540c693c9020e4cf400442c188c2063c22f80cd0182019c0318f47056a2014147418f80ca018c77985370196018c00f8583031e3b8c76b818d050e1fdc2aa8f27053a22ac1548f1c831f018c160818f1dc5160e29b870f00c63b8c7878619031a0d543fb85550b0622fc11c89528b07155445544498292019c0318f16829301a40338449219a36ac01c8449030a05242c185dd0bc21d2c0ea80dd0bbe172c002806900ca00740088fdf20521c440c68355027606ac120474b80d2423a2eec0cd0b0603042ee45839b56119c224858285730d7c3fd424182ca02f605e80708293112461f81490436085c0658069003e43ac85982b9053905266d5803908ce11240c2845f00d2019402c801d00220634814913703be287c6d785cb211e03740b2886b00e21d1c3a5878d0f1607ec0d5813b0aaa0d141ab8381110642cc43d8149048210543954099855a02626d7c5e1143d36b632788409b570f9c2248069224d32f642986fc88931194231818507ce117c06680c100ca3f5c8959021031a142429b85e1210e05942aa888287cf061422f80cd0182019465e852f07ce11947d48fe90a6e14242aa85690bc2220c0b28fbc87cf018c2978ee284cb24c422f80cd0182018c285895709de3b82004c4490012099490c43e187ce0f8265ec52f187d304e0dd9214960319843134109821211a243fc0cd01960084a3a885ba3ee001a402c5a90a151fde00e801107420e9409d47df819a03043ab850a8d0f0774a1246418d0e46ba31ec0c100221d344be85bf8ca21c4221bc2d5042e0ab421b418f818200440c74437816e026421b8753258609aa1fcc0630c821d721b0d20b234506161b0806307f206142eb8f48830b06141fc85bf0c7a1184031852f1e6519060668063004251d4093c1270ed918f61fc862580c63d1a2dfc3f707f30d84034806700ca0fe423384630aaa15a42b385bf226a432481285db211603740b281d11116220c36c86f71096455444684f50e3116fe03485d722710fe60c2836107f2175c297912b00d2119489344e7a0fe119484143f98a5e44b21b0c18506c20fe422f80630a5e3ccc23085be87f31194273436187ee0d841fc458380d244da1fcc45f00d2449c233858287ef01a40318f3a86c314bc0c2435d909a1ecc8d14185987e117c06680c1030a11947f48feb0bae1422005c62305c64a64946844900160fe41fb921906c20d7430fc6f70d76212a1cdc01d00221c84388839b073e04ea2dfca1f1e8d04fe2fb861282131f7c42a410785aa01649998e5d0fee1cac8f086250c3e041c08482690d7604fc42586f7111513d6170942489cf117c29784f508c6139a2c1ca1f226d13d606680c100d2142489b44e7943e44aa106c7b30699) (ReplayFast.packedGroup 6 0x16346924d6f9ade164c68c4ddf854e1ab2693c1310ae52dd637785ff0da1028e02680ed01452b265ba8d6f0b222b225bac58d0b2a2af25b2cb650b1e2dd268dcd270b1a164c68d4ddd97ca16345ee4d279a4e163c6b84ddb991a323c2c78ca2991b16342c98c8c9baf34742c78d669bab29dc2c68a789ba710442984dd18822153a6e7c055085920864108b909b9b047c8d14dcb8bf6091c3094dc98b262b0a6e3c5f119e5371637686d08d671acc4194dc3823e14c26dfcdbf1b832a842c98ac89b7f165c2ca8d248f2f038c3cb45cf875e454443d884b0b9e36f68aa91aa9b7736ec2c98595153129ce5398c8f0b2e29e2539c5930b2a29ca6ddcd1d0b2e2b02565cdbb1a4e165c5654dbb8b2616545514d8d9b1a164c6974a399b762d942cb8a389b77164c2ca8a349b7314646dbc05700a614c26dac64f109d2f8e3278be28e771cec37c4dab8c9e36aa2a7c54f10c136ce5c891dd1ae536c65628daf8b1a2ae23a7c74f093936ae427849c9ae719a436e87148c3f0cd430f4d4f8b461c52679c43919e61bea3e3c7c7109533ce42987cd0c4d33b62f886690fc133ae9a286ae96031bbc5804cc584721d063a0915082fb0cb40be4c53809e02aa61fc2fd0d511ab619a83468817102c3564be38e361a925e8c23906992e462f886690c8d2ca60279214960309e431f4a3f864624b24adc0ef2429255e206860092ab126c167495389921354355494f899212624a6c3230d5d251620284d109311d3e206874e8807100c434492d84a60b1a3a7c3ff0e9d1d0619a874092270d2419a8b9c917f07c40f68a04916f0c7c147839300f91e361ce878c900b201437d48aba3661bf244cc6f7235e1b6436d8bd8910b07c44cc488383da21ea440c005125921fe002891290f70ebc1b54875805200ac15180cf28e521c63348d7290d70cd41a54867a65e1bea42cc323059d1c5e37083af0e2d213e20691c6846308c411186128b5f1b5c2d788368ea71d4c432483b8cc2455a419c7410df9209e26a868490431b542d74815909e1bf2409c83b0d1d1d0e18f874290171b7433087149013196c3348cec900b083442647fb8b56353a3fbc71f0bcd1f8621c86268fbf196c094478d863e0b3a1f0c3e119e51e26065802e8f0f196c8ab435d86ba45423b5c3dd0cb61d5e3ed88670e2d1d4e42791ae8dcb1984372474f84a6185a3a6c005116d1d2e12986188e8f1b548ad474384a60b3a39cc29307b90e6e62f866918cd0086010839a89f3038427c47318dba2c021f8c3f10fc119c602f8738886f13342e3409989be10da01ec03d013112d638f91ca87f304f4405418981c6202204bc4b5031100ee01d809685830ebc8d5414b80ba052a05dc0810e06021471791971c5a020c71293311c464f7471b86c50d7a19c2010c01f01960a8c00e91bd24660194031849f087a0414034876b00421c0c06694730eda12f41fc80670eb20b5416087730b9214cc0eb800723ee188405d83c68d0f0e844134681964a126433fc51907fe14c2338c6230c8623fa312c4d70a8a07622f9c2fd07d5177e11c82b08b7f047c1a645af85261bea2c0c6cd0c7d157e06f800280e747b4039453987b219c2054c0ef0151000e00185f2894b1b8c36c86df1b4510de232874a87ef0f84678865919ed0f86330865b19d502560198094853b046c2c04221842e0b8413441fb8a32161a0e0c5ff005d04a636a8128834b0ff4193418987e2128424740d584521e1a04ac0d5012a01c20aac11325a5050e1d280db8e3e16fa05ec22104f9002e33f80cf0d01002636b85eb11321be2002c009000a0a7406d806508ca069481a4009800a0a74004845f0016036c23180bd0bbe0194031849f0e221f7c81040bd8bae178403280bd0286075481b414380ca3ff205ec5e100ca3ff405e80c100ca00443a68f62817b059c06e80350b9606d405e40db80ca018c0028ef2801700145e8829d000a01942329034800b0a74005846308ca036c895845f1b5e0554004800b02c60a7406d811f08be00140c28188800b00240058163053a118c01a80db0202117c2e585d7210e037400281fa8017002414e80db0286058422f80630016137c1f0414381b6055414e800908be050c0c4811f030906260e085728287036c0aa829d00c6050c445855f0016220c2eb85371e91050e0aa80db053a002408f845f00d2019c2aa8883102614dc29c85310dee1b04365884b0c86455432b87151119036e06d845f0012050c0c4816307c3018c7a38daf1e0d07062d7800c8313055443e4143828600240b0815512a9050e004816102aa2214004816102aa0a7422f806900ce15542b387311026222c29b85390386195c44681298e861c5206dc45f02aa0a7400480630042004426f80db02c204a4442842d0aaa22042b3881309de17dc44487570e3e1abc15a88110c260f8438886ef06a60e6206dc29d08ca117c0aa80db02862e4406080630042004443f8a3f07ee10b43888653245a3b5a0a1c0db053a10dc22f829d08ca018c0108011085a3b5c43f80c10022062491682070ca6070206dc29d08ca0554004803b18a6036c2aa8b910bb611940318f4114b2129429b893081b7117c0108011086e21fc04e8a3f07ee0f943888b29085a036c232806700c601643078f171e823c9c78784a5028510de2328b9087ef0fa404e4143842e)) (q (ReplayFast.packedGroup 6 0x3a640668423085603247619189071215cc37881531f130a0c1bf4f4f8d1214241da4ea988560cb419583891a353a662fd824704e208ca1cdc2870735346e916821303990e6e19583990ad20cac18d864f0c2617ec365832d0c32003c21584231d321c347a78ed91a3634945fa91af109645546ed839b1d513a660988e989f0b48b44be8f1a9eff0e7c10381cc9dff0e7c3908ec70d5e080c0778efe9ef705c40684f738dde18fa75ac42b1d693dbe28c851d23753dae3d481311c3d092e2fd824b0c253da6998863b1ecf19f41514f658186084a7b0ce9b0a1a3afa7aec34123753d463b18edd005d3d3e76086a509b61a22159c2b30546030c06782f31e453d1659280069e4714243544e918a92061a207c521081d12962528e90862f0b341678317054504ae1d181cd039204ac7914f43987a163c62d4f3fa5b21d7279ec953000d3cd6211851b0a613cc67988c4f0b1e30c2798c58d1e57164c6174f2995f6164c57f4f258b2630ea791c089005d3c6e48086a89df3023477c4af1875e2bc2749c1a11d253c4e173829e912b147c44a4e2f9d1238ba77fceff0e213c4608f88aa9e1f3b1c48086a69e1b24047634f0184460a82737c113087535266a48e6f1abd3bfe99181c89df30ffc0174ef7893a17e41ff8616829b0be41e341018202053277ac721064a0b1c1f58eef85e20a8a776d475000d1ed63da83469ab712946ad4e339c66162a774c2f90d113b8626b845687f71b841fd4edf9e4a43ec231910081974624017850901963afa76ec52703423b6476dce470b153b662c28587093206848c447298d5a1ca41fd495392a62c92763c6af1d8e1a9a3b2c6d50eca46ba76bc6fb1096455468d8ea91bb53b563778ec30da13a7674e8c149da70ff47654a59a27229648a04ecb86760cf40174eb58746108c75a4ec3867e3b0a764c3710da13b1e26785089d870d040174ec1899a142275fc6890d513af677985371e753aee38f84130d4e1f0c0034eb98b8e136c26686a89d6f1c5436e8c769d6b04dc758423184621aa42b182a29d674ca4003439b9d5e164c1cd4eb190720d6419d802e87370e6c6304eafa8d630da756cc7d0cd231da755c64f05e608c4151453b8de2148c1a086d08a27144c2d5853a9d531c5438b8b9b0b422e62753cc1d0b56306a5cbc3af172d3a8e277914693e727cc4fd85ab13e93a865018e9f8b3a27e274ec3af17490446604858f1809043e08781110da13a6e06282129d33064c0e64e97866a2e6a74ac09f03913a4e29385869d231b5c6ae4e8f96d613b45ae4e8d8cb63a2e1d791569d131bb431d4e87a03e3ba4232901a97572eac4e881471941337e665858f19bd3a162f6885c9d0734f46c3c58f1b0d3a0636a86db17fd39f62d58e0896f32dec2c78b6a96d32da42c78b7896fb2df42c78b6c9cf3073473bc0ef001d39d6500858f13dd356e36e8d5a878b030c1e24e7387fa1162738c5ed0c8d39be2448d0a8a7b16ac29e4e6d97ea1bda2f9c7871bfa0ea42f94e6b8db6153a734c239106720cc35b85b49ccf0ebc1e6453d8a2614f23f0c6590fc1204e40e881288070ebc20187169ccb03142e44e1ba876386a731c5931781396e365851b1bf5390e37686d1038317f40e04dd18bfe390a2dac5b50c0d1fbe16b80e7239d1d4e3a9930a8cdf3744298447788ee19ba197c7ef065e0d341a3811f0d6e396c2984245848a0954017444b8dde09e42fe844b0c7d32f617a81c28b6b1f2465e44f58b6a1bf2169c2d309e91e8e073868d05b2473230fc6db0c3d16d68ac879085ff0bfc3d185b49cc32f6c1d78d709cbf047c0b44e5b882218224f9c5a10b4627ca3abc7570c9317b432448479bea211a226c44d0d29396632a87109c631b647184e57818a171a3eac73d0fa9045e08b81589cab03e41094e5384ae18526fec65b0c9520866fe88209ca301440e54e4f8a2616748ce4e4d8cb61c5a725c3050d2110a621486149c93064c9bd479783aa1e5a723c4d3093139166ff86352371390e139863e8f3f0864397879f264d39062fb86149c7f193c09f4e3d8c9e1862428c1c710a2072a71dc65b0d1d38e6025828e8b5b17dc2d64e3784b2186271ac3350db60d92719c4d30b8d38c62f8865919e538be22a81c297eb1b5436d86d717e924a60028925924a164c4944e2d89a6382a715c4f109e62d5a714c5f10cb21922693cd270a61389e31f863904ee1a12712c59316d5388e14383ea96cb2d942c9858d16c5388621285729c3f02fc10987609c3b17ec1194ca99952163c64c4e1ba32e37a270cc4f3229938560e381cb01d6084a709c5930b1a2f02708c3050799383e12c86149c170ffc24c4e098cb621ba703cdb5093137e632d8df89c0b164c67f4e0384060faa700c6ef04f217dc31d4df58a221ae46fa479b90a613bc3cd464b8c9646ba6ffc6610d1d37f68d7884b22aa15e46b94dfb8c7e18ec26c84549bf313cc083c107235d37de2d587149beb46c42984df397b6163c5e14df1881a1842591c009164537be2cb8adc9bdb10e4398496984721b544b44deb87fe1272455c8ab069925a68d7915b109a1adc4b44de98876154a6b5cd6b0b26163468a4d6b9ad6163c6904daf9bd216546d74de99ad616445624de78cae1a9a6f2cde50b2a164c54e4de59a42165c5624de38b2616346884d6f875e4c2a692cd6f0b1e) (q (ReplayFast.packedGroup 6 0x38448e855f110d0ece46a88dd11ae04a432b80e086ef109432988408297454c42591550db201a403380650b464c2c09483a90cae0dfc199896f076501ce707800500ce019403185a30252052c80490691e2a01cc7e3414b80d201943118ea9211a409c7ee807381ba052c01a807286bf242c0a088f722a6212c8aa833506be35bc1bb8002876701a403380652196402430e85350d750dde1c989108007242c47b81410b4604a432b835b22a6212c8aa80050dea03342e3806900ca018c1cc800301c2221c40580111111038603480670385000e8a9884b22aa4c2c1d985a3025221543f1873f0f761b640a383691de2409c46d84c5000603840fa85d486bf3a6447b4141926223da02cc6df0efa4c2a00fc59511ed003602c89250c52007c37580cd0a66171c00688d111ee01a40a0908d03ee23b44454141924a027202cc9250c52007c37580cd0a66171c00688d111ee0304033888100b215b4445821303ee41a202cc629003e0034440856d124a18a400f86eb019a14cc2e3800d13062344463887311ee0304032806300b2222c10981f71e0a3fec0b1835f028e05041cc8fbb10c61bbc1bb852f0f6625dc83d9085069a10fc01c84468dd718a400f800d1231007e31488f7122a24643758005003d24664ac85571101245631488f70a661bfc6da48ed8ada2202468c8f71242003437589230b462462314c8f70b26245431488ed11a118a647b86290b46252248ac00506b6239437a89250ada0e62433c235051d18a643383890c51233e2c989148c53001443386290ada233a314c9270da61bec4259155000a219c160856d125d099e1338628924f219c49289118ada21fa476c6f111d9219e47b89250da60334060806900ce018c109891110fa001443389270de224642e3855e924f249448fc6f50731219e49286f507322444377887d124a030410986d311ee04a400280cd0a66171c034806700c6157c48e8669123d157e320812905ca07dc834908d1e0a219c26288db0abd249647b8e99124e0e0c75381290cae019c49386f5124a1bcc03481c29d5301a40318f390c463d2a236c33508d93a9e47b89251d4e24c62c989309d4f23dc2d18e998b26252271bc5cd0d1d1d362b6874c9c1f195c09448db8c4604a21afc6d30e321c541af862311b61bbc4bb4e0788c644aa493c925121723dc002890b001a007e2b589270b4624ba008c0630656019c1478011003e10d468d864f04c136d64c185a312b1235646a85a311b924960028557124918d634886350df136ae0b181611e0d170611a88aa81c30384072816c80eb170403a4769866a1da41b44d5b8c9208d414882c69a37194439083250d4d33ae90a82ce99571b442958358994b10945c54b6980d2019c03286ef1ee61b341bf41498ca6052430b4b3f8c9e287e2128840936f08bc1514447842e111c1104743873a1d0a080c16102011d1639191de81b3194c3a5403d81b200f2125c653049519de042867684db188c3a2928904d904060e881009253011c03e481187421c423c4c64f0c2511b609291b48843165c5e4439b99d61a92118c341067e1bbc40885f7089610847078ec2803b193c00e83a304ae184c366829884030224046858a831f1c34357401d8c9e00741d28253064628fc30982cf0d8a027c2098eab0461044637782791bf5032e2fc84230c2102b63448f22803b193c6e5801d195202b46d6842301961c7c35386af0cf619f4282897d0a5214bc2eb85e11db207140448ca501a1032e0568dad084617dc654801d0c9e372c29480cb01fe3b7476c802f031e3ae2065c0ad019619ec703867d0cae36b429785290c9e007477f84230bee32a46e582010e1a1c243578ec7143e25f428680bf005e04440e242018bee21441e180072376044608c86d10b5a1b4c76b8d24819702b46d6864f003a3bfc6e5842319521a9c354870d143e3dac6ad802e815b32a400e864f1b9602b438f86a70d5e140406586110d9617e42988689025a031c3c440cb803a193c056871f0d5e108c208839b01961c242828ca912fa15a403e850109be1a9c32b8dcb0a5214bc2aa85d70bc207143448e071db20bdc759828f0232044c11a860d0da21b4c6558f430df6214c3e5812922ae04447538201125211b45b48b3f10422d12236c8530f9621343d9834d08da058c7fe492987963f3c0b381611dc908064df9147136d032e327871f0d5e140475d84131b6a51d2056c01d0c9e372c056870d1e1d02b6327801d07363dac4948f0f0e0a32a48a780cb0c32184429886cd0d7e04b405640cb803a108c327839b1ed632a47c2852f039a346c10080cb1ab73b747984d1b9f0a07347b080c31a3532a6327842b1c6d0e6e1cf8721086a3bfc35782070a023ba41f5401d8c9e0074143813e803b3c4c1cd801d076b17ec1238271067e08ca00ec64f1d5214bc327832b06363aa474c832d001e10ac21185551b563d3c011801d1dba034438f832d0c9e0cac280917b076a1fdc32b81e3195132ae62c858f187532a617e8ca9190a12944338cab0b1e326a654cf8d1ab632a41e887cf22aa1c5462585ab18b13e368d788570fae0f440884f4fa312381c34483b51d6717842eb81c505d246ea6d5c64f08261c0c6d58eb29d530a1c30c4e9987363c4c18d832d1d323d3c2978ea89d3310ac211831b065603240668ec30786) (ReplayFast.packedGroup 6 0xf0a33cc1650cf11a7634e86990e213c565c68601233e005c09d49838e36260a38ec7230e3a0e62769c0691da53c4e40b901c811f023c5b48fff055a402a787c18708a93c2e061820a9e13196c3244eff983e07dc601401188c600420bdc1c9009a071a008c17b00213b9602d82d52445084605f82109db30e7432888b084bb0bbc12e82989daf0e8412e8eb092b701344ad4ed1830e1162226c4ef08993b3e0c589f28b3f19442cf4ecd89e21a3a6bcc40d093921c66bc88711ae92166328825110b13ae628b851b022138863908651064a1aba6b8c6150c321b343878358885317dc21442c983da0b226b4c3a5038d352e36a8d4a82d31bf40b4873f10a911462fe84510c71352e6b886d50db215546a54d4589de343a5c6c02b003204ea155c2ab1f0e3df41538f8295bf2b7c0928b8c941b35142d18d688ed328342c989ee8c5b10e431647658ca2142a21fc5eb087d19be28c86d50cdd0d2e32c868e8533194c30b40378dda00dc620407787460a6201bceb918ce1bb437486d30d82186c76689bb028e454c42688550f661cfc01b8e2118c100de2988d27023e04dc22f816902d62d0406e83350ed20d2c3b282e1042e00dc03b4e219d9a1b4c37686e9082238842a78c5c9d9b319c37686e90d8215b46938c1f082246bc429873d18c2249462e801d18c63b266188ebb8cb6206a61fd1af075e215c8ab87d70cae30fc1e64eb98dde2e6a23dc47b0a613ace12d813906b13aa63298253027d1f9e25c81e10fcd0df61cf837c9363038c75449ab9356271c1d789b09d570e7c1f542ab9d56437c15590a69d570ab415490a48d3f0bb434f83309d530b6494c41838306055c21d85430a9a3b22753c0fb1d4d18c631886370da113e601c84f89d4f0bb49754ea1803201f274ec461086109be13791f1029d3a660e982d70fcd383e2a381129bab060c7374dc3874a027c0e64db58b22344246bc51711ad1f1e3288323121518ae8dc87c70c55303e60683af17392e7e60783af173d2bc657b8af11611356e74e8c848c5717ac3154b6996d20aac1538f5a96d33d5c1549000880f101c29849ff875e2e6a4f9c0f51251272e1d78b9292c707b4201495f93aa164c4eb480188ca118479947998a2e37123c7c013004a09844e587988257021c04586510f1d006e00d8087004e004c01280ff0fa222f40958800927f03fc2b288c0927724fc2c78962926b03fc46047438ca61d0a460c8c11276163449a48c18b1e164c4af48bd9182163c45e4479810e022c23c49cb802600944e54799874a1e62446c3a3026e1ea2160c88d0581272e1918260931f0aac1548fc093070c8c353497985060b124bbc6c30d9a18e23ccc08701161e620a0c64f028125264a489771d9a0a9c768497785520aac785496f8bee1ba431f827f027d259629486d0877f031c40f83be8b031b0c2c04959804e004c21649499d9e3c241568f18926300b40158342924f09e41918651051e0e2402282cf058a1c3435786a701ea3d9c00b807c924b1b642a749238346162a48ec91d1243313c2ca8a60923b16442c68a62923337542ca8591194524562c9859714c5244616680ed2429242e1d0824f058d0d9e36f8147075e0f341b387d291e703c4024421d842e08741a348ed8d6e0d1a46ec2d504d51f7690287dc91b727cc7508a0e91b31bbc1bf48d78aa6155c482435f8cb20d7c41b48d589fa162a3d5c0170f5523462128e529193370c1a546138ca6184a463c4ef0d2923162b2842c9187037c07180e71e0522c63818710807b165c01e40818106020482542f385e60a8a3f8c4cb08b50d9e3df87f106ce1ae635c853e911b259441a47ad9f7a3d4c0d78fb0836b06d40d890428f170be434241fd83fa1e2c3d6488b805204ea444c58f13fd066e082819a910f0e7c0e448799fd211947ef487389a623ca431c1651f5111be8fe843c834b11bc0d244c98992382a420c4850b0920a60d187c9802a1f223f7c057005e108c2af47e38c1a157a3edc219054e13923e4c02b08591df6216802d00560d0c200474d9492163c5224729809611fc03e46eb8ca6184233acac3132e07dc53e41138226055a268c0f104251176268840508b918a631481f703e2263a314c9cb03de29d202fc05d00be0da230ec6510ce917560858158817b0bdc05e455f80ae098229ac70f0c2513162fe84510c7d11f632784250c31111e36b86690e29110e36585870b161034723443f8d1e20a430243b38cb6153c738835f89421a3a0c6c5f7084a18520a5c4b903c21fba084c1090ded050619587211c7e1abc3538619099e1a2448082f7051e0e4c025847d00f903862f687c90fb6356c30340cd8dc21ca204ec6e10efa46aa039c08901f2492a033c05b2781004625e83f50885003683a90710a6e3fca001c00d11ee01a40338065121605048a9884b22aa004446485a3261604a41d48657000622c41bf86cd0c86230c6b988c48007004447b890b028223243a688790b46454c425880700061ae48ce40118282242c06685c711ee0d7c04e801102be06340c9838911aa01cc46e401192160504006835f013a23dc8a9884b22aa1bd406685c71d32168c405814b025223641cc86570021027647b915310ae1f5c06685c707660e0c1c4809d01c222344bc892303ee0f3c1d48b6881c3001436c806900ce018c2d181290cae)))) (q (q (ReplayFast.packedGroup 6 0x81c7554fd5a35e212c8aa86db09f630927e2c6f9235e1b6c5de49cb9396300a547c22f05412a1631281c291cb2394542498b9316165c4ea4a899f8a2a3a543c5171c852a16543858f1509096e12d85970b2a332212dca890b262a12124c3a10a62030428e851b04b609240174fd194b6165c60c4fcd860a3d7a7e5c315064203427e3c07d051d3f162cb8ccc9f8703141054fc1a376072a7ddd1bb110d187e2088df50c3d21464288c1e9f6f133c2854cc597262be46628b3a9f6713146934fad999e164c6734fab874a14c41ef81cd1d361a0227ac4f5168d3ea67378e149f4f24c47874eb98d963ae240bc77b008a0732194c045057e0a3a189c3290625000e00188168d57000c3554525800614926e2c0031b893e460018f909eaf000c7ab4da5800636920bec00302f93b5e0018ed684bb000c12e42bd80060af20e0c0030381390e0018e4280d3000c0344f9b80064932753c0031d4d3b560018ed485df000c177431380060c4a3f7c0030fdd01ce00180729ea3000c7a84f7b80063dea77cc0031df13b2e0018eca9d6b000c75a4eb180063ac2761c0031d850916001824483b7000c0ed41f9800607e2663c00322f5260e001916281a3000c068402f800600ba47bc003229d00c6018858891d719444c148e58b2e164466348cfa25a44a42bf9056912310ac475853090ff02ac415804d0a6121f637685728fab18f43ea8e4a8f371e6c37b47e18216055a002c5f10fc1000e0028003071a233a31ac3ef083503067d3835880cb04dc7d4406388c6422a001c8e5000621f200fc6591c95000e002856511ee21fc0fb863511ca007c00180650182084c0318dab1f7918d62ab8004800704dc0014301860218d2032c00510fe01940fb8f9a80cb001447280c100ca15941098ffc803f22440028565003d3ea603b8fa78d9e14c27d2c65322c13e7612780769f37159447b4f9983da05a231ac6d70cb218d2472c56d0009233e2ab85650005001600288e490231944408487f919e159443f48cf919e23da74ac2031d29394602a8e509c0f374c305409981323d1c70391369003065c89240998132200479d4f979f2e30642788c269f2f13b42798c389f27165c53248518b26306208dc11b10a1197632e84e90d1d3dd632c86478c8e1a3a0d8d125223e191487141ad835a06c40d78fb8835b3d4c0d68f749f0f4cc416341818302056a7c0cae3157a16ac5584f5fa0ee3e1c0d7904e97b31b645ec4f13810601fc0428f809d7b194425a4817a29e14c21e5cffd20320f2c80946ab8e061b44292c5270a4a00ba16dc8171e263d7c256902a852b1414355421b84360b6c14a4d239d7a3d22563cac7153e16546914cd989aa126208ec5270239263e2d0859d19b1191e2508646852746e41498e28926f44bc873864522510bfe49b82fe9027263c7a941979026065a7c8c6cf0a36147412280769f1b134c8de802b28e93e1636186cd0c753de61d28a6c9edb163c55e47c38e1a1c3c3e1436586ca0f3a3e1c3230d4e0e94386870f04a61f0c3a549cb939630aa0dac1b51ef206b47b64f7d8b262a6a7b0ca63024a26ea7adca5b024a26ca44fc55512391f0e125848d033e1f0a3aac755113d008e011813a9eb3054c08e4f57848609440174f4f845618c413c83429e8715547a14f4b801231727a1c3a51e4518ae36b862a9e472454618859514b92b7e56f8a24958f164c2cb8ac68feb430c3fa90e29e333ef46d58ffc9deb07dc0f68a62958b1b6c5e74885910a32c456281ed1411303e6078c709dbb1b0c36486cf136d3b6636686c30d921b3c117933105e618ea768c119034d2f6636d86d517b135162798d449d6f359c20c8d0e9a9f1b7c6a74e03873e380a669c02919a53ace3908ed89d3b12dc74e44518dda11423f1c3a11d651a7e07d869e844f089c3f1461d864a1872262c6ed0989129637a84a48903120476742b38ca23bd2111c223056533964378eb6862f194418b47a389761e8a66dc6d919e509b6171826c99a7005476e453d8dbe14f2252c6d5094928fe3298a3e96eb0cfc5ba440787fa101a609ccd319ca168c66d40eb81d6304a6e2c05323590f7e02883ff08590f561ea83df0e21369e35f86cd0d8a3b426d2c135025a0702442c88503de07dc53f4885910a2742332c3010cca1a426d1c6571c01367e4a282e89b3719448b04169828e05a25b4c4db0d0922562308894925f1ba42fb813f125b09fc6fd48ed8bd6217244ac5eb0c4d2206329839d063e24b2409c8131b3e19a46d248138cb619846cd41979b4636a432c8da6807b1e4c956803d032d045608a83428f870bcc16240798ca2094c71f8079147d1a6632d881310c1023e0478b691eb10e1e2fb8dc4870b03dc109436d9262061a1b2d1a706c90c7611c881d0f6623b4303416d80ba016c0b642f9890a0ba20e2cf6f038901a618e87211d55008617c83c700423c8c17c8f190f860e7c0e6810d25be022426d829d00d2171c3918f430e221bbc34c836d0da101a617c8f190f860e7c0e6810d2376008479192df0112136c08182f90e421c441b686890d322252010c7c3073e073417c8021070e0f1a010c06900c60be41d484db0b361a141c280210d2e14bc2418880870b0be41c283c6910300144408641125d3d0e26d8ee88d33070408180470d2e1a6407e4f2385f207e40448f19910e) (ReplayFast.packedGroup 6 0x271a6e9cc110b9e37a457f47db9986215c3eb8de916110c1e8d7884d105a1b543c3865b1bfa303c5788649060e19cc18287da90e715544394cad981e1e1c6354b2d965a37a46614bb59da6390a439c55b10e603fc446891c90e71bd41c687250782145c37685fd074604dc2988fa9176a1c0c003919710e6154a5dac3a31cb117f637e884d103a145c3768cad1b7617f4712891c8bfb17a42fe85ff0c0a2ed46e94e5f826e223403b8401048a04745544cad869e32b42984e038e4a39626f4c3051cce31fa35cc1470d721dda6ebcdd70746223409b8f910aca14c4208841f084e1bf4758884d046a091440e860b19a62aa26ebc5651e45353e54c8861113a2ae42c78a9c913b16442cb8d14911f10445258dbb0db6153c6f243cb828e0f2a3e8c93b0fa22274735888e8a2b1c94458436986d21452656c41117731bf4426881d1b7621846f24b6981860f1c701411b840e3dfc0868886821f1c1c368810f023509de13b8b691bd12b067ce806510720cec2138bb89553378c6eb48bf824609aa2fac65b1a9d1456502859513290da60a38515158229ec2c681f706d22ad228ac5950b2232b46b388bf06d3397c23942e1a03e2aa2135c7bb028e1ddc1b4821705c209ac3c9872b0bea145435d4db58e161c34163425f86ba1d0408f82350a621b2c30a424d826e0194298825f049916ee2dd8e8a95332a642cb8db488530964214501f8b2e340a568cd2d0b2e2b4280ec42501b13e1e36086cb1c4d33ae2678684849304dc1248427083e093c7584b9f973e0bca05bc2d5016d21661d280a110b131e67c3828e973f005c1218cea941b2e7c63c43a7874e1fe23a5c6d70e951fee50685a10ff53ffe7ff8a4aa037109c20f8ecaa02b2e6c2c98b949ff7319c2c98c3c86fb193c1be4e8b8a3e3a4c6f44bb3838625142c286c1176501a606180c504060f1c0344a4b9ff629142c98a4a992332442cb8a7a9b9319a47454bd58b2e37223a5c6d90db62f520ccc65106461f0c3a5825303320b3a594cb29058d093612688f6a01f382417c83dca01b1bd40ce4889911227b2805d00b153e163c55d500b8b2e164468b48838b2e27b44418d3c9503325c2cb8a809fc72ed4053c2730466029c7f1829e81db003c06180ed078e3f5a529cbcb0b2e294a804c5931871204640887c727ba001a803c045051d28d651a858f146d400e2cb8591178140063cc85729ff716547fd4fff8e8228e27fec5170b1602cc7124ffb8b2e2f0a7fbcbcf0b2e295a73cce8b0cae399c43d82fd03c639e43544bc5978a163c5ee436b98ba0dac0fb89bc9fe7279c4418d2e9fdf165c6484d1f9a3e31727f3cbe50b262f12526ca4d0b2e2f127f1c0cf1c5d3f860e0863a96a72d4c2c98b5092cb18344b2495592aa0a3a51fc7c3147d013e02780530399200e2fb880307fa37ea7ecc373051d3f565bf859316cd3f4668285971555281e2ca8a069a4f15a469345258a4a161278dc6531125210612c8247005d0f4e2cd8840876f0f4c1db4eff9f86179a0ffc4db03fe179a689c5910b2e344a6dccdb9000d19d6998828e8333067c0cc80ed1e3509ee377867d04f618ea0f8c67503da07c45034ac39dfe2b0a594cb2905953f1639083a907ae379c8ab4f7d88560bba7adca7d0b2e324a694cacd0b2e34a279fc58f1afd3c068cf853a9a3f164c6194ac39586165c68f4eff8b2a3df2766c01524593af628b85529c7307ec269867a82f705ec91688869c6b3a94003482988e620a40fd467b8a322352229c67b08a618e2712c7030a321b426dcc1271e7d063e387818e97072db42c98b8299ab3d0c1664ccb90ae46ba5dac139176933163548091051d32f624c82e8983b015c71c4c1986463af217cc59b05f121164228cac91c714644714bbd89963c3a5dcc41f005d2ede97a8eec861f109c1874b819c4a2e025dac12f005d2a6655a858f15312ece365863a96eb163c6974a2b8b7a16143a28495129d04760d0811c93671c0c28c8b750a62109c20f8cd3005d239e2c98d2c91c71c0c6dc87c4915f04b400148458b2632423cbc5a302511d4e66585971519199e050842c8b533d340228fa0898f196c76643fb87523f5a1b1ca2b0b2e2c2a17dcc29033b3f440ce866705f6308460f838d198a3acc2c68c1c85f7067433382fb18560d8c8d7884b0f7615a4320859b0e8a14042aa89b31832306c3bb858f066a307459d82e9026e1a0217dc19d0cce2ef417d83a9073e2ee4390864122ae166c32b86690e8a2edc2828555176616ac5da870305d222c42d4877f1f3632f4422436387520bee1958fd685b3304c2d085ab19a907564468f90833b199c4e58b9318560f04601819d183e1d4c60d855b13663bfc1b5419d98061c7c2b489b311c6239c0d591511d16190442588570cae131c2cd87bb0fae21ec73381e303aa07cc17e82d90fee4ccc2aa85051832483460d858f033a051c3bb8c1d07f622bc1b1833305d22cec6cd826300ee3e6c78082fa8ccf199c6144059828e016239dc1470b560272333c6671fb22e4c59d86db066a46d412d85691eb5199e7ec86671842309c5c98b3b185625a457c8fd5063e0ea47eb88508ccf3f646108fc510961eec8aa89cb184e239c5c98b3b1856300c8ab86db106638d432086e506d61cec33387969fbb2a4c2cb8cd09fb3309c1c68c2b13961e1c6124fd78e46)) (q (ReplayFast.packedGroup 6 0x16de6798669150515de3a586f7109a1e6480686f7109a20742bb89951d0a26322bbc6f71096201c3dd884d103a15dc4768a648aef17c42e58a950872051c66d86b90a8214fc334866b075a15dc2db880f0b311e6640e8a8b159a3a1454d44c186060a9c11f86490982329a340ca6b0e7a1f3432c80051c9628b2288c3bf0e961bdc426881d0a22321c65d87c3196914463a586f70d02213440e87990e961bdc42588070dea07b417d8c7318d6311c0048439028e05a4208853f023e144429847999432276c3cc8a128d03213440e8a8d15a62b3c4768a9c84bb1bd412e83988b4f28ec1e58acc84bb097437a82e18ae61944127832307420b3c38f84130782001c40885a684bb1bd41cc82e104a60974211842b0a5e1a0212ec3a11072097409c80c085c31bd41cc900d077e1d2c37b88530f9a0b843e38bef17d62fb40028bd28f8f40343a586f710a61cf43e6884d103a1f444308e8517961f1c5e347d197e62fdc5eb85eb1bda2fea170d00d077e1f44635874b0dee214c3e682e115a2001469447d1849e0e8480683bf0e961bdc42987cd109a20746f488611d0a1044060811f0fa2322c64b800519251f4637b884d103a3a143e88d09153e3e644f647d18dee213440e88611d0a214c39e87cd0f8e34144f4816903da2a6a3e3c659112a0d2a3e1c8ed19291e6647689ea852b1c7c14a4715873a3a52183c307049b223412647098056334a358c7090e0e067203ac05b00e901e63e180788d0f037c77242b3873a0aca008c03900211a063438ed688db1b6c236461f81c63a6212ec68704b9001637180048bfb056428e85308bdf31ac7348b0280bf01043dd833500be22fa20ac4150bde18122ddc58f1b0914b638f83a688a713bc8a643cb8dfa21343d9881d0bda187c43043bf8036247a1a2c59116c50c1e4468eb480370e3c00d429b8b2e2942139d12d2272118c7a44245a22e3cbc2319110833b0b3c16683150545026e04d89450b7504ae44e8a9c823b19ec24c84fd1c7100de385890a804b0bcc0e1401b871a006c1d0824f004a00dc3288323014f31e402282ce806f006c127803700ca0e0405385550bf9029e37a801b07022f6437c884d103a3aa412783a1006e029c1ac87e300ca00940ce852b023a04ac4a2867b1a9e2a6420c8233985e164452e412b83864cc41418285104a256c04c411d820601f415a82091f6e026201bc0250036093c75487ab006e1f1c19193311ece331201bc6f500363aa4012895908220e040ce83a1049e20e408e81371f2201dc36186cd1db21bf4426881d0466195c0958555006e3eac17481710a8a389a119c6cd0d8618ec31c82831da60284412412b8dfa213440e812b18f6218460791571b2d04ae5ec879b186e21846568d2e823b10445dc84110aaa2f6437c884d103a353c28c892307fe14bc7238828814f1b3c1a78530806f104437a819d1f8235ac0508861085a37746f184510db631b468e86570f3500961c6801b049e0e8401286510f8e04ac191933115822552012c01b049e009403283810aca17f2012c01b1d520e042088025084e107c208801b1d520e84127883907022b0480d8eb1005e070429682730aae08cc5ec829b0df2213440e8d4f1246391c4138bb2804b03fc44687d080370e3c1c680370036095c09f870f070238fc2fb8e531072108c2158245014e009404580bf018e0cc408e40a79d96029c0174245803617dc729842b0846095c09f87070f32145c2aa8ecb040223020dbc4231d95047641c8423085605640178087017e0efc44682ab041623844508877079622b201bc01b0bee234200dc381071e0e3400d83070dea15545ec8565033a00dc1d1888d026e3e442988411023a2e742a78ba0823b10445ec86f710ae1f5c08e8e79181a153c608411d97b231c42a78c7e806f00dc054ca4d0152291c5288a4508322492054c597172900de5ec8037192230142cb84190a9e29fa01bcbd90dee215c3eb83c1006e0ebc43d8c3f1cce02a47c581b714ca28a453482ad0ce500de5ec8c71187a165c20c854f15b9006e2298bd90dee213440e834500361bd42fe83a3026e3e447d485310ae6406c20f807710e609144d78037023a220c64645fd9596292c539887b0b9e3bd44dd4453868a114c00dc0bf0426006a229c5fd026e145c298841107463ea418386ed0dfa2134425881d22aa21cc36684530d021ac46ed85850b36151431c865710de31c44308cc28d631bb4441860510c21ac46b585850b36151431c86570e2a3fea441c36b173921ce09b853100ee0a2c4d782b51cbd0dae607836a860f0e3c1c083068fb729ac2cb8c38860f0e341838e810df2213440e8c6d0fb6223409b8f910a6210444308c7a8fb729ac5d1888315011d8e032901b00ed0c1e1c083068a3f1c0c3b1851f1c850c1e6eb86f505f621cc3ed839315ea0c1c2b48bd90dee215c3eb8dd317412bd61c98bd918e215a437b88530e7a2bd40998b2c95eb2fa457a8e19175d2cb637b88570fae3cc423984110a9e2cb23edc8730fb526be11a83571c0d1f6e3ed838d135d37a65348c178b2e30da4d7c30717422f6437b88570fae30446f48b028fb70e345ec86f710ae1f5c63887db17f626bc57a8baf0a9e19cc1828411046a0f3431e806503da15ea3edc6f710ae1f5c58487db0a9e19cc208823500ca305c31e8a6f03da) (q (ReplayFast.packedGroup 6 0x97c133cacb1b922b0a12fc25d22a2213440e805f02421554208886106d5097636d805f04ba1554422425d8dee213440e805f10c2104409081ea8493017c12486db0dee215c3eb825d0aaa26f462e8c0f235109761e585551682173c5a64249981a1b6c37b884d103a218420885170f6614c408f91a3167107ce0f98d2d03eb13cc68e41f38b2613bc6c541eb8aaa29ca0f2cf0b03b5019e00f8b0c80bf017c2b2806714960794170891e83cb019c0f2805f0aca2f9c0f4c593179107960f2806700be159452541e7a0061d320f2c91f00ce017c1df874b0dee213440e8565024210440b6c8611fcd02a632c883709461a3a033c05f00ce02a421282e10aca097c0b4cb410157164c59e40a982da019c1df874b0dee213440e86f501520e64090841110c2347a054c16d00ce0efc0548c73015604842f78b46824307549c440ab88220024695859318b902a60b6806700be1bd41d28f6b07320e94124406780be0efc0338565015629cc3a586f710a61f340fa84250aca02a41d581f310aa1cfc429873d109a20b437a8399028e17c4212845f04ae35c423e811f0baa2b1c0b4816b204219643478f7503ee13e2054c6f50732095c6b8811f015102ae02f80670dea15942128121110a0e6412b8d71023e09ac534406780be0efc3a580ab03d6079c12e8c910dee214c3e683ab04ce117c42a873f1096201c426882d103a1e444308297008610442b281e903ca1bdc42987cd0756099c42a873f00ce047c239891883d307a44c4425d94ea165c64541e783d602ac02f83bf0e961bdc42a873f03ea079c0b6888f06d1079e3a586f710a61f341d5826708be215439f884d105a20743c88861052e010c208856503ce07ce0f989930b2626320fac56506062a9c2c98a9483d7017c0f58acf0aca16546c441eb80be0484055816d110a29a4135811f001210442398dae83cb16544e64067828e05a40b581e503d6019a0f4c14714f2393c53b8473023e05a40b581f503d2019a0f9c5970b2a27920f3c25d028e05a40b581e703e6019a1d5c5f10cd6110431343038b2e165468042678be219b4133426b82d21654504416d8aca017a090caad0b2a15946a840ab80be0efc3a58c73024202ac7ad86f7109a207441688550e7e215c3eb816d1a521bdc426881d10c210442b280a904bb047c0f8c473123905b658c8c9f155627dc6a981ed0f2218f418141218e961bdc42581210842169c1e585950aca2dfa090caab16de11b44fb40ab877e1d2c37b884d103a212c63988ff00be0e841278fd1015629f44e7891b19661e44430804302da047c0908359066609aa0b6c16903de159465740ab877e1d2c37b884d103a31cc7e8824f0742017c63488610822030408f8565015307c40b48a07132d017e05486f50156017c37a839901520efc3a586f7109a20740ea813705c214c4208816d04ba21845ce425d909a20741d58bec82db2fac4308bf280bf02a437a805f01570e64170900c80bf02a41df874b00be05b448f86f7109a20740ea813705c214c42088861196632742f88cf30cd232e202fc6f507320eb402f85f101520efc3a586f7109a20740ea813705c214c420888611886336c3348c7080bf0eb405580a9077e1d2c37b86f5082a097400e88ff0dee214c39e884b095e130402f8a1b1342453427789e88983214c39e8b8715da45342778b66895f214c39e8b191ab245342778d0484bb1bdc425825d08420f2c5a2442191fe284402f8b84882b213440e81d5026e0b84298841110c231a21d6c0a9077e1bd41cc81d5026e14c42088c7305c2002463542e184ae0c1a055c0ab01521bd48068253060e0e620b6c74b0dee212c40387bb13a22eac65083ad197502ae05483bf0e961bdc429873d0f9a213440e86f5015605b41cc425d96de0f2c6a9416d83aa04dc12782e10a620c1c208886118d205b40028c6c82db355c6818659103502ae37a80ab05c20e62055c0a9077e1d2c37b86f50732214c3e583bf03aa04dc1278531060e104463980091a5635547518d9481531bd4054839880bf1d0402f835c81530efc05480ab02da09742cb8ba884bb1d2c37b88570fae214c3e684210b2e2ec44d68bbf178e16540f680050be22f0c1e88a5319b61c7c17e864f1bcd05b605583bf148e293c5288a430be2336c3348a56815705b4054825d077e1d2c37b84150156165c60240ab90ae1f5c429873d0b2e02ac25784c11616007c66640ab84ae193c65480ab1b960a844da81ed15f60f4417e82aa8983165c42987cd095e30e40028c2c895f27a40f684ae882b105452d416d982e05b454644af90ae1f5c699863d162110560b683bf0e96105453e8a750be216da20ac25d015205b412b83bf0e961bdc53384150c9e32a43c486191b4e02ac20888530f96297452f8439228e12bc7ca44158dee1a0442943ad88721ae42a0853f0d6a33cc3898cc282db0efc3a586f71096305c40387bb14fe26645698aad08721ae41d78adc81531bd42b9816d015240321d5c8ed179105b612e83bf0a2240340b685771fde1d2c37b884d103a3a14602416da01a15dc2cb8ff30e961bdc42688550e7e215c3eb85770b2e20b440e8791082a16444da829703da0b241e8816d075a0eac2608af0860707b416483d110f605b41d683ab06060a9c11f86770c9115de3a5857714e229ec53e8a750bda) (ReplayFast.packedGroup 6 0x1dc2aa838d07220e3c3ab85cf01321dfc1e080071ab614441a7852b0c620a3c05183668b9f173c67c8a91191233f45dd8cf50cb6258a047c08f02c625221b3c099085e223443e8366911b21f44f74799933628944e98fcd13491dae147869f03851d5e1c6801a88df11bc512475584ee0754237876b17f2051c6af41d5944207543ab8a1484ef35945138147180107565108a250cb6289a03bc39100ee0e3444a407783aa0a2c142827700ee0484446858100963b4a13bc391071e0754142827706aa15cc28b84c50a62012c216433b8d82396a13bc38d07220e3c0ea828b050a0f0441c827706b21b3c19d8573098a006c6ad8755005e012c298427790720f04023834f00fa02fc06281c1101240020eac391071a1c941c783c11e460e8c09b8121111a07542b988630036356c1dc87110f921eac32a8f9d1db209dc0e688251d363f2a13bc24f071e0284194802f176a09da245c1b1091519de3cc86771dc51d36797874d20f91a8e35187f10d49230600d8d5a8513012414488c0918b012c03e48c18a0a1aba44ac00b00360f0444a41b7885606da45fc6d10aaa1bca456c5e702062a12450ce6f09d607ea3fac01b121d122e24587f4859329145e689ad05922ea244ecb95075e301244acd5b100120a66f58e2d1051223e1fe88c4910b122c1fb9122818f0324063801b0d0a022a120cf2f20fa40641208fd28117023404583c11302356c0d848839d5a321227fc5eb0c4e13fc303487d9f164484256911085db0bb4198487b90f63132355c019005a02343558b2490f72e5c603483790aa1cfc0b547fb8ff620da43bc4ef225521ce797912108ca445a437c911058d13c68a484f08cff19fc491475584221d52245d0e321ee0aa47c5446f97fa051c6b143679a76342c5e68b131a7e32641828366835f0f041dc846f0afa122c0d7857a90c71ba443e481181862042423caa10b223462421c1971085211639984210b8a154a228ce330b0d09de13b8450892b12547bd47fb8ff635fc2ce8d5c906f1fec6c848279bca2b1c6df8dfd159520464db82c484db450c86b913d04da44da407c461225d203606f801090131c0c7a244f9a27613e47a647e38a5e02623eccfd70eba053496a41cf839e074421e91d1093d026e1ac86c3013618ba3e8c5451b3d1f1e70d802b093901c616b80708f8715fc7a0479fa136119484747999e321d360b388628e971c0c79e45ef8bde3bca389c46708ca43e235ace9101311a068438f3302ca4082278ccf9199e13c467346779b563bca336c2e3101919ae4ee89d509e2275a2f7d03508ce40822a0c5ef141613bc4f24495892a034220ac41515b50996743854104c919266858d3f0b563462322c5f70b5a1c1c30843f796362cca132c2651dd50f861fb83e08bdf13b427989ec8b9f40344ef45b7a06a40842568f62892333c466b85ab19b90c462858491099e070a038c0df06224e0c03845a7907e142a260c515126e118c2604599884205347174577818626da16cc2d91826263c6744033806a00cc7a944af9e3e118479043f787ee12ba2a0c46708c6409229fcf9f08ce3e3a28acf411e3a19147a6451186ae14c420386c10d9624b422c44f988ca450a260d13b22661914875403d842e00f446e44af901233ea251c4910bcd123e2768d3a888319649494421819e0f1a20ac5911b050f861f08cf687a71c0c4d143cb85de3b0c44b43bf99e2368459384531a690eb6215813508e50eae67f859115290dae6898a9a868b16542c88d0e846709ac0028d0080cb08cc2cb8064860f3e4c61943038a3207ac1ff858a85bf16643ec848e859b16e40e08ed484bb194412e426797220f4c6b9425f8db2371a12ec32304f2401c167424d846a0ac200dc25f0035017e11a88328037405402f856900be156c36d824d0df2212c8aa801b04ba164c630425d9a4234e46b78d06849b006c126825f1961093600d830282db022c04382cc82670a5c738823f05be1e7a00dc05f0ad2006a032c58f14c1006e02f816d00ca04cc00d41f19e6a03042158eb0803705b412e801b04cd04ce446824d060e0e8c724842313060684798406582da017c09980651b761b6c2a7841103e1019636d816d1a3e153c032867283333aa40cc42e185c228d20b6c25f068a09740b68b811d1a2d320b6c345147205b402f86f50ada00721a2c05f0ad23c8c0b6834504ba1b6c37c805f0ada214c39e836b0756164c6318e8d18cd0eae6188c3915f63e5c8a6436b9e620e9432986f50a290d160b68f310e8208d436d86f9109a1ecc8d1811f01fe11cc384842b05de1e22170c597068905b602f856905c21b6c37c884d111e36ec51c85ed02d90b8602f85691a3e04c436d83cb0a9e0f9c5b2425f8ad2017a12ec05f0ad209720f5c5191db607ea032c235082201920f4c135025a0bba0b6c7b3066a211a02fc05f03d605b40f4855517cd05b612f81eb1496017c2aa81eb123e048420882e10dfa213440e816c86d3384c6f9425f8aaa017a0a5c65b1bfa1e1c704814b0d1d07ae0f5825f00bd0c0e2c98c9484bf155463082498b2630da0f5c91f0036092402f81eb0aaa099a0f5c24903d6017a124c25f0492017c2aa83031d1a3fea181cc630b9e164c69e426b89e60d2a12fc05f0aaa097660285931815092602f82490dea155c00e424980be1554124801b04ba))))) (q (q (q (ReplayFast.packedGroup 6 0x298c55187df0cb638da12fc84b22aa213441687b30dea28e41a28acb1496209c6f285950d5a403c1538b0e825702a45ea40d5806e03540958b6b17962a7c236856913d904ae06a859714d503562b2803704be155444c8bd9109a214c425873d22aa04ac2b4882d0f663904415803701aa09dc1a7829b15450d3e6fe900f05fa0a441558afa85373fdc5b687af13e109de5a38a9d17921ebc4f540d59c8220ac208803701aa165c7ee83630ea6290c5198dfd0702403a06ac79b09de195c0848695085e0bf40e180d5055609da095c8991096455414d812b07560d3c5518e7d152d0d3e2c88569069d0a6e44c88530e7a163c472859715723aec55f425f8aca00dc1aa85551cda214c39e825f06ce1044239811f05360f84255868e85372fd401b879b0536165c220429b968e0d7414d425f8aaa39b4425915510a61cf4426882d0f660dac12f83e117622d5c34886ad1fba0d8c153900e86d70dac54e425f9cda212c8aa88530e7a213441687b304be34d45e38b1116ce37f46ef900e84bf1964714825f0d222d845868bbf07030a9c3a0436b968e2f243d7856913d50d9e73688530e7a1f2c426882d17ea0d662cb83590ea602a454543598f3613bc220846915a610e4556435597ea15541a9c8e506a604ac1b58e3107550d4e2cb858f0f362adc32c8ab8869f2f045b1846d13c50cf643d89cb0872283219dc529117d0c9e437873701860a8a188cb15193634d400f8d388593301457d946d1c950a8638f88b0852b1c8c458427795f6165c5144173880205ca12bc64f0969086e3ca924504350956500848913dd05ce8c3817282af055c089852708a1093e76f8713095d090605f807c83eb13bc0fa41ff91aa391c27e858683e314bc30b41ed908e165c7b641d5920e26e20dbc5551b7d06c629887ab080218020cfc5410cd504864098fbe81171984725403787020e3401b8391118100de3ab8391190a0e443ab8ba5006e0e341e0819f01160e443ab83a3036e06c41c78c3b03aa163c62c85650aaa04dc09088a11896205c0a38ee702ce3e8a0eac39118760b04201859b0cae220c2c78c59176614642c281210506132435441c1851a1aba045c3910eae022a0dbc757071e0e444e241b1871a0e443ab8c14833f0e341c8801b18ca0e341c8801b1e4904e663389ff181504be7308ca2818f240414a40b390f23b8a051c4e305d23b8420485a480c71124273846700c500de1c6801b07220f046ad80b3006e095c0c6838d07820e4400d8d5b014602ce0058800814700dc12b8391071a04fc2fb8e411d521c3c3fa81b708463f8c0f8409b99ea333c2448ce2806f00dc1c683910136093c1d080a3018e2b02012d3310049026e1c6801b006e0e44059828b06a60f046ad83b9013502ce1c68391006e1fd43b180a3871a0e4400d80370aca36fa04dc5651c05022e5368597187501de0b29018806f0e441c6889500ee0e3c01b804505160a1404583a3026e07340e58359040a1b0c366807d0032026c6fd408b806e0a2c146838f008a022c05183a103622092051c38d07220e3c01b828d05160a1400d808b1ab60f04022812f06b20cf47c281030166082c21d80a30f3104be1c78077006e0a14386812f0096024403e80f1115904be01b808b00ee0a142aa833b0a61028e7e9901902c241f2045c38d07220e3c03b8037051a0a2c142801b0b9e0114023918d06aa3b3c03e80c3078a040c39981c301460b3c38585e70a5e1514097813901162f3464c83af1a7d022e20c808a825f21f489090f7224a1a3469d40a38386006c30d8d5b053e15543bf848a811716dc43b846e806f01dc1c8838d006e0e8c04580a3049e04bc3d4835907820bec36186cd0036356c2aa8ed9033e3b4c4bb8e27099e21ca0cfc019014225e46fd40a3811601dc01b83a303560e3c1c8838d025e155400d83c105f6356c1dc80a304aa067a0d7c4db0b91067e1dc85cb1072056432a87110bc60902097c137006d028e73b86550bca0732045c121006f00dc045819f025e093c1d081af014606c676c8358835f209414180fb062a2564188412f806e022c0cf84c9071a0e443ab80770aaa06942f085d705d219541e08d5b035e17741a9876b0506035444240a38a5e022e01b838d07220e3c3ab85cf00ee15540518531011604bc1e08d5b048904e665b8bf1075e3662097c34f06ae0e441c683270996009c1e08d5b077218c4060cfcb051d028e36086cb0a360c9c7c384cf0c71022e1c8875700ee155401b838d071e173c1ab834f06aa04e409783c11ab61fd412283b903820c9c3bf8cab005a19ec31982a1036100de1c68391071e1d5c2e780770146093c1d0808b0a5e15541ac86c30d9a3b64060858112ee389c1418103006e07fa060c3fd06ce37ec385828318f1022e051824f074201dc0608139069e0e3c2aa85d510721d5c1c8838d013214ac3bf83c11ab619ec00382090c62022c7f0828f0da607540d8c1b10829075617e82910bde09dc237875503aa35240a38bad059229540f6844c814701dc3ab838f07220e342e780a30782356c288825584aa223c4394511814601dc1c68391071e1d5c2e7852f0782356c29485550a221c342f1883902b21d3441489231ce9144643983678c4a3bfc0ec40a3871a0e441c787570b9e01dc2aa80990a22028c06084070e1a115426b8efe8147) (ReplayFast.packedGroup 6 0x15946d84327864e0354183410982120672194c2790c010c9e01b8f23065230f41948a5d0b2230dc1938c2e865300dc1944359866e04ca194c59714de01947918a69064f19bc2b48140862311cc6274301806e28e217fc66119b50be601b82e0808f01f4394804708e50bb6013849484e3156c13842df806e3d3a164c6e70d710b0e1618328854f00dc3e2429588fe205a138c56f1a4d09ae07f89b284670f5c162421f8cc2206a10ac38102f506a6498840a83330e7c45840d581163aa406a418d874a0f4a06ac0d501160a54095c18d0dde38fc2fb813f04f2390470083890e0e200c215853b074602fc1768fc681b31c0c07f85191da902a677c85248117022c21280a907560362045c0a901b20a5437a801d0e4a06640548f31006e036409580a90dea035414a85730e121bd400e8935075a0bbc28c87030dfa212c8aa88530e7a213441687b3112e0e8c1998473023e0d245c08b53169a0bfc045412b8dea0a5406c80a9003a1c9409581998ca60e947d283d31dee4bd4003412b815224d479880a901b203540988f350e120eb40178ec3071e033c14f82708153159406c81990152194c1d2816d029210442aa84a50df22134429884b105a1f2c3e6873d100e08cc09581a9042a0a9c10f42159ac233dc6ce8ea31a7106a625286f910a61f3442588070256129437c884b22aa214c39e80d9074a194c0d48e091bfa196c17e82c705220a4c248881b186906a637c884b100e214c39e81a88257129410a812b1b0d08ce06c80a90ca60e940b6814908561c241778612815303640cc82950b9606ac2aa84a50df22134429882d0f9a1cf4135823305f2129437c884b100e214c39e87cd109a20b40d487df0cb61a3c25c80a9186a3aec24840a9815217c42d7862707ea15e416f426b894a1be4425915510a61cf4426882d0a3209ac16482ff18fe02a41df42ff85fe099c75d8c2285ff30446128453160509ae25286f910964554426882d04d50be61ae8311054f02a479f41a999be0f1440d858f035109ae6418c7b04ce31d2119ce83042a163c6708d471afa33b46c042159a1234f469b8ccd19da34ca0ccc0d90dea0d12095cc4918ea309c2898c568213013419340d9852a1bd40cc86fd10a61cf40848215084a04ac6f28ac714e62b2c41387df0cb60c1434785cd01b22c3a095c10903321bf4426882d10a61cf46f2812b158d0856084829503321bf4429873d0f9a0854135825b158e37941198ac284d71bd437e884b22aa214c39e853304b62b1c5398de51596209c1b08ac304d60c04405865d06120ec4410893905fd085608481990dfa214c39e825b15962b1c75d8de4821315940cc86fd10a61f342aa8109042a34f469c821f9a1a34d40028cd0842b042406a8555094a0a540cc86fd109a20b4425915510a61cf43e6835b054e085461a844705f22e4210acc95128234c468387531a6e37fc21c883b1016198433284f709d21cc43168671043e0852084c555094a066437e884d105a214c39e83591bde165c0848ad706be2b821acc555094a066437e884d105a214c39e87cd0f96165c1e5835909563914347865b15a50f2e56c8a89155e33b456a4199833200dc14a87891e461b1429643c59a6234542898d0681172ba45b5808b16cd0efe1df8cbe8757185449a81e880db1464239806d08a107a636581e90a610e8e215842307950e861cf83e50723234c443438f8ab604c479a836a870346ec766811a82f7081c1cf817a86fb200c720436b8b8e32f21b3c3e907b2001c7d243638e46179c2aa8e6486c32b1c6f2878715950d560a0847284e309c470e4353912e15ca153c35320150a6e77b8006852b0e0c06a411b840e046c7dd414d87c61c42084cad715c22a4c5598aa309de10e408440d5829a40540a686f501aa0d1400d82070e460e7c5d18ba10be62e9a0a6c14d1e6203540a686db006e0a54239811f06c205a214ac01b0e060df421282950536164c61b8ffb1bf2214214dc6db0df2214c39e829518ce21447648c6085332bac2c98ae8852b4024631415d96da114c5af414d82ba194c14a801b1dee224c003814d063e01ea14ac15d01aa0e943298295003505761aa86db01aa006c1cf820705360a6415385690dee21343d991a3023e3dfc2aa81c709ba05741b1867713e10d8e2c7867714050d762dd8d3886ab035400d839f040e0a6c14c82a700360e7c10387230be615a436d86f71096201c42687b32346047c7bf8555038e13740ae83551a2a27ac29e8d0686ab163c33b89fc854f1c8c01b8b470be62df214cc03705321b6c37b884d01aa006c2b4829b16f2081c1cf87b32346222408f8f7f0aaa071c26e815d0ced0a6e06a801b0db61bdc429873d0f9a21343d9835d053603543848569003610ec3918555040e0e7c1e482990db606ac01b8b470be62bbc5b689a916e615940a383550f3613bc002865f0d2a2e2417e8e411fae401481a823d0ac20a9c73b8f8286bb035400d87b3053200dc5a4829b9b9a03b628c853101da3dfa14cc0d505360e7c00d4149853207a40a4435596ba0d3e2f98b5e868b11f400e429b8c9e104c362878881e703cc16742778ca60b3a12fcb5f09de2db20a0cb8d0239035600d80d50ca61e3424d831f1d5222043bc828e81ab006c0a080d5158e035401b891504be46bc56286f684bf214c39e825f153a)) (q (ReplayFast.packedGroup 6 0x19f4068403380662614356898687ef0e0c1d3c03709b6007438f8289056a0e9a144c56909b606bc063864f0e3e0a2471e80910bcd024e7c083f70126192226dc1af0e3e031c28185e6835f155438f85d70c9e06bc35244d3a35e0f8e42687b3069a0b82063c71f0c9e178435782870ace031a12bc3c1183621ec43940c78ad2031a105c6dd0dc6359207bc5f90c2d031e063825701ee082c2b2801c84af0cac063c0c70c9e1c7c1ec83e305420a6c3fc40c79c7e095c327801d018e082a264c2ab064d0ae688290cd2052423c88b82b91e7512d625e81888163044c70780b0892703bc24944af8a9e2d1a083c65b020d12a6026810d037a04ea252c5f70c2207644b7449b8d9618342984261805a0064130447188e225ba03bcf2f00ee41f2138c56d04e109de7a18276892f435c8a18623226d12568978fa1095244fa249c76512f906260c4861f0f4d12462ba8496891f00dc09d41a78aea069a0c5c18b1251074674e803f095a0742245c147148105de0bb87e08913196c71b8e08839f073c2be44818fce1ffa1b5c36b00390f16168861484cb1b7c32d8df682bf00dc5a3415982be117c13283c51ce611643f8802b02b217ba132c15f02b640a2090c08f04ca048223fc017111507e689d880f228500860fc8087004111ee2ba85c288f3003c239446f9d4e136c2f3446d8d4233ba17bc2f70e81115612980d485ef08d406a418f8ade1b042b38e9b0a36145c36786cb0d8e15ac6fd8f0f0c720bdc22a850d0d0a124c141818e88ab159c107851d0a321c3c7e04241802609021a2c6f9235e1b5c678407180e20d14354864f109e3362226c79f1e0d0d16143822500e21e2406a88cd17c60d146df44498d7e1b347c4422580e20234327871f091a1a9426a817c80e3193c0384115844a0452038c94f099237c2019c75112ce3d7c019807087870d3451c42bd99de33f43348cf4855710543778026838320cc27a4027882a180c37a8279089209ec7b9863b09b2009c22684550a6204d4237802d089611b47b4838309b21c7c2988131026a251413c80370786050c13082ab0e1e07040be828e838312040e042ab82861c7c32b84130d3a1a5c14782bd008a166c155812916110f0e1e1800688df09ec76a8eed07060f0a236c27908963eca22ac4150a323ae4228c5651e611136013841504f2112431d8529082a09e42248f7309b20e0c20a8449041309e47b983fd02fa2edc60e8ed4804f105413c84490c763dcc26c827b006e180c01380bf07060f0c5db844d041211c44ac444d8d9e145c1c488cb06fd082607f82090a620ccc08f86fd109a254445e4449806e180c365844904021e3c23c88bd1cd2229a224c6cb1b4a14c420885e9164111066d28530882b011c00d440f8c9e0daa204c9050e4e1a92202cfa708a90eb67878bbd0759100e205894e87eb3a6c28643f1870a07321e9c0c30ac50f2e7dc8f0302c63fe21e2c45b08b20314750424f849e11621dfc9e1143a10e44fc43b19cd22e0a014c3271b7d0056014801504c10eb626b85e687571484207855309a617121b5c42503d218420d6c1ad208206b43af8fae86c73d5c162430b801601ea0a5c34102950bc6282836285a33df40f442659ea6204c1568fc8849f2e34203424988161272121c1351ca214c210ac4f11b26123c67c41fd845e21ba0e8c7dd0c69052e2918f58815f090c12888af1ead011e01b804681571c846cd406d87e239c2031cf6f0a61011e0318c3d0b26011c63380638792018c152806d029602ac12480ae82970f2403182a5235e214c39e80af00da212c8aa8593117222ec0a58b4680db01b461c8593015f011c618806d008e318c63091af10a61cf4426882d0daa0eca055d1af10964554429873d109a20b436a8dfd0ce60a5c7848237029602bc2724063808e018c0558e690b262bea031cb411cd22bfa023c565042a0c7c1c9806d0c0640341ae839f040e3f5c0aa83a9054a172c1e481ab08420dac2cd8641078e030c16882f10a1615545ec85c90dee011c28c884d103a0eac11a82c5075a07ac2c58303080a0994127806311860c2c0e881fc875b06f4239841110c231fa0aac78102aa071a10ac56500da180c32a835d0e460e7c8af88b1075a50ec003883f04290eb63a28e3506d710842d3874480db0d74390832b00da3acc3288d9b12a603b6982800680db0d74076881f00d20cac1cf87210dea0ec41d6806d07d60ea421091570c82195c2cd807b086a1aa42cf8f6f0aae0f1c23d82f5025a46ec5d9836b05d21bcc0d443b1970639a4584406d81da0eb436a816912d22c0c57f854f0b1a155c208806d15f90eb630180ed201a46bc426881d02d225a45818e8515f503b61ae839306561c847eb856501da366c42c883f00fa0ad2076c0ed06ba15941958fd70f420e4c0348215078e155402382f517b21bdc4268867075503b61ae832b1fae0ea42b287a107261c8430191570c82195c2cd807b00d210846cd8215078e03b4174804705ea04d424c828f005a09821d5c81d0f661e445fd86ad168d0e3e88b862321850d862f58cda86bb00dc02f835d064e08d41b0884d103a0e063c88b4686c3454459a41958a62014c0ca813a86bf1eac2af435d8b2e0d7402fc05f064d0d7651e86d5064e08d48d7915b109a17b440e87b3168e2944305886b0822106408f8a8d08e6) (q (ReplayFast.packedGroup 6 0xd245b2426b8d36141a079c04501e601f212dc02f1c3e04ea125c3d508910886191872483f322ac5b241d18cea0b120c1c2870d5103ee1f186fc81f3146423983df0b1503be1a48b46818f18a40f7848a801b031c00682a920d641bc29b8ff081af3fd477e81631f6902de38d86511299026e2aa809b01ae44bc01f89f31e9a118c89d854b20720594105403fa25e00fc8a181f9095a119c7a6828d0a961514145910b2072451414290bb00ba077c25c90db055a02da04dc533225e00e48a181d1095a44ec66485d10a8a451201cd12f0ae6145c29980e107a6141c1258f4d007203bc28481b31d823e6c259913b227e0ba421883ef01361f943ce841d0c06105407d844506f2070a077d12f0a2e14cc06980ef01f23e8484f853100fe059481c85470a961ccc3c0914522760de489284c30862436c946867081f744bc2b985171d8a1a2c070824b1e9a016c0c180fb01de03e48858fa1213e14c403f8165207215342a5873306ea0dc4201913b224a12d489f418398420f4c2b985170a663b1428481b31d823e6c259913b227e0ba4218809b0fd210548f0835b1e0211140c1837506f217a489290db044216d2125c9f30a61087e1f0800b2276450c89784b708620fbc3f2879d0836074401c85a883cb07940dd8fc2841704542b3820a82fb00dc1cc4115822a05f42b28074822b087c429873d022a270c07089c1138e3aec4da4115822a00cc1054115841626f44e289c1049604544ce424b843e213440e8c1901c23a144da41159cd2045210fc9c7235e2712105c17d00e903864ed80e10ace257a0a2c5f70289038608a820b184e0384019895e81c3262c4ef8c2113c246bc2f684150e8e39a44298235133e0e94328832304ba038433489d88417277c1058c2113c246bc2f686d50cb62134429854f105a1cf432389d48417262c4ef860313c246bc32d8dfd10a6212c8ab82fd0e7a45541d4848913ae3f5c4e48e4d02b1039e8d7865b1bfa214c2ca915702520b5c2cb873d01ce1a3a0b7c64f1b5a11c40b741d188c2074208cc119068502fe28c80be83af1b5c105419b83ae066a087c70f021d083631b82de82573aa409540a9903202a205fc02b0cfd028e38180a280d302fc034416f8c9e36b4211892e82b330845c9838b185205646138455070630ac8d788530e7a30ac6018af9060a392c14486571c02308a0b5c59300e905661c5801d0066096a073c0e7097212020abc24b11d60bcc51f40799c42346c2678078828b1ba440186148273193c1b541339e2211ca065d0131e4e058c7e74075819601d462e8133027101d603a80cb082a04e62b58c648267087c03ac0371682032c2b58c65027201d462e8145109a08343d98349066e1adc065856b18ca00dc5a08e6904760514426882d103a23d46188605082e129c0998c60828b46bc6334075819601d42b58c65006e2d0459f847d18be08d436b8804827301d401b8b41019623ec09c8c5d0ada103c7b04139823e032c03a856b18ca30c479883e702b101d603a8c650ad6032a03acc630706302c09c8037168201d462e85c101a901d60658557027200dc5a08849047608dc61881571e4604c44dd8f310a321c0c09681350196117c47a88f911f6310436c9153236a2134429885510ae1adc1998337103a1cf439f87d70c0a0b348cd84170956317c39780750d1e1a540b5816f0cc605144d84157806e2d04065855718821b6437c91b5109a1adc40e87b3069a08d479880d508e60dec62e41399862032c08f8f230b1e313c188826b082210947a58c5e8197055c63281390196087e5cd803705ee2d02065c0371682055c6328139183e032c70080d50cae30c411a821f18c61acc3cd421f8272007479140cb82ae032c1c48572819704e462f821f18c6055c63286d70dee21343d9808b046a00dc5a0834d1862193c0658dcb1952156c4dd858f024a313c7a88a62843f055c63286d70dee214c39e8c1f1862087c633415787160ae401b8b410272318c60f8b9b1d2e055c37483950ade3aa460589bb15fe30c4283830509de1564620814705e24044143828306f90ae609c864f0ab2032c1c5892f02ad04e601b8b410572319409c82b90716319209cc56f072a04e215ccc5d183e30c420c8c670daa153c63041598012165c62f82ab14c5055e15c85590ad6310462f8b9b183e10e40ac41398ab23a5c4dd8b9b1882051c0ab813907824062178cc4113762e6c0abc15718ce04e439d8c4e857315bc4dd4159828e0562144c6610c9507960dd81e484ab15942854225989627140a38ba48403423c84384631e0d06be11a832682fb164c4da4115806e269a085c045231a221a019c0330a3208942c285bd04021c7c0be85d7091900ce2b38032818f3ddc7b885371ea900ce26d801d006607b205ec255144100ce06a82530512035411a80370ad2136c0d780c70c9e1c7c00e83a707ee0bc45fa8033023e2e34029813b0812155408587f7065610d4280852f09a602f477486f7057221341df87b30d0223941a684631a462dca019c3f705e20a2415a80d5006e031c01986770c9e126c3088115067500ce1fb82f1074e136c00e80370aaa1bcc2b48bf5079203546298289056a08d40d780c70c9e1a2c24d87f70c2214044b286f71da2213419584350f663ba401942f1874e193c0d780c705e21fdc280881f086a) (ReplayFast.packedGroup 6 0x29c7a18087015a01141ef80bd024e1c4205ec055010e014401f85170e0a16e421640ad8a2e021c3788cd505ce26dc3d586b0812b199c298406b83d6247202ac04d010e00fc378851700aa3d0c28b8707056a14c402580f280ab06c444b404d810e00fc37885170a6601343838651112e0154035822b012a18044ab84010aaa141c04d82850131026e10f83e1001644fc89784a12285025613c806b809a194401f870700d6155402a81c3020624a444b88cd051e0c5434280c902e2369448e406b810e00fc0268707112e1bc42ac865100aa00dc78a8135023e0d6c28b853300160254161828f058a01ac0c8807d01ea14bc2aa822f0116255c77783e1032e09b41bf86fd0a8204f441b4095810e00fc0268707112e1bc42ac865100aa00dc78a82bf012a155422185070372002c146852f01320f840454095801614cc124828d0aaa14bc2838099043e0f8424a4055806e145c378803f010e0134383889700ba0b0c02a405d830e08ac318860080ab145c378803f0ab2021c02687070ca2225c2aa81871b9e152c3e8805d0a0e25141ad8f43054a0dfc02a85ff045e11fc22b8905058a3c4c0d584b3051a0e841c280b101160f842f7853f015a1a0404a408ba13e026c7d0405580aa096c096891c80bb04d448e40559dde08ca026cf4300aa005c0264055810e00fc378851700ba225c045805504560ca2058cf1d1e2e145410d40ad88ce42e484d90d70cda450a02ac0550de200fc1bf805d112e022c7a18555010e156428b8711076e1c94058822f015902c612e8600811700fc02e80551e861bc4016871101160dfc1db8eef015b4ca46da408b80ba00fc02a88970aaa15647a18711266202b46da405d80aa3d0c079852f0aaa0d6c29987490ece127c021805d011600b41f6819d25ee02ec21e814f020a1dbc395821704321d64998875a81171c0c28b808b0162460c92c800681631c0c37885170aa6235c8cb800725aa049c3ae408b893e1c0c378835b0a66186c0458553232e001c1b992df0eb2049c21e82170eba0b54137408b8e061b1437885452306001c1b992e70c8501567a1808b00aa02c400b8108816303cc15a405581161bc47a1851700aa0422045c55502a6156409a8547011602c405e91611e8603ac1c18724817b4b4c00340b19e8603cc01f86f1056a0922045c13502a6021c01f86f10a2e1c0c712851f0b0a07ec4ab88ef045e3352043cf430ca6021c129816d0116054c1d1861881173d0c329803f010e225c80e855b04a605b42fd8517070e15642aa80b10116032c21583a301e6052c1c180d31dde3f644378a3f070a068428382151af202f40ea820a817b3ef47fc8f032122058c05e40d39e8600fc3298087112e40742ad8253019610ac079844918f1032e01f8517010e0e1c129808b1e86194c0b68559029206da058c0870aaa3d0c12985590a5e268c1c18e3d0e490136026819c815b092c11040879d521b143298087000e094c3c485830615021e38186530e9d015600b81fc807f15642ab855b010e047c02a8555007e0d0419f833906661bc47a180b10ec204d401780ad018609d403e84c506e20a2442f854507a60ab2056c03f0162021c09a833f06823d0c3b0802f01a603e42aa8edd015a027c16586510a0e0a2c07e40ad8162034c364803f00aa155404381351e861d8419f80cb061a0d0401782ed01f21b34378837106de0e0c2628725015a113c1d540cb867e0d047a18761005e0bb406540f99e860aec18a832103920bb431740d3810e02c409a833f068200fc7a18761005e1bc428b80eb01f20c7c18a832105da034a07cc6c901f20114408807c81f30dbc14740eb8ca20c8c0798c7881a702c43648555007e034c392916106de0b0a069cf4301973d740e440b1867201542aa83551239021e02a818480af0c8c11182ca80ab0e0c297833906821b2406580870746015c191855500aa0cfc017841f0ab6011477c803f0d9a0ccc378851701a63ff407c80a902e2027c058859b1d8203441048275051e0e2c20882350306195c33b89a7068e1ec48aa8ce5142e11dc51140d3807e3d0c7ae81c7113d015e2aa8055067e0d0477c86cd0de2015c065809f00aa0cfc1a08087005e1b242aa855b083e3d0c06991bb0ab20bb4392827505861c42069c03f0a5e35a2065c5551e86015401f852f039a0cfc1a08ef90d9a1bc402bcffd1239015601f8341067e3d0c2aa805500ae109c02883170ab2141c0e68327034608540d68dc0807f00fc06980510195034e01f855b0aaa145c6db80cb009607441c18384819700fc2aa80190a2e14c409a81ff123900fe2aa833f04220e0c075855b041e155c3298f431eca06442ac833906de0dc43288edd1caa3a6c1a0802f06660d6c29980d103b60e1406982c5046a131434181c1007e1f4404c84f90a5e3be40cb826d0dfa067c42680cb0f661a341a38b48807f0ce40e083411f8214bc01f41c198420704614403f823e07e401f8fa083f30ce40fc819681d70e0c36480eb22c2156c10742119e8615541c1821081d71554385833f1e860fa42ad80eb041e06740bf81e51c2908467b5821081d70fa438586c90de23d0c28b855b041e0ae470a828701d60b2c2bb821285730fa42ad820f037e155c3858f430ab20a1c16582230e490ab604c8c290dfa46cc1a48b3a8513349437e884d0f66)))) (q (q (ReplayFast.packedGroup 6 0x21fc139800b032e024c7d04027807e21343f5881d005600b40208941006a00a41e4801b010a01fc2b2892b11da106447f859709621bbc44d84ef004e25fa020c02d006a010414b402d920600d40168041902a20ba016c03500520f2400d802d11fe015c02082dd1b4625d202bc02d11fe242447e803500520f2400d85f71c7e09ec0428083240e01c4878402d810a020c2f8864c805300d437e88df109a00a4016890900ae00dc75988fd105a1e9403f8083052e22942ef8b4680af213402d89610b1e24f2016c84d12121c84327803300ea00b41ce858d116223c2016c03501aa22943d2807f01060932014c8df00ae213402e8029006a011c4b9803508aa0172014c39d006a011c416808501060f744ba80290e4600b2014c02913450176452884d0f4a020c03f82b1046a00d402380d511f9015e426805700b720b414b890280af213447e8903105a00d4041829305ba368c47f4041806a02140418739235d00fe37e8034807300cc03a4035921a159c015402d92e2164c4a5402b80ea164c4744029810a01fc0418703017600ac6ec80291bc100ae05d93010e0648440158eef0546001c0678b24805702ec8e880850106383473d83f91f1a39fa014c8752379008e01b83b1006e25a40b440138026008a00cc001005100467a1855b002200ac2aa8e150aae0e3400c86ed00223d0c01581cb013e071c28b85310486156c00085391d520f7c003877c803300447a1802b0396027c2ab855b0a2e090c29880490822071c2aa855900020c0c6f580190a720fa41b380071b3602543e485070016015c203843b016613e402d804710e2163462e40198a2e00ac2988011060615542ac8001003100ae2978f430aae156c0088517048600b40158137025a15640008039078220fc21080ab006a142c3858653063e207c02086ed007e2a1c186834304560a3a020c2fb013215241b68456807314bc2aa8f430aae156c0088517048600b40158137025a15640008039015600d438586530a0e0bec18f83eb037e207c04c81d10a920db46e2403f8002145c3768a87068624c41178362806b155c2aa802b015614bc00887150a0e3d0c2ad8517048600b409b812d0ab2000440f80350d9a1afc17782fb01320db402e8dc5116d00d6000881f0a5e15642ab861105f6155c2aa802b015614bc00887150a0e3d0c2ad8517048600b409b812d000202642a4836d005e371411588b6805b463403e80e9039100ae2ac80110ab6155c00085170aaa14bc0be87030d7a1c54085802b108a1f1c003402b8ece10f438181ab085e152c2a291970f0a127c3f9819b03661e0c3b88151012d00462ac80108033006c69240118aaa156c000817d003206f42ab831f005604dc0dc812d01123d0c008836305960b14283802d0e0e09fc14584c5023214bc005855b01161ad41f040118ab600040be8019037a1d0c18f802b026e06e409680891e8608f41f5870b0f1a00447ab827f051613142ab800106860a8c17d80c3019e142c8dd80a30fc500ae00c8651025a00d4000802b0ab61c6c0be402ba37a458200cc039007e00ac00c80359d6646ea00cc5170a6200fc21180190056155c01c838d0aaa156c0008081006a155c2aa803f1e86156c28b8531003201241fe8423007210442ac80011cde06ac02b8041040606ec18f82c50ef222da020c50701660f242268677033e42e47a39035008219e2024c77b00fa03a40e640358a2e14c401f83fd08460ffc00c802b0aae00e41c684110ab215542ad80011cde0c7c0438035009223cc6e140878ab6020643191bd0ef900d628380570166016c023827f03e600d2035c8e71b1500d689e91371e8e442481a90d7010a12f401a80df02c61a1c0ee8a1703be190202dc507042a3d1c81a81630ed1015e6108c27201a33f42368215087e31da01fc5570072145c29885590aaa156c000831f007e10b400e82530a0e194c7378f4304ee035407981bb042a1da4026c1d5079500fe01c831f0a2e14c40508db70096074201cc0010ab200a62ad817c80234d0416740018aae0e0c0268029010e00fc3788517015a00a402a80a70de200fc2ac80870052026c7a18761015e15541458235112e061c2f48001013230842da8fac8003029c378803f0ab2021c014855b009a026c7a180370ec202bc20585550a0e366c135868b112e17a40c385170a6209fc143828b046a0d6c29982a500d6032c25984cd1d7a0dd402b82b7095202c400080bd0071000602d808101a609142608189000243f4008910480af00a47a185550a0e194402b40d381ba038c79340cb814e00a47a185550a0e1944284809f00ad02f661085b50579026e0268029010e00fc3788517013602b602a81728137029c026855b005200fc3788f430a6615547b58f651d3602bc056885b030e026a056c40d0d55026e145850d01321a240c1809a814f01342ad8029010e00fc378851700aa225c0b980371e2a14c2035d0951e0e421c847880d20ed015614582b4809b00a41288517007e01342dc86f10052156c0438f430aaa10b429880551b8a123c1c18e1e80ab145c01f804d0b721554086812d00d50136014804d0d8a1bc413f863e809b1c0c0149197051636e2014c55b0aae0e0c02a80870ab23d0c01f804d0aaa145c05387070b7214c4216805104f230741f88028814f145c02685311e86) (q (ReplayFast.packedGroup 6 0x4bc19a81470eee15ac066809d0f7a1f0411687bf004e08dc11d85b10b661ecc3e588690fa6468c38b83cf079a048c0428eb702ce020c03f843308d503ae07480f501c6316c03680eb15e62c7419a83af00b203da075c0f50c06038c036807d18b600b432980f9066a0ebc008856b02b6009c28380eb00b23812075c02d002201b40758d411a8a051c70b870122c103e6071836881ef156458b40f593c601b42c9856713f503ae0368d6d163a055c6b340e98ace01b2071c38b00db01b462d4087926a04e2036c0e90d16038c0368c590dfa213440e8c2f1d0a1144013406d81d601b462c808702bd03ae074802d12d604e2036c0f51aea3164074802d05561bf4426881d01d634546bd88ed00d903d622a8c5881d3316407a845501d203dc01b8b7681ef316462d86d501d21bf4429873d109a20b407b803716f60ecc5b140f782be03a607a82a518b21bf4426882d0f6620744258c5b0daa03a44b68d811aee20cc2f688610476104468b8df5082e129c1ac86ba81d331540748c5918b630246fe830918a203d462c8c5b1bfa1b5437e884b22aa13ec429873d1c7638240f084b9054a21344168833046e0ecc784893305a503d662d8c5718b231546fe8c5715fa0c1460480e981d2314462c80f38706011a075cf2b00e903a6074860301c7038c79840e998b2316c8d7884b22aa214c39e80e900ea122462a40e998b2316c016839f0e46081c2f98c5481cf106403640e589de009a016c921005a03942b4899081cb165c01689210ad2278a016c921005a01b62b2802680bf2f7403e8be0805b03940f6802d05f2049449085cb1a9606bc402402d9242155403680e5157a00dc51b802d00ae017c55a406d81ca039c5528abd156e00b41ad84391242172c6a586fb10a61f3442687b3103a00dc51b806d156a17ac42e83610c560b8c10e82690e6a1e4a036c92100662aec0028ab8805b00dc51b806d0059039e2aa892081cb159c49040e398ae00cc6284087963e25a46ba406d85ee2922016c35d0059010e6a1807d1a8d00ee0808179007501066428c810cb631f2013c8510ace009a01fc03f00e9009e614803710a2009c61084150dfa213440e808707022d7c5a3886100861bf4426881d10964554429873d105a155460d806d0082309a043cc29004e308420a86fd10964554429873d109a20b440e8851106608ec615805f010e004460d8041184e3094036c8610cb638ec132806c810f021c013cc2910a2009c30182f702b1009e0198c27006e22d45a380e31466009c5af40e3806e2d1c0198c2701c61c8c1cf8207069d038e01b845515ce2d1c0198c27169e0c146fe8b5e81bf011449481cc81bb1c8c0c68fa51fae138401a40d385c21d040f340cb873e0e4205ec0471b7502ce755881f062501f603e871b0066193c2ac80b31cae10dc66340bb871e449203ec5590ad602ec05e832b07160bac2b780dd0c9e1c6c1c5816f0d46032c6e580bd063609f4196832b02ae00cc654807d01a61a7c06f815b13560a1c30c852f0ced038679c902702ca4232069c0bd065a00cc327871b195201f41c5816f0d46032c14386190a5e056c06980e118362e4c16c8147204d037605e832b065a05bc2b780dc81bf446488a838f0ff5037638d80330c9e3a6c284839a8197032c05e832b07160f02065c56b02ae193c6e580bd051a0c6c1c5816f04fa0cac019807105d20cf406540d394b219dc46d40cb885e032c439869f224a0e3c3fd912281970b6489140bd817a193c38d86af08ea1a9c0198ec7019636b448040cb8ab2069205ec56b0c9e1c6c4b786a700663c3205dc07105d102ce06485c681632e7c59440af869a299c09289be814f0a140a240a3884603da04ac2790712044c46c40578dfa21343d98057012a035411a85bf0bee3cd4088409b8d9e0ccc46440958dfa21343d980d5046a015c1a38333084a1594322851b0a3a24d44204057806e02541bb80570aca0a6202bc5f7012a32945a480d500ae109411a86fd01360e0c2fb8a1f06ee035437788b316a2165c51882310852112c087884081372d1c429873d109a1e94725914d055e02b432b829116da12ac49b4095806e02545a483830dfa214c39e80a3014e02b45a7809b16a102b61828dfd168d029e0ae8b5481473aa401b809516921bf4429873d15d22b9c04dcda3103502665778ae91d762b9a04bd14d1c762d5204ac0d50dde36b44018281056a0dbc4b240938bea131c5b0408183a612ec07283bb090e0202045c3db1011021e57c80371852308461589691675009e01380e6810b009c4d84083804e1e8a040c0271cb901fe013872e80bb009c91e405b804e473a02bc5f7128a2c02020c05709920d144259155109a20b401b804116be2d1c5ad8d731722166c242855505d2306c2d58b588083010402b871f04720c9c57c86511b360c8c3818953000e0e0c9844057846a01060208053909a1bf2020c81d0f223092000c0010ae500fe7158e8e806b194c14d402d956a165c68840298a86045a009c02906ae14bc2aa856500aa014c09d810d08fe004c47b817506a22e3411a811f0b5a17dc0f5817d0e3a184424e8f1b04fe1c3c41880fb0b32388c2f08847044a0b6a015c17d0e3a0532014c11f046a0d5c297855500a604ec0868b8d03d6094c07d80130aca093c145803311ca02642eb847f11ee) (ReplayFast.packedGroup 6 0x10541c186fd109a2074011805f064e0e940088009002e028409a8859061e0734298802703c63a1402e82fd058a163c01680010546176c0678e0b05d1017637e88570fae214c39e83d1118e3302000c6f507120002004c011001214c408f805d0dfa21343d9881d006e004442e8e850d6e03ba004c05f064e1bf4426881d0022180c2088861001218142f480610ad215b4098842d080e164c5808d8e80c3104401186f500c2000420f86fd109a207400886050bd2002443085931ad603646c740618dfa213440e80110822181435b803710c22d1c011805f064e1ecc03083a50c0615943d587c90692163c08f802d052a02a42ed85bd1b86034413a80c080c3004407f803e80bf004411a86fd109a2074305841900bb009c2b2816a802330f437e884d105a004461b865b0fbe39c42cd848505d215e4016405388e600b200cc4410da1004600c802300a60e94008805d0ca20aac0038c9b1916324c8d7884b22aa017c2098c8f0b46111c64a405f8e06325401685ab088d001e00380aa80bb00640798c9680a730e419382350dfa213440e87910046006464a8eb300c9006661e83c9235e213440e86f5004600640298c370f2208d41938c39055630b4757879700e9014e61b91af109a20740118791046a0c9c1d28c390ca20a84155802d104230d2011c0f30045013e2c2802c8047014c011804f1cd2017202dc1fb0059014e57b804f00c20174584804f106608dc37e884b22aa214c39e884d105a2c144518b030daa37f43ef8e3b09f63c2418481e109720b4a027c03700a6016c2c9804e80a70184029881d0556017c03680e715f5017e0298023063a017a036c861164501860118f2880bf00dc155805f16da2e24073800880bf2cf42b286d5004e1064257405d806e1bf45a488530e7a15940138ae51672114c59e405b80ea00dc37e884d103a0c9c11a804f01ce182a027c35d064e08d437e884d0f66207430186070aa21adc1a38b670dde238c170404786b6227461e4021860611ca003c0210e0e0e7c18f82cf008e05fc38186c707b2001c6f58530808f0e7c18f870524b20faa010c39305160f2401083b9000e0c7c242878500c21c0c152875d05ae1cb47528b2528761dc425984d5016a0174346877480431c0c3828707054a0e7c1e483d901960f5c13f8155039e027c15b875d00de4ba496a862100421dcc023868b12a6017425f876c808f01bc1e4878b0966016a01ac723040e0e4c02380791e36063401a811b01ba027c022804f05761d743ec92d5077a00846758744809f011c78d86c50ca6185c01a83930e46063408d804501ba0e7c10383d70fb20b1c1de80b90a5e071a01ac723008e063478d80790ca615c4027813f01aa210c01a404f84a6011e2b28383063e3f5c2108383063e3f5c41f8027072a081c1c1804718de0e7c18f8fd707261e8461d841901be1f6444980d105ea013c1618f7e809f0e4c2978395040e04541cf831f1fae0554340403f8b1e00b201cc4d9080900c680b907b02ca3cb2015cb71024a2ac2009c013051600e2009c031007208d401b8fff0072011c1238259003600fc01886f50056004c40f80028057155401c80470c1e108c0188037007e015411a86f501a6056c08e802b0cee045201fc393003500c6023845500360e4c02380370072006c02f804f168e269c37e88530e7a00c412f834b0d2a1a3c5c482fd0cae17dc59b86fd1096201c3dd8b831fae09fc1d481c31d1210bc1648b7280631bf4429873d006200dc6fe8e3b0f0e0bf41fd803e809f011c17b80470072006c1cf82351156047c3d48f35009e0da43848840809f0e7c103804f0e463dfc91684e116d1017e0188ba3006200dc5a482f7008d00e606a80468063006c02380330dea007401c8acb0c9e10d432b81290b1a01c42cd8031005901666db82a6808f006c0238059005a2dd41c9805900be011c8d7806d005a212c40385550b1e340c29e89e680db011c5e2405f808e2aa402cc059008e347a02cc05f00b2011c1c987230a320e34035839f1456081c059883f00da047c23c81cc80db244c3dc8ccb18e101ae28c832706be065202cc06d017a01b40238d8d00da011c36a806b0e4219441c98199005a1bec425880700b22f94502853d00223532035c06d008e01ac013806d008e07d40838d2b020e164c6c4406d80da01fc1038723073a020c08f81cd1b860c7c0508fd707521084320859b0bce124c7e2850a810701b403f91af109a1ecc1038723073a017c0238b9d18d621ac2f9823518da187415980692662005c45b407f808e31c2036c05f008e0c9c11a87411499017e1c68047168501661cf87210ca21634458802d80b203a40168dda80b30e540364043884610ac761402d806e00b4036856716c900b6016856f00d900b602f802d008603d403f81f718b601b419a86e1075e020c1b28059046a098c2ac8d430ad60512016c0f500fe07dc0168c5b0472020c0718e12808700b407a804300fe07dc62d82390106017e036838b1731010e07a807f03ee316c036805f066a0ebc41a80590f9e15648aa8c450dca010a02fc0f501c601fc0fb802d18b601b402f8bdf0cc21f5203fc0e900e900b657e802d0022038c03f4083866a0ebc3da407f80fe381403f80f503ee316c2d182c11cc501fe07480eb18b603d41e4806d1ace35044ae80e317b6))) (q (ReplayFast.packedGroup 6 0x8602e803f0002008411a808b00ae005c2b2809b124e010c07286988043015c0418001003e00fc04081ab0116163c058802100f620f402180e500821a3a01fc007003e020421780010056015411c805d00de008c04180b9010a022c2b48115007e1bbc04380570b1e039c0588059011a1adc19986090b720064411842d003a1ee4547804b00a2044c5e8808f26520252046c239013d021e3658b00807f001c036802b007e021c06640838aca022a040c03700cd0086002832e800f0084003807480ff163c058814280d3163402940638a6200640968977041a3e1200ec0b31c8e007201ad063228215fc89e402b8aaa01d42ac80218b26015a00dc08d016500567f28feb0afe3ec2003c569000d002e014801c800f008400a800700160e0c7eb8745107e108412a401580160e0c7eb80070e8a0e7c103801b006e00cc28185050a02037c05783c705ea0a3c00a8261016a1264069401b8ace00d400f40078ace00dc005859b0706007c0038fd70752019c00d87b100ba36f401f401b81060d22005c00b05060f9440f83190e460c4c05581c309ae128a005c5670656002c03f8567022a001c1f2828d1fda3d3484f81650aaa05dc81c4007823e159c00d800700423dfc103839f038e00ac3fb8e7700c500ae00d811f0042159c103839f038e3dfc003829d0a620e0c034800e803703542aa83930706056c39180db0bce137c2b3811f072604542b280370aaa036429886c10d8e1b2c3678005177a03a4040801b0056035c142863f0a1e0212074c567072604547bf80450ced00ae01585ab0035035e07080d71de2058478240d7823e032c0b380d681c73d243e18efa81b70e4c2aa80db0706056a06ed09b211e030478340db8e46159408f80d90a621b1c2aa86cf0d820eb41c98567022a175c06d8161204240d4068902881b7426c84380d1211d036608f83930ace159406c80451efe007a06cc11f0726159c08a80211efe03642be8161093d036602880350e46457c2ae922d1fae030c59840d5840e00862b3801e80370084092801a812315bc04840d3800a013a013c469004d034623080268197118c01340c188ca009a05fc467004d02f62798026817310e401340b58aea46ea016c589005902ce2c5802c81631c0c01640af806a05ea056c07d027102ae064846e81531a6400b40a18066000411c80e7013f11dc00b401f80ae165c00f409d80f6165c02b409b8832009a04cc201004d025e0c5853081070cd401f407b8106036a038c4ed004d001e1c180071d660e7419287210ca201c406d8f3d107e02c403d4071800e3acc0384093834200b2045c16b00ad00060008c6e80830004020402b800200aa043c001044902160008c76810700047bc408180022b7a03fc001032d01e60008eac80e30004564406f8002312a036c001182901ae0008b1280cf00045a5406580022cba030c0011b51017e0008d3e80bb00046424057800230ea02ac001160d010e0008c80807f00045d240238002243a010c001171d007e0008a6c803700045714017800231f2001c001165e2cac32d8b328003000c19380210036005c0198037003e000c00080230ad2006a011c06b153100862b2801b8002006c0018dba8037005c010801b09362e2a00dc01b0dfa21343d982350dea10943068023068e0ccc01f805506a500fe1c4801a8047000c18040218dfa21343d98235000600dc08f83c28037017400d401780ba006c0018001060e000c1938021046a1bf442687b30aaa15942b48057004e005c01187db015e0d341a381250d6e297c17f8a6e8047000c01b80228043000c791401f8006000419382531b761594001832704a6000454c801f00060c9c1288253006e15a40a08355017e10b200fc003064e094c02f401d8b0e00b2009d053224615fc88f40099d2600b2002c5190059000e01b8001003a001438480ff0a321c0c37e884b22aa213441680090aaa2d0c6388c6b04ce31a4001801f0041000e00180130dfa21343d9811f026a0d2419982cc803f000c009827901fe14643818473003e1b342c084070221007e13c805d059a02549948c1c803b001438480ff000600dc37a845501aa04e411a82470fde04cc02e86fd10a61cf4013803716922d1c03284ef012e0262002c0030dea001400e801e800b00b400080051276000c00984550b1e017437e88530e7a245c4a388a9128621b4725865b007d0016016801f00c2035412c824711ee000c009858d0b1e01d400280430dde30d461b88211879019602e803716922d4457480ad16d9010e02a86d0800b035411a84550006004c37e884d0f66017401b8043013615545a48b47000a2d42030c0d508aa00dc11381e8800b004c37e88530e7a1f340138057186a001403340038aca000c000901d1a3d000e00180010aca347a00fc02d0002163c6194003927e00dc02e801b0dfa214c39e884d0f66155c02b80d504b2091c11a84250dea04e42b2800300ea047c1a6859316922d1c7ea8b53003e2ba202fc0011b7501761c180130aca207c00980370dea002406a8425046a091c12c855717b21bdc7ff884d10a6212c00180870f661cf48aa811f069a01d45a48b4701262e0a01fc35b0dfa214c42b873d0fae392c8a6863d1c220b940404023967a165c51740178dea0452008c0c50115002668f80018022000428c803e8003) (q (ReplayFast.packedGroup 6 0x14c0334005800201c42e5802f005601442e38003006e00fc002804d22461674058800c800b00ac626400180460002001c03d00e1000603880050006000476780688007001c002802b00e200fc001852f001e19dc0058dd50922005400980e300c2059c2ce909c801f00bc1054003800e0014017804d007e004402b912300e2172c0158003001d004601580050032001c017804d00e200fc0fb81ef0082004400780170b3a00c2008c01100b900660268037013215f40234011805e015c0158061000e00140268071001e16743b98019013200440fb8042803300dc0234011800e00ac0308071009a0014007859d0ee600bc00b8057006e03840408dd1002214ac33b40118a6200640968342801f00dc058801b001b034c0d48498800f001401580710b9610da002c02f00e2172c015800d08f6395c0028007118a025a003c02b009a003403885cb08f602c4008802f09d6395c01f800701ba14bc00780570ba64482008c03706da0292007c0050a62231433b400d805e01c42e5803f001a14a429580290a3a001400780570cee011400881a7003e0172008c02f001a14ac02281c4801f003c0228f8b10fa448c83e90191fa6007401d400d805600bc0138033005a015c00680070a5e056c33b400d805e009c019802d00ae00ac0308037009a37440388181051a01141208285006a070c31f858100221b1400c80970206009402e806f03de003402a402d8c3600bc038803f00720a34022828b050a00b2008c04b118a00443be4039809e0372019c02f009a00ac01b8071007e1dfc07680d3080a03140ad8033007223142e580770006448a01cc097001d00ce017802b009a00dc3bf80ed080a056c064803901a6009c038806100ae167402f802f009a00ac84c903303ee058403c8fe90a5e018a013c04d005600dc013845d08b203b41b64027805e01c401f802b006614c402480dd009e020402b80271e6e059c7ed40278ba2009c0b38f38809f44842e89122809300ac0178071007e06041468049118900ce015802f00e200fc1f9852f00660a3404b80498516011414280c3018a3afc3428049017600b2024c06100b2020402b849712f640a40a380bd0b462ffa023c4cb080900f62c980468067120c00340279dc603047ef4009804e0022016d0c31f1642ac01e90f6801f444489080bf1e5d00260158193004601fc0288021001e00cc2e380090ef6382c3e481d90a52013c033801d016a00b48a04009832601440108037009200244048405000e46340788065012d00260c9806d008a0024003400f8046009c01080370bee01f40c9804900a200ac0358707080a389a003c007001d00b607180c1226644e42bf905a80131dfc0ec8009005901c60138074806720fc019405f80e2011e023805f179d00762ce8074801f003c895400181220002008c01d0021011e00e80468103007419e407d80fa000203fc01d07e901ee00e8f6480f30074063406f816e0002036c01d03c901ae252800080cf007412b4065800200740c74061803a21ea02fc01d1139017600e857a80b300745064057803a26aa02ac01d15e1014e00e84d080a3007474d404d8dfe0002024c6e90001010e00e88e080830074603403f803a0f0201ac0010516029a019c01d0425002e000838b072e3754275800a8037031406784cd003500be2b78000804f159c00040238ad60002010c38b0001007e0da87ac803b0e54000401b9f36034a00bc02b07e617f2003c0071e66034479d400fa26e032c7a3400981c6233c05f8034800f02fc06091268007000c74f8a0e800716ac2d089f48003007c000808b00461594019804300ae03942c780050ad20454000800301623e942b283a50ca600ac2ee85d90bc6002402d82d102262244375852f00920132001c03700a2007c01080030002001400d801701260b4429a808b004202c400387110bc60084002801b0002005c04982d1000e000c051861701621c4400e81cd0bb2003c06980c50931007600180010042001400d801701260b440f840078056005c01080050ad2044c08a80070002006c0568003003a08142ed81b90376034c0298f3509320a54067829f0662048402a401d802e00740e6852f0002000c01080050036005c04983c4803b008400285690126000c000801b000e13740de80531e6a05f4215802f0aba0a3c11483b4802f005c010800300020014003805b0166166c2428e2d04e205f409580851b660172001c021000a000400e8f35023e08d400d80ad00ce0d343db873d0106000c02b804300820c14072869280071edc39e806b00ca000c072868e803b0084002802701260072013c00100420014420801b8112006a010c58f00ad0006041808b00421c7c01383a900021944191874b0139000601380810002015411c802100ba015c2c78005007e01e402c403f800e015446083a90056015c2c780a101620ccc04a85b90039009e010801f006e1c7c028800100560174037805700ce1b7c04d807f0b1e01540028239065e1f4c3fe882f10ca0f3c1e6871903c6166c2f380d309be121425882a9047e005a010c0010042015c01f804280430084000805f00c2026c07280270fda2074430801680b30084000802b010a075c27f4051800e01b201fc09b01ca02a2010c02b00de00fc0108085010602e201fc03f0ad2022a01fc00702f9) (ReplayFast.packedGroup 1 0x4200ac01f80710b9600040048003005e014403d85c70046116c00291230b46168402d80d300e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38010 : (runProg 6 (evenMask 217) (s38010,get4 s38010 0) p38010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3930 := (m.poolC true [37] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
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
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h52 h64 h79 h84 h92 h93 h102 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s38010 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,Z7204,(R u1 Z5 1)⟩,⟨Z795,Z4881,Z795,Z795⟩,⟨(R u65 Z1694 65),(R Z5508 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u117 117),Z6160,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4006 u102 102),Z7462,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z999 84),Z4988,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 Z1862 108),(R (R Z5584 u29 29) u93 93),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6488 u52 52) u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4405 u29 29) u93 93) u117 117),Z7713,(R u1 Z389 1)⟩,⟨Z1191,(R (R Z5230 u29 29) u93 93),Z1191,Z1191⟩,⟨Z2064,(R Z5718 u102 102),Z2064,Z2064⟩,⟨(R u108 (R u92 Z3116 92) 108),Z6787,(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4716 u117 117),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5400,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2334,(R Z5832 u117 117),Z2334,Z2334⟩,⟨Z3447,Z6976,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3780,(R (R Z7270 u52 52) u116 116),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z4899 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1741,(R (R Z5526 u29 29) u93 93),Z1741,Z1741⟩,⟨Z2631,Z6240,Z2631,Z2631⟩⟩,⟨⟨Z290,Z4196,Z7495,Z290⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5010 u102 102),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1925,(R Z5621 u117 117),Z1925,Z1925⟩,⟨Z2920,Z6604,Z2920,Z2920⟩⟩,⟨⟨Z441,Z4462,(R (R Z7789 u52 52) u116 116),Z441⟩,⟨(R u84 Z1220 84),Z5290,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2123 121),(R (R Z5734 u102 102) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3305 126),Z6832,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z632,Z4779,Z632,Z632⟩,⟨(R u126 Z1544 126),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2404,(R Z5867 u127 127),Z2404,Z2404⟩,⟨Z3522,(R (R Z7036 u52 52) u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,Z7302,(R u1 Z43 1)⟩,⟨(R Z888 u20 20),Z4953,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1782,(R (R Z5552 u29 29) u93 93),Z1782,Z1782⟩,⟨(R Z2664 u116 116),Z6316,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4284,Z7599,(R u71 Z319 71)⟩,⟨Z1119,Z5036,Z1119,Z1119⟩,⟨(R u7 Z1993 7),(R Z5647 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),(R (R Z6704 u52 52) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z497,(R (R Z4539 u102 102) u117 117),(R (R Z7846 u52 52) u116 116),Z497⟩,⟨(R u121 Z1277 121),(R (R Z5333 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2214 u44 44),Z5789,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3339,(R (R Z6872 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z692,(R (R (R Z4822 u29 29) u93 93) u117 117),Z692,Z692⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5456 u102 102),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2449 u79 79),Z6004,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3577,Z7084,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R (R Z7386 u52 52) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z915,(R (R Z4971 u29 29) u93 93),Z915,Z915⟩,⟨Z1819,(R (R (R Z5568 u29 29) u93 93) u117 117),Z1819,Z1819⟩,⟨Z2830,Z6404,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4372 u29 29) u93 93),Z7654,(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R Z5055 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2031,Z5684,Z2031,Z2031⟩,⟨(R u57 Z3031 57),Z6743,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z547,Z4627,Z547,Z547⟩,⟨Z1361,(R Z5364 u102 102),Z1361,Z1361⟩,⟨(R u108 Z2275 108),(R (R Z5813 u117 117) u127 127),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3388,Z6912,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z725 7),(R Z4848 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u92 Z1643 92),Z5485,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u108 Z2498 108),Z6080,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3635,Z7158,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,Z7224,(R u1 Z15 1)⟩,⟨Z803,(R Z4885 u117 117),Z803,Z803⟩,⟨(R u65 Z1701 65),(R (R Z5513 u29 29) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6180,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4038,Z7468,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1008 84),Z4995,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1879,Z5596,Z1879,Z1879⟩,⟨(R (R Z2877 u117 117) u127 127),Z6512,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4411 u29 29) u93 93),(R (R Z7725 u52 52) u116 116),(R u1 Z402 1)⟩,⟨Z1202,(R (R (R Z5234 u29 29) u93 93) u127 127),Z1202,Z1202⟩,⟨(R Z2078 u102 102),(R Z5722 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3199 126),Z6794,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u92 Z586 92),Z4738,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5411 u127 127),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R Z2345 u110 110),(R Z5839 u117 117),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3471,Z7003,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R (R Z7276 u52 52) u116 116),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R (R Z4923 u29 29) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1754,(R (R Z5530 u29 29) u93 93),Z1754,Z1754⟩,⟨(R Z2635 u52 52),Z6260,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4212 u102 102),Z7533,(R Z297 u102 102)⟩,⟨Z1079,Z5023,Z1079,Z1079⟩,⟨Z1931,Z5630,Z1931,Z1931⟩,⟨(R Z2927 u116 116),Z6632,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R Z462 u42 42),Z4486,(R (R Z7806 u52 52) u116 116),(R Z462 u42 42)⟩,⟨(R u84 Z1225 84),(R Z5307 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5738 u102 102),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3318,Z6849,Z3318,Z3318⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4798 u127 127),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1553,(R Z5432 u102 102),Z1553,Z1553⟩,⟨Z2412,(R Z5872 u127 127),Z2412,Z2412⟩,⟨Z3546,(R (R Z7051 u52 52) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,Z7337,(R u65 Z64 65)⟩,⟨Z895,Z4958,Z895,Z895⟩,⟨Z1791,(R (R Z5556 u29 29) u93 93),Z1791,Z1791⟩,⟨(R (R Z2741 u54 54) u61 61),Z6340,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4310 u127 127),Z7613,(R u71 Z326 71)⟩,⟨Z1125,Z5040,Z1125,Z1125⟩,⟨(R u71 Z2007 71),(R Z5656 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2960 121),Z6715,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z509,(R (R Z4550 u102 102) u127 127),Z509,Z509⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5337 u29 29) u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2223 108),Z5794,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3353,(R (R Z6881 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z702 u110 110),Z4826,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1606,(R (R Z5460 u102 102) u117 117),Z1606,Z1606⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R Z6024 u52 52) u116 116),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3610,Z7107,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3886,Z7420,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z938 u20 20),(R (R (R Z4975 u29 29) u93 93) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5572 u29 29) u93 93),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2836,Z6428,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4379 u29 29) u93 93) u102 102),Z7667,(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),(R Z5197 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2036,(R Z5692 u127 127),Z2036,Z2036⟩,⟨(R u121 Z3046 121),Z6756,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4634 u117 117),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1365 u28 28),(R (R Z5369 u102 102) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5818,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3415,Z6926,Z3415,Z3415⟩⟩,⟨⟨Z765,(R Z4854 u102 102),Z765,Z765⟩,⟨(R u92 Z1651 92),(R Z5493 u127 127),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2507,Z6100,Z2507,Z2507⟩,⟨Z3649,(R (R Z7165 u52 52) u116 116),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,Z7243,(R u65 Z19 65)⟩,⟨(R Z808 u79 79),Z4889,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1712,(R (R (R Z5517 u29 29) u93 93) u117 117),Z1712,Z1712⟩,⟨(R (R Z2607 u116 116) u122 122),Z6200,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z259,(R (R Z4066 u29 29) u93 93),Z7474,Z259⟩,⟨Z1023,Z5000,Z1023,Z1023⟩,⟨Z1895,(R Z5602 u102 102),Z1895,Z1895⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6532,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4418 u29 29) u93 93) u127 127),(R (R Z7774 u52 52) u116 116),(R u65 Z422 65)⟩,⟨(R Z1207 u20 20),(R Z5263 u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2083,(R Z5726 u102 102),Z2083,Z2083⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6811,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u108 Z590 108),Z4743,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5418 u29 29) u93 93),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5846 u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3498,Z7016,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3806,Z7282,Z35⟩,⟨(R u65 Z856 65),Z4939,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1766,(R (R (R Z5535 u29 29) u93 93) u102 102),Z1766,Z1766⟩,⟨Z2655,Z6276,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z304 7),Z4254,Z7549,(R u7 Z304 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5027,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1947 u54 54),(R Z5634 u117 117),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u57 Z2939 57),Z6652,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u106 Z479 106),(R Z4518 u102 102),Z7818,(R u106 Z479 106)⟩,⟨Z1232,(R Z5311 u127 127),Z1232,Z1232⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z5743 u102 102) u117 117),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3322,Z6857,Z3322,Z3322⟩⟩,⟨⟨Z657,(R (R Z4813 u29 29) u93 93),Z657,Z657⟩,⟨Z1563,(R Z5443 u102 102),Z1563,Z1563⟩,⟨Z2418,Z5968,Z2418,Z2418⟩,⟨Z3563,(R (R Z7066 u52 52) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,Z7364,(R u65 Z68 65)⟩,⟨(R u84 Z902 84),(R Z4962 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1805,(R (R Z5560 u29 29) u93 93),Z1805,Z1805⟩,⟨(R u126 Z2813 126),Z6356,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4326 u102 102),Z7620,(R (R u71 Z333 71) u79 79)⟩,⟨Z1129,Z5044,Z1129,Z1129⟩,⟨(R u71 Z2016 71),(R (R Z5662 u102 102) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6720,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z529,Z4595,Z529,Z529⟩,⟨Z1322,(R Z5341 u102 102),Z1322,Z1322⟩,⟨Z2233,(R Z5798 u117 117),Z2233,Z2233⟩,⟨Z3373,Z6895,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),(R Z4834 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5473,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2463,Z6040,Z2463,Z2463⟩,⟨Z3615,Z7139,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3939,Z7437,(R Z162 u20 20)⟩,⟨(R u84 Z945 84),Z4979,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 Z1846 108),(R (R (R Z5576 u29 29) u93 93) u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2842,Z6448,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4391 u29 29) u93 93),(R (R Z7676 u52 52) u116 116),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),(R (R Z5208 u29 29) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,(R Z5701 u127 127),Z2044,Z2044⟩,⟨(R u121 Z3060 121),Z6761,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z573,(R Z4671 u127 127),Z573,Z573⟩,⟨(R u92 Z1370 92),Z5388,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u108 Z2285 108),(R Z5822 u127 127),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3425,Z6939,Z3425,Z3425⟩⟩,⟨⟨Z774,(R (R Z4858 u102 102) u127 127),Z774,Z774⟩,⟨(R u1 Z1666 1),Z5497,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z6116,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3658,Z7190,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R (R Z7263 u52 52) u116 116),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R Z4894 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,(R (R (R Z5521 u29 29) u93 93) u102 102),Z1724,Z1724⟩,⟨(R (R Z2612 u116 116) u122 122),Z6224,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨Z270,Z4092,Z7480,Z270⟩,⟨(R Z1049 u29 29),(R Z5006 u102 102),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5606 u102 102),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z2908,Z6584,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z430 65),Z4434,Z7781,(R u65 Z430 65)⟩,⟨(R u84 Z1213 84),Z5280,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5730 u102 102),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6818,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4747 u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u92 Z1443 92),(R (R Z5423 u29 29) u93 93),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5862 u127 127),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3505,Z7024,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R (R Z7292 u52 52) u116 116),(R u1 Z39 1)⟩,⟨Z882,Z4945,Z882,Z882⟩,⟨Z1773,(R (R (R Z5539 u29 29) u93 93) u102 102),Z1773,Z1773⟩,⟨(R Z2660 u116 116),Z6296,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4269 u102 102),(R (R Z7559 u52 52) u116 116),(R u7 Z315 7)⟩,⟨Z1109,(R Z5032 u117 117),Z1109,Z1109⟩,⟨(R u7 Z1986 7),(R Z5642 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),Z6672,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u106 Z486 106),(R Z4527 u102 102),(R (R Z7830 u52 52) u116 116),(R u106 Z486 106)⟩,⟨(R u121 Z1265 121),(R (R Z5327 u29 29) u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2209,(R (R (R Z5749 u102 102) u117 117) u127 127),Z2209,Z2209⟩,⟨Z3328,Z6866,Z3328,Z3328⟩⟩,⟨⟨Z679,(R (R Z4818 u29 29) u93 93),Z679,Z679⟩,⟨Z1578,(R Z5450 u117 117),Z1578,Z1578⟩,⟨Z2427,Z5984,Z2427,Z2427⟩,⟨Z3570,Z7077,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z88,Z3866,Z7377,Z88⟩,⟨(R u84 Z906 84),(R (R Z4966 u29 29) u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1815,(R (R Z5564 u29 29) u93 93),Z1815,Z1815⟩,⟨Z2826,Z6384,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z337 7),Z4358,(R (R Z7630 u52 52) u116 116),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R Z5051 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),(R Z5679 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3021 57),Z6732,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z543,Z4614,Z543,Z543⟩,⟨(R Z1339 u122 122),Z5355,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5808,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3382,Z6905,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z719 7),Z4844,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u92 Z1638 92),(R Z5480 u127 127),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u108 Z2486 108),Z6056,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3620,Z7152,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3986,Z7455,(R Z166 u20 20)⟩,⟨(R u84 Z952 84),Z4984,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z1853 108),(R (R (R Z5580 u29 29) u93 93) u127 127),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2851,Z6468,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4395 u29 29) u93 93),Z7705,(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),(R (R Z5223 u29 29) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,Z5705,Z2052,Z2052⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6773,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z577,(R Z4706 u127 127),Z577,Z577⟩,⟨(R u92 Z1375 92),(R Z5393 u117 117),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u46 Z2297 46),(R Z5827 u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3441,(R (R Z6944 u52 52) u116 116),Z3441,Z3441⟩⟩,⟨⟨Z779,(R Z4875 u127 127),Z779,Z779⟩,⟨(R u1 Z1675 1),(R Z5504 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2541 121),Z6136,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3670,Z7197,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,Z7209,(R u1 Z6 1)⟩,⟨Z798,(R Z4882 u127 127),Z798,Z798⟩,⟨(R u65 Z1695 65),(R (R Z5509 u29 29) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z6168,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4014,Z7463,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4990 u127 127),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R Z1867 u116 116),(R (R (R Z5585 u29 29) u93 93) u127 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2874 u117 117),Z6492,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4407 u29 29) u93 93) u117 117),Z7715,(R u1 Z392 1)⟩,⟨Z1196,(R (R (R Z5231 u29 29) u93 93) u117 117),Z1196,Z1196⟩,⟨Z2073,(R Z5719 u102 102),Z2073,Z2073⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6788,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u108 (R u92 Z582 92) 108),(R Z4730 u127 127),(R u108 (R u92 Z582 92) 108),(R u108 (R u92 Z582 92) 108)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5402 u127 127),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2336,(R Z5833 u117 117),Z2336,Z2336⟩,⟨Z3449,(R (R Z6980 u52 52) u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,Z7272,(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R (R Z4900 u117 117) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1746 106),(R (R Z5527 u29 29) u93 93),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2632,Z6244,Z2632,Z2632⟩⟩,⟨⟨Z294,(R (R Z4197 u29 29) u93 93),Z7506,Z294⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5011 u102 102) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u46 Z1926 46),Z5625,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2924,Z6608,Z2924,Z2924⟩⟩,⟨⟨Z443,(R Z4466 u127 127),(R (R Z7794 u52 52) u116 116),Z443⟩,⟨(R u84 Z1221 84),(R Z5303 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2125 121),(R Z5735 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3306 126),Z6833,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4780 u117 117),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u126 Z1545 126),(R (R Z5428 u29 29) u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2407,(R Z5868 u127 127),Z2407,Z2407⟩,⟨Z3524,Z7044,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3832,(R (R Z7305 u52 52) u116 116),(R u1 Z45 1)⟩,⟨(R u84 Z891 84),Z4954,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1787,(R (R Z5553 u29 29) u93 93),Z1787,Z1787⟩,⟨Z2665,Z6324,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),Z4294,(R (R Z7603 u52 52) u116 116),(R u71 Z321 71)⟩,⟨Z1121,Z5037,Z1121,Z1121⟩,⟨(R u7 Z1995 7),(R (R Z5649 u117 117) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z6708,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z499,(R (R Z4540 u102 102) u117 117),(R (R Z7848 u52 52) u116 116),Z499⟩,⟨(R Z1282 u93 93),(R (R Z5334 u29 29) u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2219 108),Z5790,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3341,Z6873,Z3341,Z3341⟩⟩,⟨⟨Z695,(R (R Z4823 u29 29) u93 93),Z695,Z695⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5457 u102 102),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6008,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3579,Z7089,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3882,(R (R Z7390 u52 52) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,(R (R Z4972 u29 29) u93 93),Z917,Z917⟩,⟨Z1822,(R (R Z5569 u29 29) u93 93),Z1822,Z1822⟩,⟨Z2831,Z6408,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4373 u29 29) u93 93),(R (R Z7658 u52 52) u116 116),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z5056 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2032,Z5685,Z2032,Z2032⟩,⟨(R u57 Z3032 57),(R (R Z6746 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z548,Z4628,Z548,Z548⟩,⟨(R Z1362 u28 28),(R Z5365 u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2276 108),Z5814,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3390,(R (R Z6915 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z758,(R Z4851 u102 102),Z758,Z758⟩,⟨(R u92 Z1644 92),(R Z5487 u127 127),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u108 Z2499 108),Z6084,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3642,Z7160,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3742,Z7227,(R u1 Z16 1)⟩,⟨(R Z805 u79 79),Z4886,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R u65 Z1703 65),(R (R Z5514 u29 29) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6184,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4042,Z7469,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4997,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1885,(R Z5599 u102 102),Z1885,Z1885⟩,⟨Z2878,Z6516,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4414 u29 29) u93 93),(R (R Z7732 u52 52) u116 116),(R u65 Z415 65)⟩,⟨(R Z1203 u20 20),(R Z5247 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2079 u102 102),(R Z5723 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u126 Z3201 126),Z6795,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u108 Z587 108),Z4739,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5414 u117 117) u127 127),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2346 u110 110),Z5840,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3472,(R (R Z7007 u52 52) u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3792,Z7278,(R u65 Z32 65)⟩,⟨(R u65 Z851 65),Z4925,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1758 106),(R (R (R Z5531 u29 29) u93 93) u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2637 u52 52),Z6264,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R Z298 u102 102),Z4218,(R (R Z7537 u52 52) u116 116),(R Z298 u102 102)⟩,⟨Z1082,Z5024,Z1082,Z1082⟩,⟨(R u46 Z1935 46),(R Z5631 u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2928,Z6636,Z2928,Z2928⟩⟩,⟨⟨Z472,(R Z4499 u117 117),(R (R Z7810 u52 52) u116 116),Z472⟩,⟨(R u84 Z1226 84),(R Z5308 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5739 u102 102) u117 117),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3319,Z6850,Z3319,Z3319⟩⟩,⟨⟨Z652,(R (R Z4799 u29 29) u93 93),Z652,Z652⟩,⟨Z1558,(R Z5439 u117 117),Z1558,Z1558⟩,⟨Z2413,Z5956,Z2413,Z2413⟩,⟨Z3547,Z7059,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R (R Z7341 u52 52) u116 116),(R u65 Z65 65)⟩,⟨Z897,Z4959,Z897,Z897⟩,⟨Z1794,(R (R Z5557 u29 29) u93 93),Z1794,Z1794⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6344 u52 52) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4313 u29 29) u93 93),Z7615,(R u71 Z328 71)⟩,⟨Z1126,(R Z5041 u127 127),Z1126,Z1126⟩,⟨(R u71 Z2010 71),(R (R Z5659 u102 102) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),Z6716,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z514,(R (R Z4551 u102 102) u127 127),Z514,Z514⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5338 u29 29) u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2224 108),(R Z5795 u127 127),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3355,Z6882,Z3355,Z3355⟩⟩,⟨⟨(R Z703 u110 110),Z4829,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1614,(R Z5461 u102 102),Z1614,Z1614⟩,⟨Z2454,Z6028,Z2454,Z2454⟩,⟨Z3611,Z7112,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z141,Z3895,Z7427,Z141⟩,⟨(R Z940 u20 20),(R (R Z4976 u29 29) u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1840 u44 44),(R (R (R Z5573 u29 29) u93 93) u117 117),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2837,Z6432,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4380 u29 29) u93 93) u102 102),(R (R Z7671 u52 52) u116 116),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),Z5201,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2038,(R Z5698 u117 117),Z2038,Z2038⟩,⟨(R u121 Z3047 121),Z6757,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4636 u117 117),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1366 u28 28),(R Z5370 u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5819 u117 117),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3417,Z6927,Z3417,Z3417⟩⟩,⟨⟨Z769,(R (R Z4855 u102 102) u117 117),Z769,Z769⟩,⟨Z1656,Z5494,Z1656,Z1656⟩,⟨(R u57 Z2509 57),Z6104,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,(R (R Z7170 u52 52) u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3754,(R (R Z7246 u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R Z809 u79 79),(R Z4890 u117 117),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1713,(R (R Z5518 u29 29) u93 93),Z1713,Z1713⟩,⟨(R (R Z2608 u116 116) u122 122),Z6208,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨Z267,(R (R Z4068 u29 29) u93 93),Z7476,Z267⟩,⟨(R Z1044 u29 29),(R Z5001 u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1897,(R Z5603 u102 102),Z1897,Z1897⟩,⟨(R (R Z2902 u54 54) u64 64),Z6572,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4422,Z7776,(R u65 Z424 65)⟩,⟨(R Z1208 u20 20),(R Z5266 u102 102),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u57 Z2095 57),(R Z5727 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3231,Z6812,Z3231,Z3231⟩⟩,⟨⟨(R u108 (R u92 Z591 92) 108),Z4744,(R u108 (R u92 Z591 92) 108),(R u108 (R u92 Z591 92) 108)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5419 u29 29) u93 93),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5850,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3500,Z7019,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3821,Z7284,(R u1 Z36 1)⟩,⟨Z859,Z4940,Z859,Z859⟩,⟨Z1767,(R (R (R Z5536 u29 29) u93 93) u102 102),Z1767,Z1767⟩,⟨Z2656,Z6284,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z305 7),Z4264,(R (R Z7550 u52 52) u116 116),(R u7 Z305 7)⟩,⟨Z1103,(R Z5028 u127 127),Z1103,Z1103⟩,⟨Z1977,Z5638,Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z6656,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4521 u102 102),(R (R Z7821 u52 52) u116 116),(R u106 Z482 106)⟩,⟨Z1235,(R Z5312 u127 127),Z1235,Z1235⟩,⟨Z2189,(R Z5744 u102 102),Z2189,Z2189⟩,⟨Z3323,(R (R Z6861 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4814 u29 29) u93 93),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1571,Z5445,Z1571,Z1571⟩,⟨Z2420,Z5972,Z2420,Z2420⟩,⟨Z3564,Z7073,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R (R Z7368 u52 52) u116 116),(R u65 Z69 65)⟩,⟨(R u84 Z903 84),Z4963,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1808,(R (R Z5561 u29 29) u93 93),Z1808,Z1808⟩,⟨(R u126 Z2816 126),Z6360,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z334,(R Z4328 u102 102),(R (R Z7621 u52 52) u116 116),Z334⟩,⟨(R u7 Z1132 7),(R Z5047 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z5672,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,Z6724,Z3018,Z3018⟩⟩,⟨⟨Z535,Z4598,Z535,Z535⟩,⟨(R u92 Z1325 92),Z5345,(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2241,Z5802,Z2241,Z2241⟩,⟨Z3375,(R (R Z6899 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z713 7),Z4836,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u92 Z1633 92),Z5475,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u46 Z2469 46),Z6044,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3616,(R (R Z7143 u52 52) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z163,Z3967,Z7438,Z163⟩,⟨(R u84 Z947 84),(R Z4980 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1848,(R (R (R Z5577 u29 29) u93 93) u117 117),Z1848,Z1848⟩,⟨Z2848,Z6452,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4392 u29 29) u93 93),Z7677,(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z5214,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2047,(R Z5702 u117 117),Z2047,Z2047⟩,⟨(R Z3069 u127 127),(R (R Z6762 u52 52) u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z574,(R Z4679 u117 117),Z574,Z574⟩,⟨(R u92 Z1372 92),(R Z5389 u127 127),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u108 Z2293 108),Z5823,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3427,Z6940,Z3427,Z3427⟩⟩,⟨⟨Z775,Z4868,Z775,Z775⟩,⟨(R u1 Z1668 1),(R Z5499 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2521 57),Z6120,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3661,Z7191,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3775,Z7265,(R u65 Z24 65)⟩,⟨(R u1 Z823 1),Z4895,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1734 u42 42),(R (R Z5523 u29 29) u93 93),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2613,(R (R Z6228 u52 52) u116 116),Z2613,Z2613⟩⟩,⟨⟨Z271,(R Z4107 u117 117),(R (R Z7481 u52 52) u116 116),Z271⟩,⟨Z1050,(R Z5007 u102 102),Z1050,Z1050⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R Z5607 u102 102) u127 127),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z2912,Z6592,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z431 65),Z4449,Z7782,(R u65 Z431 65)⟩,⟨(R u84 Z1215 84),Z5283,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5731 u102 102) u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3301 126),Z6823,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z621,Z4749,Z621,Z621⟩,⟨(R u126 Z1539 126),(R (R Z5424 u29 29) u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2401,(R Z5864 u117 117),Z2401,Z2401⟩,⟨Z3517,(R (R Z7025 u52 52) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3827,Z7298,(R u1 Z40 1)⟩,⟨Z884,Z4947,Z884,Z884⟩,⟨Z1776,(R (R (R Z5540 u29 29) u93 93) u102 102),Z1776,Z1776⟩,⟨(R Z2661 u116 116),Z6300,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4271 u102 102),(R (R Z7566 u52 52) u116 116),(R u7 Z316 7)⟩,⟨Z1114,Z5033,Z1114,Z1114⟩,⟨(R u7 Z1987 7),(R Z5643 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6680,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z487,(R Z4528 u102 102),(R (R Z7832 u52 52) u116 116),Z487⟩,⟨(R u121 Z1270 121),(R (R Z5328 u29 29) u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2210 u44 44),(R Z5750 u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3333,(R (R Z6867 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z680,(R (R Z4819 u29 29) u93 93),Z680,Z680⟩,⟨(R Z1579 u29 29),Z5452,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2428,Z5988,Z2428,Z2428⟩,⟨Z3572,Z7079,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,(R (R Z7381 u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,(R (R Z4967 u29 29) u93 93),Z907,Z907⟩,⟨Z1816,(R (R (R Z5565 u29 29) u93 93) u127 127),Z1816,Z1816⟩,⟨Z2827,Z6392,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z338 7),Z4362,(R (R Z7632 u52 52) u116 116),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R Z5052 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z5680,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),Z6733,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4618 u127 127),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1341,Z5358,Z1341,Z1341⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5809,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3384,Z6906,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z720 7),(R Z4845 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u92 Z1639 92),Z5481,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u108 Z2487 108),Z6060,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3623,Z7153,Z3623,Z3623⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3990,Z7458,(R u84 Z183 84)⟩,⟨Z961,Z4985,Z961,Z961⟩,⟨(R u108 Z1855 108),(R (R (R Z5581 u29 29) u93 93) u117 117),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2857,Z6472,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4396 u29 29) u93 93),Z7707,(R u71 Z370 71)⟩,⟨Z1177,(R (R (R Z5224 u29 29) u93 93) u102 102),Z1177,Z1177⟩,⟨Z2053,(R Z5706 u127 127),Z2053,Z2053⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z6777 u52 52) u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u92 Z578 92),(R Z4707 u127 127),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u92 Z1377 92),Z5394,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u46 Z2299 46),(R Z5828 u117 117),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3443,Z6953,Z3443,Z3443⟩⟩,⟨⟨Z780,Z4876,Z780,Z780⟩,⟨Z1680,(R (R Z5505 u117 117) u127 127),Z1680,Z1680⟩,⟨(R u121 Z2542 121),Z6144,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3672,Z7199,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3696,(R (R Z7213 u52 52) u116 116),(R u1 Z7 1)⟩,⟨Z799,Z4883,Z799,Z799⟩,⟨(R u65 Z1698 65),(R (R (R Z5510 u29 29) u93 93) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6172,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4022,Z7465,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4991 u102 102),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1871,(R (R (R Z5586 u29 29) u93 93) u127 127),Z1871,Z1871⟩,⟨(R (R Z2875 u117 117) u127 127),Z6500,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4408 u29 29) u93 93) u117 117),(R (R Z7716 u52 52) u116 116),(R u1 Z398 1)⟩,⟨Z1197,(R (R Z5232 u29 29) u93 93),Z1197,Z1197⟩,⟨Z2076,(R Z5720 u102 102),Z2076,Z2076⟩,⟨(R u126 Z3195 126),Z6790,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z583,Z4735,Z583,Z583⟩,⟨(R u92 Z1426 92),Z5403,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R Z2342 u110 110),(R (R Z5834 u117 117) u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3469,Z6986,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,Z7273,(R u65 Z29 65)⟩,⟨(R u65 Z845 65),Z4901,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1752 106),(R (R (R Z5528 u29 29) u93 93) u117 117),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2633,Z6248,Z2633,Z2633⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4199 u29 29) u93 93),(R (R Z7510 u52 52) u116 116),(R Z295 u102 102)⟩,⟨Z1076,Z5021,Z1076,Z1076⟩,⟨Z1928,(R Z5628 u117 117),Z1928,Z1928⟩,⟨(R Z2925 u116 116),Z6612,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z452,(R Z4470 u102 102),(R (R Z7796 u52 52) u116 116),Z452⟩,⟨Z1223,Z5304,Z1223,Z1223⟩,⟨(R u121 Z2126 121),(R Z5736 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3315 u127 127),Z6834,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4782,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u126 Z1546 126),(R (R Z5429 u29 29) u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2409,(R Z5869 u117 117),Z2409,Z2409⟩,⟨Z3528,Z7047,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,Z7314,(R u65 Z62 65)⟩,⟨(R u84 Z892 84),(R Z4955 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1788,(R (R Z5554 u29 29) u93 93),Z1788,Z1788⟩,⟨Z2735,Z6328,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z322 71),(R Z4298 u117 117),Z7605,(R u71 Z322 71)⟩,⟨Z1123,(R Z5038 u117 117),Z1123,Z1123⟩,⟨(R u7 Z1996 7),(R Z5651 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2958 121),(R (R Z6712 u52 52) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z500,(R Z4542 u102 102),(R (R Z7852 u52 52) u116 116),Z500⟩,⟨Z1288,(R (R Z5335 u29 29) u93 93),Z1288,Z1288⟩,⟨(R u108 Z2220 108),Z5791,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3351,Z6875,Z3351,Z3351⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4824 u29 29) u93 93),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5458 u102 102),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6012,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3608,Z7101,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3883,Z7405,(R u71 (R u65 Z125 65) 71)⟩,⟨Z932,(R (R Z4973 u29 29) u93 93),Z932,Z932⟩,⟨Z1825,(R (R Z5570 u29 29) u93 93),Z1825,Z1825⟩,⟨Z2832,Z6416,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4374 u29 29) u93 93),Z7661,(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R (R Z5194 u29 29) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2033,(R Z5686 u127 127),Z2033,Z2033⟩,⟨(R u57 Z3033 57),Z6753,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z551,Z4630,Z551,Z551⟩,⟨(R Z1363 u28 28),(R Z5366 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5816 u127 127),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3412,Z6923,Z3412,Z3412⟩⟩,⟨⟨Z759,(R Z4852 u102 102),Z759,Z759⟩,⟨(R u92 Z1649 92),Z5488,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2500,Z6092,Z2500,Z2500⟩,⟨Z3644,(R (R Z7161 u52 52) u116 116),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3743,Z7232,(R u1 Z17 1)⟩,⟨(R Z806 u79 79),Z4887,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u65 Z1704 65),(R (R Z5515 u29 29) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,Z6188,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4046 u127 127),Z7471,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4998 u117 117),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1888,(R Z5600 u102 102),Z1888,Z1888⟩,⟨Z2888,Z6524,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4415 u29 29) u93 93),Z7769,(R u65 Z418 65)⟩,⟨(R Z1205 u20 20),(R Z5259 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2081,(R (R Z5724 u102 102) u127 127),Z2081,Z2081⟩,⟨(R u126 Z3203 126),Z6800,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u108 (R u92 Z588 92) 108),(R Z4740 u102 102),(R u108 (R u92 Z588 92) 108),(R u108 (R u92 Z588 92) 108)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5415,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5842 u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3489,Z7010,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,Z7280,(R u65 Z33 65)⟩,⟨(R u65 Z853 65),Z4928,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u102 102),(R (R (R Z5533 u29 29) u93 93) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2638 u52 52),Z6268,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z302 7),Z4220,Z7540,(R u7 Z302 7)⟩,⟨Z1088,(R Z5025 u117 117),Z1088,Z1088⟩,⟨Z1937,Z5632,Z1937,Z1937⟩,⟨(R Z2929 u116 116),Z6644,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u106 Z473 106),Z4506,(R (R Z7815 u52 52) u116 116),(R u106 Z473 106)⟩,⟨(R u84 Z1227 84),(R (R Z5309 u117 117) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u106 Z2171 106),(R Z5740 u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3320,Z6853,Z3320,Z3320⟩⟩,⟨⟨Z653,(R Z4802 u102 102),Z653,Z653⟩,⟨Z1559,Z5441,Z1559,Z1559⟩,⟨Z2415,Z5960,Z2415,Z2415⟩,⟨Z3548,Z7062,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,Z7347,(R u65 Z66 65)⟩,⟨Z899,Z4960,Z899,Z899⟩,⟨Z1797,(R (R (R Z5558 u29 29) u93 93) u127 127),Z1797,Z1797⟩,⟨(R (R Z2744 u54 54) u61 61),Z6348,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4316 u29 29) u93 93),(R (R Z7616 u52 52) u116 116),(R u71 Z329 71)⟩,⟨Z1127,Z5042,Z1127,Z1127⟩,⟨(R u71 Z2012 71),(R Z5660 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),Z6717,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z515,Z4590,Z515,Z515⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5339 u29 29) u93 93) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2225 108),Z5796,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3357,(R (R Z6883 u52 52) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z704 u110 110),Z4831,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5462 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2456 46),Z6032,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3613,Z7122,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z152,(R Z3930 u102 102),Z7428,Z152⟩,⟨(R Z942 u20 20),(R (R Z4977 u29 29) u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5574 u29 29) u93 93),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2838,Z6440,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4386 u29 29) u93 93),Z7673,(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),Z5203,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,Z5699,Z2041,Z2041⟩,⟨(R u121 Z3058 121),Z6758,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4637,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u92 Z1368 92),(R (R Z5372 u102 102) u127 127),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5820,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3422,(R (R Z6930 u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z770,(R Z4856 u102 102),Z770,Z770⟩,⟨Z1659,(R Z5495 u117 117),Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z6108,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3653,(R (R Z7172 u52 52) u116 116),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,Z7259,(R u65 Z21 65)⟩,⟨Z811,Z4892,Z811,Z811⟩,⟨Z1715,(R (R Z5519 u29 29) u93 93),Z1715,Z1715⟩,⟨(R (R Z2610 u116 116) u122 122),Z6212,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z268,Z4069,(R (R Z7477 u52 52) u116 116),Z268⟩,⟨Z1046,(R Z5003 u102 102),Z1046,Z1046⟩,⟨Z1908,(R (R Z5604 u102 102) u117 117),Z1908,Z1908⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6576,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4426 u102 102),Z7779,(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),(R (R Z5267 u102 102) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2097 57),(R (R Z5728 u102 102) u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6815,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u108 (R u92 Z592 92) 108),Z4745,(R u108 (R u92 Z592 92) 108),(R u108 (R u92 Z592 92) 108)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R (R Z5420 u29 29) u93 93) u102 102),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5857 u117 117),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3501,(R (R Z7020 u52 52) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R (R Z7285 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z864,(R Z4941 u102 102),Z864,Z864⟩,⟨Z1768,(R (R (R Z5537 u29 29) u93 93) u102 102),Z1768,Z1768⟩,⟨Z2658,(R (R Z6288 u52 52) u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z306 7),Z4265,Z7552,(R u7 Z306 7)⟩,⟨Z1105,Z5030,Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R Z5639 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),Z6664,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4524 u102 102),Z7824,(R u106 Z484 106)⟩,⟨(R u57 Z1239 57),(R Z5316 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,(R (R Z5746 u102 102) u127 127),Z2204,Z2204⟩,⟨Z3325,Z6863,Z3325,Z3325⟩⟩,⟨⟨Z663,(R (R (R Z4815 u29 29) u93 93) u102 102),Z663,Z663⟩,⟨(R Z1574 u29 29),Z5446,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2423,Z5976,Z2423,Z2423⟩,⟨Z3566,Z7074,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,Z7370,(R u65 Z70 65)⟩,⟨(R u84 Z904 84),Z4964,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1813,(R (R (R Z5562 u29 29) u93 93) u117 117),Z1813,Z1813⟩,⟨(R (R Z2821 u102 102) u117 117),Z6368,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩⟩,⟨⟨(R u7 Z335 7),Z4334,Z7624,(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z5048,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z5673,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3019 57),Z6725,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4603,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u92 Z1326 92),(R Z5351 u127 127),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5803 u117 117),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3378,Z6902,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z714 7),(R Z4838 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1634,Z5476,Z1634,Z1634⟩,⟨(R (R Z2479 u44 44) u64 64),Z6048,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3617,Z7146,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3982,Z7441,(R Z164 u20 20)⟩,⟨(R u84 Z948 84),Z4982,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 Z1849 108),(R (R Z5578 u29 29) u93 93),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2849,Z6460,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4393 u29 29) u93 93),Z7699,(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),(R Z5221 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2048,(R Z5703 u117 117),Z2048,Z2048⟩,⟨Z3071,Z6764,Z3071,Z3071⟩⟩,⟨⟨(R u92 Z575 92),(R Z4691 u127 127),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 Z1373 92),Z5390,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2295,(R Z5824 u117 117),Z2295,Z2295⟩,⟨Z3428,Z6941,Z3428,Z3428⟩⟩,⟨⟨Z776,Z4869,Z776,Z776⟩,⟨(R u1 Z1672 1),(R Z5502 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2524 57),Z6124,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3663,Z7194,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,Z7266,(R u65 Z25 65)⟩,⟨(R u1 Z825 1),(R Z4897 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1736 u42 42),(R (R Z5524 u29 29) u93 93),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2625,Z6232,Z2625,Z2625⟩⟩,⟨⟨Z272,(R Z4108 u117 117),(R (R Z7486 u52 52) u116 116),Z272⟩,⟨(R Z1072 u117 117),(R (R Z5008 u102 102) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1922 u102 102) u117 117),Z5619,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z2913,(R (R Z6596 u52 52) u116 116),Z2913,Z2913⟩⟩,⟨⟨Z436,Z4450,Z7784,Z436⟩,⟨Z1217,Z5285,Z1217,Z1217⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5732 u102 102),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3302 126),(R (R Z6827 u52 52) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z623 u29 29),(R (R Z4770 u29 29) u93 93),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u126 Z1541 126),(R (R Z5425 u29 29) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2402,(R (R Z5865 u117 117) u127 127),Z2402,Z2402⟩,⟨Z3519,Z7026,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,Z7300,(R u1 Z41 1)⟩,⟨(R Z885 u20 20),(R Z4951 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1777,(R (R (R (R Z5541 u29 29) u93 93) u102 102) u127 127),Z1777,Z1777⟩,⟨(R Z2662 u116 116),Z6304,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4272 u102 102),Z7572,(R u7 Z317 7)⟩,⟨Z1116,Z5034,Z1116,Z1116⟩,⟨(R u7 Z1990 7),Z5644,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2954 121),(R (R Z6684 u52 52) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z493,(R Z4531 u102 102),(R (R Z7835 u52 52) u116 116),Z493⟩,⟨(R u121 Z1271 121),(R (R (R Z5329 u29 29) u93 93) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2212 u44 44),(R (R Z5751 u102 102) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3335,Z6869,Z3335,Z3335⟩⟩,⟨⟨Z683,(R (R Z4820 u29 29) u93 93),Z683,Z683⟩,⟨Z1584,(R Z5453 u127 127),Z1584,Z1584⟩,⟨Z2429,Z5996,Z2429,Z2429⟩,⟨Z3574,(R (R Z7080 u52 52) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,Z7383,(R u7 (R u1 Z99 1) 7)⟩,⟨Z908,(R (R (R Z4968 u29 29) u93 93) u102 102),Z908,Z908⟩,⟨Z1817,(R (R Z5566 u29 29) u93 93),Z1817,Z1817⟩,⟨Z2828,(R (R Z6396 u52 52) u116 116),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z339 7),(R Z4366 u127 127),Z7637,(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R (R Z5053 u117 117) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2024,Z5682,Z2024,Z2024⟩,⟨(R u57 Z3029 57),Z6741,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4621,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1355,Z5360,Z1355,Z1355⟩,⟨(R u108 Z2273 108),(R Z5810 u127 127),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3385,Z6909,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z722 7),Z4846,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1640,Z5482,Z1640,Z1640⟩,⟨Z2489,Z6068,Z2489,Z2489⟩,⟨Z3632,Z7155,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z189,(R (R Z3994 u29 29) u93 93),(R (R Z7459 u52 52) u116 116),Z189⟩,⟨Z969,Z4986,Z969,Z969⟩,⟨Z1857,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1857,Z1857⟩,⟨Z2858,Z6476,Z2858,Z2858⟩⟩,⟨⟨Z386,(R (R Z4399 u29 29) u93 93),(R (R Z7710 u52 52) u116 116),Z386⟩,⟨Z1182,(R (R Z5227 u29 29) u93 93),Z1182,Z1182⟩,⟨Z2054,(R Z5707 u127 127),Z2054,Z2054⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6785,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z579 108),(R Z4709 u117 117),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1384,(R Z5396 u127 127),Z1384,Z1384⟩,⟨(R u46 Z2304 46),Z5829,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3445,(R (R Z6957 u52 52) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z782,(R Z4879 u117 117),Z782,Z782⟩,⟨(R u65 Z1689 65),Z5506,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z6148,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3674,(R (R Z7200 u52 52) u116 116),Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3716,Z7221,(R u1 Z13 1)⟩,⟨Z800,Z4884,Z800,Z800⟩,⟨(R u65 Z1700 65),(R (R Z5512 u29 29) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6176,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4030,(R (R Z7466 u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z4994,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1874,(R Z5594 u117 117),Z1874,Z1874⟩,⟨(R Z2876 u127 127),Z6508,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4409 u29 29) u93 93),(R (R Z7721 u52 52) u116 116),(R u1 Z401 1)⟩,⟨Z1198,(R (R Z5233 u29 29) u93 93),Z1198,Z1198⟩,⟨(R Z2077 u102 102),(R (R Z5721 u102 102) u117 117),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u126 Z3197 126),(R (R Z6791 u52 52) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u92 Z584 92),Z4736,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u92 Z1427 92),Z5409,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2344 u110 110),(R Z5836 u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3470,(R (R Z6990 u52 52) u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,Z7275,(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R Z4903 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 Z1753 106),(R (R Z5529 u29 29) u93 93),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2634 u52 52),Z6252,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4200 u29 29) u93 93),(R (R Z7520 u52 52) u116 116),(R Z296 u102 102)⟩,⟨Z1077,Z5022,Z1077,Z1077⟩,⟨(R u46 Z1929 46),Z5629,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R Z2926 u116 116),Z6628,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z461,Z4478,(R (R Z7801 u52 52) u116 116),Z461⟩,⟨Z1224,(R Z5306 u127 127),Z1224,Z1224⟩,⟨(R u121 Z2128 121),(R (R Z5737 u102 102) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,(R (R Z6837 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4785 u29 29) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1547 u93 93),(R (R (R Z5430 u29 29) u93 93) u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2411,(R (R Z5871 u117 117) u127 127),Z2411,Z2411⟩,⟨Z3545,Z7048,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,Z7326,(R u65 Z63 65)⟩,⟨(R u84 Z894 84),Z4957,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1790,(R (R (R Z5555 u29 29) u93 93) u117 117),Z1790,Z1790⟩,⟨(R (R Z2740 u54 54) u61 61),Z6332,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4306,Z7612,(R u71 Z325 71)⟩,⟨Z1124,Z5039,Z1124,Z1124⟩,⟨(R u7 Z1997 7),(R Z5655 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2959 121),Z6713,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z503,(R Z4544 u102 102),Z503,Z503⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5336 u29 29) u93 93) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2222 108),Z5793,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3352,(R (R Z6876 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R Z4825 u29 29) u93 93) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5459 u102 102),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6020,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3609,Z7104,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3884,Z7417,(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,(R (R Z4974 u29 29) u93 93),Z935,Z935⟩,⟨Z1831,(R (R (R Z5571 u29 29) u93 93) u127 127),Z1831,Z1831⟩,⟨Z2833,Z6424,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4375 u29 29) u93 93),(R (R Z7665 u52 52) u116 116),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),Z5196,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2035,Z5691,Z2035,Z2035⟩,⟨(R u57 Z3034 57),Z6755,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z557,(R Z4633 u117 117),Z557,Z557⟩,⟨(R Z1364 u28 28),(R Z5368 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5817,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3413,Z6925,Z3413,Z3413⟩⟩,⟨⟨Z764,(R Z4853 u102 102),Z764,Z764⟩,⟨(R u92 Z1650 92),(R Z5490 u117 117),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R Z2504 u110 110),(R (R Z6096 u52 52) u116 116),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3645,Z7162,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3750,Z7242,(R u1 Z18 1)⟩,⟨(R Z807 u79 79),(R Z4888 u127 127),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1706,(R (R Z5516 u29 29) u93 93),Z1706,Z1706⟩,⟨Z2605,Z6192,Z2605,Z2605⟩⟩,⟨⟨Z247,Z4064,(R (R Z7472 u52 52) u116 116),Z247⟩,⟨(R (R u84 Z1019 84) u116 116),Z4999,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1893,(R Z5601 u102 102),Z1893,Z1893⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6528 u52 52) u116 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4416 u29 29) u93 93),Z7770,(R u65 Z421 65)⟩,⟨Z1206,(R Z5261 u102 102),Z1206,Z1206⟩,⟨(R Z2082 u102 102),(R Z5725 u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 Z3208 126),(R (R Z6804 u52 52) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u92 Z589 92),Z4742,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5417 u127 127),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5843 u117 117),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3491,(R (R Z7014 u52 52) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3805,(R (R Z7281 u52 52) u116 116),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R (R Z4938 u29 29) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R (R (R Z5534 u29 29) u93 93) u102 102),Z1765,Z1765⟩,⟨Z2651,Z6272,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z303 7),(R Z4240 u117 117),Z7546,(R u7 Z303 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5026,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u46 Z1939 46),Z5633,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R Z2930 u116 116),(R (R Z6648 u52 52) u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4510 u127 127),(R (R Z7817 u52 52) u116 116),(R u106 Z476 106)⟩,⟨Z1228,Z5310,Z1228,Z1228⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z5742 u102 102) u127 127),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3321,(R (R Z6854 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z654,(R Z4812 u127 127),Z654,Z654⟩,⟨Z1560,(R Z5442 u127 127),Z1560,Z1560⟩,⟨Z2417,Z5964,Z2417,Z2417⟩,⟨Z3550,Z7063,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R (R Z7351 u52 52) u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z901 84),Z4961,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1802,(R (R Z5559 u29 29) u93 93),Z1802,Z1802⟩,⟨(R u126 Z2809 126),Z6352,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4322,Z7618,(R u71 Z332 71)⟩,⟨Z1128,(R Z5043 u117 117),Z1128,Z1128⟩,⟨(R u71 Z2013 71),(R Z5661 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),Z6719,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z519,Z4594,Z519,Z519⟩,⟨(R u92 Z1317 92),Z5340,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2232,Z5797,Z2232,Z2232⟩,⟨Z3372,Z6892,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z707 7),Z4833,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5463 u102 102) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2458 46),Z6036,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3614,(R (R Z7126 u52 52) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z159,(R Z3931 u102 102),Z7431,Z159⟩,⟨Z943,(R (R (R Z4978 u29 29) u93 93) u127 127),Z943,Z943⟩,⟨Z1845,(R (R Z5575 u29 29) u93 93),Z1845,Z1845⟩,⟨Z2839,(R (R Z6444 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4390 u29 29) u93 93),Z7675,(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),(R Z5207 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2042,Z5700,Z2042,Z2042⟩,⟨(R u121 Z3059 121),Z6759,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4648 u127 127),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u92 Z1369 92),Z5385,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5821,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3424,Z6937,Z3424,Z3424⟩⟩,⟨⟨Z771,(R Z4857 u102 102),Z771,Z771⟩,⟨(R u1 Z1663 1),Z5496,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2515 57),Z6112,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3656,Z7182,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,Z7262,(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R Z4893 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1718,(R (R (R Z5520 u29 29) u93 93) u127 127),Z1718,Z1718⟩,⟨(R Z2611 u122 122),Z6216,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z269,(R Z4080 u102 102),Z7478,Z269⟩,⟨(R Z1047 u29 29),(R Z5004 u102 102),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z1919 u102 102),(R Z5605 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2907,Z6580,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z428 65),(R Z4428 u102 102),(R (R Z7780 u52 52) u116 116),(R u65 Z428 65)⟩,⟨Z1212,Z5277,Z1212,Z1212⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5729 u102 102),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6816 u52 52) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4746,Z599,Z599⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5422 u29 29) u93 93),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5861 u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3503,Z7022,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R (R Z7290 u52 52) u116 116),(R u1 Z38 1)⟩,⟨Z873,Z4944,Z873,Z873⟩,⟨Z1771,(R (R (R (R Z5538 u29 29) u93 93) u102 102) u117 117),Z1771,Z1771⟩,⟨Z2659,Z6292,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z314 7),Z4266,(R (R Z7555 u52 52) u116 116),(R u7 Z314 7)⟩,⟨Z1108,Z5031,Z1108,Z1108⟩,⟨(R u7 Z1984 7),Z5641,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),(R (R Z6668 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u106 Z485 106),(R Z4525 u102 102),(R (R Z7825 u52 52) u116 116),(R u106 Z485 106)⟩,⟨(R u57 Z1245 57),(R Z5326 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2207,(R (R Z5747 u102 102) u117 117),Z2207,Z2207⟩,⟨Z3326,Z6864,Z3326,Z3326⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4817 u29 29) u93 93),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1577 u29 29),Z5449,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2425,Z5980,Z2425,Z2425⟩,⟨Z3568,Z7076,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R (R Z7375 u52 52) u116 116),(R u65 Z71 65)⟩,⟨(R u84 Z905 84),(R Z4965 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1814,(R (R Z5563 u29 29) u93 93),Z1814,Z1814⟩,⟨Z2825,Z6380,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z336 7),Z4350,(R (R Z7625 u52 52) u116 116),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R Z5050 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z5675,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),(R (R Z6729 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4610,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u92 Z1328 92),(R Z5352 u102 102),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5804,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3380,Z6903,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z716 7),Z4842,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u92 Z1637 92),(R Z5477 u117 117),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u108 Z2485 108),Z6052,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3619,(R (R Z7150 u52 52) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3984,(R (R Z7442 u52 52) u116 116),(R Z165 u20 20)⟩,⟨(R u84 Z950 84),Z4983,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1851,(R (R Z5579 u29 29) u93 93),Z1851,Z1851⟩,⟨Z2850,Z6464,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4394 u29 29) u93 93),(R (R Z7703 u52 52) u116 116),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),(R (R Z5222 u29 29) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2049,(R (R Z5704 u117 117) u127 127),Z2049,Z2049⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6772,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z576 108),Z4702,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u92 Z1374 92),Z5391,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R u46 Z2296 46),Z5825,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3437,Z6943,Z3437,Z3437⟩⟩,⟨⟨Z777,Z4871,Z777,Z777⟩,⟨(R u1 Z1674 1),(R Z5503 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2535 121),Z6128,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3665,Z7196,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3778,Z7267,(R u65 Z26 65)⟩,⟨(R u1 Z827 1),(R Z4898 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u106 Z1740 106),(R (R Z5525 u29 29) u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2629,Z6236,Z2629,Z2629⟩⟩,⟨⟨Z287,Z4116,(R (R Z7488 u52 52) u116 116),Z287⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5009 u102 102),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1923 u117 117),Z5620,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2914,Z6600,Z2914,Z2914⟩⟩,⟨⟨Z440,(R Z4454 u117 117),(R (R Z7785 u52 52) u116 116),Z440⟩,⟨(R u84 Z1219 84),(R Z5288 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2121 121),(R Z5733 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3304 126),Z6831,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z625 u29 29),Z4772,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u126 Z1542 126),(R (R Z5426 u29 29) u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2403,Z5866,Z2403,Z2403⟩,⟨Z3521,(R (R Z7029 u52 52) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,Z7301,(R u1 Z42 1)⟩,⟨(R Z887 u20 20),(R (R Z4952 u29 29) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1779,(R (R Z5551 u29 29) u93 93),Z1779,Z1779⟩,⟨(R Z2663 u116 116),Z6308,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4278,Z7582,(R u71 Z318 71)⟩,⟨Z1118,(R Z5035 u127 127),Z1118,Z1118⟩,⟨(R u7 Z1992 7),(R Z5646 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),Z6688,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z496,(R Z4532 u102 102),(R (R Z7842 u52 52) u116 116),Z496⟩,⟨(R u121 Z1276 121),(R (R Z5332 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2213 u44 44),(R (R Z5752 u102 102) u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3337,Z6871,Z3337,Z3337⟩⟩,⟨⟨Z689,(R (R Z4821 u29 29) u93 93),Z689,Z689⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5455 u102 102),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2438,Z6000,Z2438,Z2438⟩,⟨Z3575,Z7083,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3880,Z7385,(R u7 (R u1 Z100 1) 7)⟩,⟨Z910,(R (R Z4970 u29 29) u93 93),Z910,Z910⟩,⟨Z1818,(R (R Z5567 u29 29) u93 93),Z1818,Z1818⟩,⟨Z2829,Z6400,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4371 u29 29) u93 93),(R (R Z7641 u52 52) u116 116),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),Z5054,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,(R Z5683 u117 117),Z2030,Z2030⟩,⟨(R u57 Z3030 57),Z6742,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z546,Z4624,Z546,Z546⟩,⟨Z1358,(R Z5362 u127 127),Z1358,Z1358⟩,⟨(R u108 Z2274 108),(R Z5812 u117 117),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3386,Z6911,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z723 7),Z4847,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1641,Z5483,Z1641,Z1641⟩,⟨(R u108 Z2497 108),Z6076,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3633,(R (R Z7156 u52 52) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4002,Z7461,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4987 u117 117),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u108 Z1859 108),(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6484,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z387,(R (R Z4403 u29 29) u93 93),Z7712,Z387⟩,⟨Z1184,(R (R Z5228 u29 29) u93 93),Z1184,Z1184⟩,⟨Z2055,(R Z5717 u102 102),Z2055,Z2055⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6786,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R u92 Z580 92),(R Z4711 u117 117),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨Z1393,Z5398,Z1393,Z1393⟩,⟨Z2310,(R Z5831 u127 127),Z2310,Z2310⟩,⟨Z3446,Z6965,Z3446,Z3446⟩⟩,⟨⟨Z783,Z4880,Z783,Z783⟩,⟨(R u65 Z1692 65),(R Z5507 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6152,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,Z7203,Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38010 ok38010)
