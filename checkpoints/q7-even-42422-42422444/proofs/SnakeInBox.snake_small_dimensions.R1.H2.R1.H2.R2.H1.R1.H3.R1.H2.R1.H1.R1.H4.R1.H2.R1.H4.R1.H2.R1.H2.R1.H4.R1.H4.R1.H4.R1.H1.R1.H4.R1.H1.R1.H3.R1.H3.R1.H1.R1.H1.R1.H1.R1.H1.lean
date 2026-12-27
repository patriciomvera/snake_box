import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37436 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064886997046) (lf 882809985133166624) (lf 90117)) (node (lf 1324114369164197927) (lf 1053936877919060012) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 99740291233317385788735498) (lf 123153759010912) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056413) (lf 6051225685288554807304) (lf 2056413) (lf 2056413))) (node (node (lf 1155211) (lf 123154631475296) (lf 101160975794224) (lf 1155211)) (node (lf 7449600047) (lf 7527136373262611120182) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 1130493676355878932) (lf 5839167571) (lf 5839167571)) (node (lf 3375389) (lf 7453151215494289850380) (lf 3375389) (lf 3375389))) (node (node (lf 10182981046450943836164) (lf 117657945423944) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076626847213796245654) (lf 6845841466) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101304989) (lf 1103483074781839396) (lf 15101304989) (lf 15101304989)) (node (lf 3457353) (lf 693635709696950292) (lf 3457353) (lf 3457353))) (node (node (lf 18143888236565) (lf 954848888547246108) (lf 18143888236565) (lf 18143888236565)) (node (lf 11806208975238511067168) (lf 8456552520) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 9224444023324234301610) (lf 1130514569895690302) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408249) (lf 82468070096918) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1138823) (lf 918839886428602432) (lf 6789167521225479897124) (lf 1138823)) (node (lf 1400875) (lf 98964502691892) (lf 1400875) (lf 1400875)) (node (lf 1495239061920055308) (lf 134699301470216) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1040481) (lf 738665110377365512) (lf 1040481) (lf 1040481))) (node (node (lf 112711552835717) (lf 819740904289386524) (lf 936849882932101176) (lf 112711552835717)) (node (lf 3959857203) (lf 918834386387435574) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522515988) (lf 1130496975025029142) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227943) (lf 7231817308207136849932) (lf 3227943) (lf 3227943))) (node (node (lf 117110136348821) (lf 117657945456726) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639129) (lf 963875879145504832) (lf 12416639129) (lf 12416639129)) (node (lf 1008928926440472734) (lf 1103483074916057126) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375445) (lf 738671708655091732) (lf 3375445) (lf 3375445))) (node (node (lf 990895282651824268) (lf 1053928082765594652) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1017928978064244931) (lf 112158642585676) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 13503584176538181550126) (lf 1130534361507938372) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 85772108619804) (lf 828746997589868570) (lf 85772108619804) (lf 85772108619804)))) (node (node (node (lf 1409392645) (lf 9060728904) (lf 765703202024013862) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 98964502806580) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465223) (lf 1103496267042521096) (lf 5436465223) (lf 5436465223)) (node (lf 3449251) (lf 828737102924939272) (lf 3449251) (lf 3449251))) (node (node (lf 1302663) (lf 98966247522356) (lf 107758045675588) (lf 1302663)) (node (lf 1387139475112755220) (lf 100063612026934) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 103367511432038939215151174) (lf 1130494776270176282) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3391797) (lf 6789149493632830849036) (lf 3391797) (lf 3391797))) (node (node (lf 118209782161559) (lf 10201579622) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058205) (lf 963875881427320896) (lf 12685058205) (lf 12685058205)) (node (lf 123709958095056) (lf 1130507971483648042) (lf 123709958095056) (lf 123709958095056)) (node (lf 3539291) (lf 1071938082557001748) (lf 3539291) (lf 3539291))) (node (node (lf 2885984291) (lf 94566456180780) (lf 2885984291) (lf 2885984291)) (node (lf 116561924366468) (lf 1053958869091172436) (lf 116561924366468) (lf 116561924366468)) (node (lf 2023669) (lf 1130525566220091472) (lf 2023669) (lf 2023669)) (node (lf 10201686116) (lf 765696604954247194) (lf 10201686116) (lf 10201686116)))) (node (node (node (lf 1122439) (lf 117656804704342) (lf 909818389160575014) (lf 1122439)) (node (lf 846771849111306380) (lf 98964503035956) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1712209) (lf 1130496974353940492) (lf 1712209) (lf 1712209)) (node (lf 3260687) (lf 909801897425715208) (lf 3260687) (lf 3260687))) (node (node (lf 5570256915) (lf 1053942378564239414) (lf 5570256915) (lf 5570256915)) (node (lf 30239992635415) (lf 6040387642) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332425) (lf 138000118136864) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244351) (lf 855760899712466956) (lf 3244351) (lf 3244351))) (node (node (lf 101165338640520) (lf 7527091322972686172188) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115691372703) (lf 963886874261880904) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029808136231) (lf 16845045808) (lf 61029808136231) (lf 61029808136231)) (node (lf 3441003) (lf 999880487445659668) (lf 3441003) (lf 3441003))) (node (node (lf 55528894341157) (lf 954857685714108460) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964745) (lf 123152013983834) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007221) (lf 5534689829625983565832) (lf 2007221) (lf 2007221)) (node (lf 1053936879865249836) (lf 936833390257684506) (lf 1053936879865249836) (lf 1053936879865249836))))) (node (node (node (node (lf 155659) (lf 100064887291958) (lf 936856480001851424) (lf 155659)) (node (lf 819750800901554310) (lf 1053936879261270060) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 927853687049044106) (lf 8456700004) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007229) (lf 6789095448238279049224) (lf 2007229) (lf 2007229))) (node (node (lf 1155085) (lf 9329115238) (lf 107756837699632) (lf 1155085)) (node (lf 12819226791) (lf 8265006136212335362102) (lf 12819226791) (lf 12819226791)) (node (lf 5839151123) (lf 1130507970007253012) (lf 5839151123) (lf 5839151123)) (node (lf 3522845) (lf 8781316788803793485836) (lf 3522845) (lf 3522845))) (node (node (lf 117108257235091) (lf 10201579592) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558581) (lf 123153356161082) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 1130511269615927332) (lf 1826911) (lf 1826911)) (node (lf 3293515) (lf 7453178241490100633620) (lf 3293515) (lf 3293515))) (node (node (lf 1279039888305635348) (lf 918820092602056732) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953567420) (lf 8265096220299510841420) (lf 12953567420) (lf 12953567420)) (node (lf 15906726061) (lf 1130534361105285182) (lf 15906726061) (lf 15906726061)) (node (lf 3539321) (lf 828744800714293270) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1204363) (lf 105562445217856) (lf 90164651491364) (lf 1204363)) (node (lf 58827831877675) (lf 7896071253637961613364) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793849541) (lf 1130494775062216712) (lf 121509793849541) (lf 121509793849541)) (node (lf 794689) (lf 747672308155727880) (lf 794689) (lf 794689))) (node (node (lf 7527046280383705464964) (lf 963856092365504540) (lf 936849883469054008) (lf 7527046280383705464964)) (node (lf 12282405043) (lf 954863183406465078) (lf 12282405043) (lf 12282405043)) (node (lf 121510330671253) (lf 1130507970141470742) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162411) (lf 765688905285763084) (lf 3162411) (lf 3162411))) (node (node (lf 7822230220957885309074) (lf 117657945702486) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526425) (lf 105561572573248) (lf 12953526425) (lf 12953526425)) (node (lf 122609909481630) (lf 1130511269750145062) (lf 122609909481630) (lf 122609909481630)) (node (lf 3490133) (lf 7231871355800711905300) (lf 3490133) (lf 3490133))) (node (node (lf 12819095703) (lf 810742499382820908) (lf 12819095703) (lf 12819095703)) (node (lf 55530505183301) (lf 963886875201421396) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407344681134) (lf 16442392646) (lf 131407344681134) (lf 131407344681134)) (node (lf 98966248153140) (lf 84668301180954) (lf 98966248153140) (lf 98966248153140)))) (node (node (node (lf 4630683653) (lf 963886877550231636) (lf 7010591501604692099110) (lf 4630683653)) (node (lf 1417261) (lf 7896161325630509187124) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 1103503963624030216) (lf 6375989323) (lf 6375989323)) (node (lf 3227913) (lf 855758700689211400) (lf 3227913) (lf 3227913))) (node (node (lf 1695903) (lf 963869286505037876) (lf 114355115524166) (lf 1695903)) (node (lf 103916265447573) (lf 100064014827574) (lf 103916265447573) (lf 103916265447573)) (node (lf 135254830145746) (lf 1130507970409906202) (lf 135254830145746) (lf 135254830145746)) (node (lf 3522869) (lf 6789167508031340363788) (lf 3522869) (lf 3522869))) (node (node (lf 7895918115861830975622) (lf 774704901707366428) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738356244535) (lf 105561572720704) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913040483) (lf 1130517867088445482) (lf 6913040483) (lf 6913040483)) (node (lf 3514795) (lf 855765298966937620) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 864785692495446060) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 117655797973078) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007219) (lf 138004682096728) (lf 2007219) (lf 2007219)) (node (lf 10201653374) (lf 7010591495007622332442) (lf 10201653374) (lf 10201653374)))) (node (node (node (lf 17716813828) (lf 117656200593419) (lf 936839987864404006) (lf 17716813828)) (node (lf 8707709974640019669132) (lf 1053941277307781172) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513262256791076940) (lf 1103489670241091596) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 3195157) (lf 1071931485487562760) (lf 3195157) (lf 3195157))) (node (node (lf 14161191059) (lf 116558433779770) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 954875276826345530) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691792317210438565960) (lf 134703328296992) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3522881) (lf 882782498684698636) (lf 3522881) (lf 3522881))) (node (node (lf 50031738724379) (lf 85766739279900) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935485086) (lf 116556688949320) (lf 105565935485086) (lf 105565935485086)) (node (lf 1925227) (lf 1103489673193881656) (lf 1925227) (lf 1925227)) (node (lf 3244399) (lf 82468069965846) (lf 3244399) (lf 3244399))) (node (node (lf 10773348927598900822020) (lf 963864884297777196) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933703852041) (lf 8456536154) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121147447) (lf 7674512142180183867400) (lf 8121147447) (lf 8121147447)) (node (lf 94566456066059) (lf 1071941381092212762) (lf 94566456066059) (lf 94566456066059))))) (node (node (node (node (lf 548883) (lf 117656804573242) (lf 5906153504) (lf 548883)) (node (lf 12416508041) (lf 819754094268170292) (lf 12416508041) (lf 12416508041)) (node (lf 1053955576127045770) (lf 128651317149802) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1126034063100707004) (lf 693629115311538184) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 9887797121270128132100) (lf 128651921178730) (lf 111056580591664) (lf 9887797121270128132100)) (node (lf 1369129474381430828) (lf 864791192066850870) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14295916691) (lf 1130514567077117972) (lf 14295916691) (lf 14295916691)) (node (lf 3277089) (lf 675616913140924428) (lf 3277089) (lf 3277089))) (node (node (lf 86321931657349) (lf 112160387612748) (lf 86321931657349) (lf 86321931657349)) (node (lf 1405158271937331252) (lf 128649974825018) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 69825364451415) (lf 1103496268921569316) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457357) (lf 765693303332274196) (lf 3457357) (lf 3457357))) (node (node (lf 103914386186381) (lf 963856090620674076) (lf 103914386186381) (lf 103914386186381)) (node (lf 4765294659) (lf 112158239834188) (lf 4765294659) (lf 4765294659)) (node (lf 1957999) (lf 1130514570298343492) (lf 1957999) (lf 1957999)) (node (lf 3383707) (lf 936831191234428950) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 105562445381696) (lf 7231979450987862016036) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 864790091347263540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301325) (lf 1103483072902791176) (lf 121510062301325) (lf 121510062301325)) (node (lf 3219847) (lf 747672310840082440) (lf 3219847) (lf 3219847))) (node (node (lf 1187979) (lf 85772108496924) (lf 7674728344649111994430) (lf 1187979)) (node (lf 12282388627) (lf 963870384271835190) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 1130514567211335702) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3457325) (lf 76970511826956) (lf 3457325) (lf 3457325))) (node (node (lf 1237015) (lf 10201530458) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629418) (lf 918839885153534016) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338129) (lf 1130517866820010022) (lf 6510338129) (lf 6510338129)) (node (lf 3490135) (lf 765693303735009300) (lf 3490135) (lf 3490135))) (node (node (lf 53330676293661) (lf 819749698234925100) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926681115943860034904068) (lf 116556688998484) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15973843152) (lf 138004682096710) (lf 15973843152) (lf 15973843152)) (node (lf 105563317952576) (lf 738675007189975066) (lf 105563317952576) (lf 105563317952576)))) (node (node (node (lf 11074084997) (lf 116557293224020) (lf 7674674288259443916838) (lf 11074084997)) (node (lf 26941055082509) (lf 954862085505450036) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 1130484879725854732) (lf 7449862223) (lf 7449862223)) (node (lf 3178765) (lf 7674728314962298044424) (lf 3178765) (lf 3178765))) (node (node (lf 14026940557) (lf 1053941279052611636) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759956) (lf 105559156588602) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135254830145686) (lf 1130514567479771162) (lf 135254830145686) (lf 135254830145686)) (node (lf 3227961) (lf 8191120057635816423436) (lf 3227961) (lf 3227961))) (node (node (lf 84122774184073) (lf 774704904660156444) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576148527) (lf 105561572802624) (lf 34638576148527) (lf 34638576148527)) (node (lf 6913024035) (lf 134702522892336) (lf 6913024035) (lf 6913024035)) (node (lf 3457381) (lf 8781532965983954173972) (lf 3457381) (lf 3457381))) (node (node (lf 11476983971) (lf 954857684640268332) (lf 11476983971) (lf 11476983971)) (node (lf 12027736550504451858498) (lf 1008923972329013334) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 2023603) (lf 6051162634893771505672) (lf 2023603) (lf 2023603)) (node (lf 864776899690758172) (lf 828746999737548826) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 9731907717) (lf 9329164378) (lf 93464394334250) (lf 9731907717)) (node (lf 3288719399) (lf 954863182198292534) (lf 3288719399) (lf 3288719399)) (node (lf 14027448525) (lf 1130517865075179532) (lf 14027448525) (lf 14027448525)) (node (lf 3227927) (lf 6051198665889813790732) (lf 3227927) (lf 3227927))) (node (node (lf 12013756563) (lf 105563317403712) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 116556286296122) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909905947) (lf 138002668584992) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227973) (lf 8191264172823892541452) (lf 3227973) (lf 3227973))) (node (node (lf 10404369013426366930954) (lf 85770363158556) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 35738356228145) (lf 117656200593480) (lf 35738356228145) (lf 35738356228145)) (node (lf 1630363545429098538) (lf 1130517868027969592) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359091) (lf 738672808166719510) (lf 3359091) (lf 3359091))) (node (node (lf 11611185285) (lf 963864886713696300) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 128651317035098) (lf 1663051) (lf 1663051)) (node (lf 7986798679) (lf 6051207670890045292552) (lf 7986798679) (lf 7986798679)) (node (lf 1008905281906409524) (lf 91264163037216) (lf 1008905281906409524) (lf 1008905281906409524))))) (node (node (node (node (lf 1138821) (lf 8053538827) (lf 130849266401312) (lf 1138821)) (node (lf 1515685) (lf 819754096281436212) (lf 1515685) (lf 1515685)) (node (lf 42336231399437) (lf 1130484879457419272) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523604031) (lf 74772696530952) (lf 8523604031) (lf 8523604031))) (node (node (lf 112710479126669) (lf 8456699915) (lf 855785088968278072) (lf 112710479126669)) (node (lf 167130062790702) (lf 100063611781174) (lf 167130062790702) (lf 167130062790702)) (node (lf 1744981) (lf 1130488178931875862) (lf 1744981) (lf 1744981)) (node (lf 3195173) (lf 6125012663782550487052) (lf 3195173) (lf 3195173))) (node (node (lf 117108257235077) (lf 116558433910868) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639157) (lf 128651317035066) (lf 12416639157) (lf 12416639157)) (node (lf 12913288357382577635406) (lf 1103512761596231716) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3211601) (lf 81368558338068) (lf 3211601) (lf 3211601))) (node (node (lf 990878240020267148) (lf 85769960849436) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161584323) (lf 1008918475173527628) (lf 14161584323) (lf 14161584323)) (node (lf 69826438324271) (lf 138001863344196) (lf 69826438324271) (lf 69826438324271)) (node (lf 9060286475) (lf 999881586957287446) (lf 9060286475) (lf 9060286475)))) (node (node (node (lf 872488965) (lf 117656804573256) (lf 90165859631140) (lf 872488965)) (node (lf 129204227498147) (lf 954862082686779444) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854107422429315212) (lf 1130511267736879112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3285391) (lf 74771488702472) (lf 3285391) (lf 3285391))) (node (node (lf 1695889) (lf 963864888458526764) (lf 104459510792254) (lf 1695889)) (node (lf 31339638464533) (lf 1008906380545622070) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775720983) (lf 1130534358420930582) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244337) (lf 7453223273088327909388) (lf 3244337) (lf 3244337))) (node (node (lf 1252047979033059346) (lf 10201530468) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 12953559221) (lf 954868680830386240) (lf 12953559221) (lf 12953559221)) (node (lf 6510223393) (lf 1130534359494672422) (lf 6510223393) (lf 6510223393)) (node (lf 3359067) (lf 765693306419363860) (lf 3359067) (lf 3359067))) (node (node (lf 158336117375009) (lf 94564040261676) (lf 158336117375009) (lf 158336117375009)) (node (lf 954875284410613892) (lf 116556286427220) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 811091) (lf 1130525565817438282) (lf 811091) (lf 811091)) (node (lf 117657945825366) (lf 747682206444732442) (lf 117657945825366) (lf 117657945825366)))) (node (node (node (lf 13221601413) (lf 116557561708628) (lf 7231979452087373643814) (lf 13221601413)) (node (lf 103915460059301) (lf 98964502954036) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972619) (lf 134699569905676) (lf 14966972619) (lf 14966972619)) (node (lf 3293453) (lf 909801896486158344) (lf 3293453) (lf 3293453))) (node (node (lf 1543675923) (lf 864791194214334518) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 1053947873035026490) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 1130534358689366042) (lf 66526426882133) (lf 66526426882133)) (node (lf 3440955) (lf 999876089398820876) (lf 3440955) (lf 3440955))) (node (node (lf 828746454143238280) (lf 7896017197248293535772) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11732696719620923932718) (lf 1053947874377547840) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 195719848542276) (lf 16844898352) (lf 195719848542276) (lf 195719848542276)) (node (lf 3408231) (lf 999880487445512212) (lf 3408231) (lf 3408231))) (node (node (lf 15235113123) (lf 7822338316140471222316) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 1053959967663243350) (lf 48933166964805) (lf 48933166964805)) (node (lf 1859763) (lf 7231754255613330292744) (lf 1859763) (lf 1859763)) (node (lf 1008892087766876188) (lf 855768597501820954) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 106507) (lf 123153356161035) (lf 855777393594843178) (lf 106507)) (node (lf 4228243499) (lf 100062403706934) (lf 4228243499) (lf 4228243499)) (node (lf 14027432081) (lf 1130485979774369812) (lf 14027432081) (lf 14027432081)) (node (lf 3162395) (lf 6789068428839538032652) (lf 3162395) (lf 3162395))) (node (node (lf 29139004465171) (lf 105563317649472) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968320663) (lf 1053959967663112250) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154224209946) (lf 1103473179177041956) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260743) (lf 693635708623208468) (lf 3260743) (lf 3260743))) (node (node (lf 86871888846986) (lf 864776897073512476) (lf 86871888846986) (lf 86871888846986)) (node (lf 4362592289) (lf 123153758814280) (lf 4362592289) (lf 4362592289)) (node (lf 131407411765419) (lf 1130534360702631992) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506547) (lf 765694403246637078) (lf 3506547) (lf 3506547))) (node (node (lf 1368103) (lf 1008900882584829996) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 123153356210272) (lf 58829979639883) (lf 58829979639883)) (node (lf 8120901689) (lf 675614715594063880) (lf 8120901689) (lf 8120901689)) (node (lf 100064886734902) (lf 5905973280) (lf 100064886734902) (lf 100064886734902)))))) (node (node (node (node (node (lf 155653) (lf 1008906381418037302) (lf 104458302767136) (lf 155653)) (node (lf 10847144912193109418018) (lf 94566053888044) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 113813212455107) (lf 8053899364) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056381) (lf 6125012661583527231496) (lf 2056381) (lf 2056381))) (node (node (lf 1269899) (lf 8053882891) (lf 882809985133166640) (lf 1269899)) (node (lf 11745452199) (lf 7822284278442500816950) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 1130494775867523092) (lf 6107603027) (lf 6107603027)) (node (lf 3440925) (lf 7674512144379207122956) (lf 3440925) (lf 3440925))) (node (node (lf 10182981059645083369476) (lf 123155503644744) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651826838) (lf 128649974726714) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832804045) (lf 1130504672546062372) (lf 14832804045) (lf 14832804045)) (node (lf 3490121) (lf 7010456383720266088468) (lf 3490121) (lf 3490121))) (node (node (lf 18143888236557) (lf 85767947354140) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421881) (lf 128650914381896) (lf 106115691421881) (lf 106115691421881)) (node (lf 9224435015574619766954) (lf 1130517868430622782) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3449251) (lf 82469278056470) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204359) (lf 954868683447631936) (lf 765702101304426532) (lf 1204359)) (node (lf 25841543503907) (lf 864790089333997620) (lf 25841543503907) (lf 25841543503907)) (node (lf 114912724082885) (lf 137997836353544) (lf 114912724082885) (lf 114912724082885)) (node (lf 1040449) (lf 7453223270889304653832) (lf 1040449) (lf 1040449))) (node (node (lf 112711552966797) (lf 85772107989020) (lf 101160975908920) (lf 112711552966797)) (node (lf 3959873587) (lf 918834387595395126) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 137998776008726) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260711) (lf 693631313126834188) (lf 3260711) (lf 3260711))) (node (node (lf 117110136283269) (lf 1008923974476496982) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 1008911876090298432) (lf 12953526453) (lf 12953526453)) (node (lf 123160269340830) (lf 1130504672680280102) (lf 123160269340830) (lf 123160269340830)) (node (lf 3391829) (lf 6272640663966070390804) (lf 3391829) (lf 3391829))) (node (node (lf 10671579287) (lf 1053928083168247836) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 1053954471044661324) (lf 1613893) (lf 1613893)) (node (lf 110621361574202983892762670) (lf 138002265882694) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 85772108652572) (lf 855768595756744730) (lf 85772108652572) (lf 85772108652572)))) (node (node (node (lf 2483134469) (lf 9329164360) (lf 828753594659766310) (lf 2483134469)) (node (lf 1053937981860438154) (lf 7822338320538517733428) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 6376005711) (lf 1130517864806744072) (lf 6376005711) (lf 6376005711)) (node (lf 3383707) (lf 7674674271766769500168) (lf 3383707) (lf 3383707))) (node (node (lf 1433735) (lf 864790094702706740) (lf 999906875724578884) (lf 1433735)) (node (lf 103915996995749) (lf 100064014680118) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038389123694614) (lf 1130496975293464602) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3424565) (lf 747674508655378444) (lf 3424565) (lf 3424565))) (node (node (lf 118209782145171) (lf 128653061980266) (lf 118209782145171) (lf 118209782145171)) (node (lf 12684992669) (lf 963875881829974080) (lf 12684992669) (lf 12684992669)) (node (lf 15101313232) (lf 1130511270018580522) (lf 15101313232) (lf 15101313232)) (node (lf 3211615) (lf 7231952420594004721684) (lf 3211615) (lf 3211615))) (node (node (lf 2886000675) (lf 7527136367765052981292) (lf 2886000675) (lf 2886000675)) (node (lf 47833655337027) (lf 116556689244244) (lf 47833655337027) (lf 47833655337027)) (node (lf 2056437) (lf 1130534362313244752) (lf 2056437) (lf 2056437)) (node (lf 10201653350) (lf 8191120065332397817882) (lf 10201653350) (lf 10201653350)))) (node (node (node (lf 1237127) (lf 117654589980683) (lf 936839987327451174) (lf 1237127)) (node (lf 1062952877763674276) (lf 98964100399156) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395977) (lf 137998104920076) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293455) (lf 936823495189987336) (lf 3293455) (lf 3293455))) (node (node (lf 10134659219) (lf 100065759658038) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 6845694010) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 16844718112) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277119) (lf 855760900920426508) (lf 3277119) (lf 3277119))) (node (node (lf 101165338624136) (lf 819740902141902876) (lf 101165338624136) (lf 101165338624136)) (node (lf 864796144030826654) (lf 1008922871206674504) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13208400242012121219142) (lf 138003608223792) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457387) (lf 1071938082557329428) (lf 3457387) (lf 3457387))) (node (node (lf 55528894275589) (lf 954857685848326188) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852101) (lf 123153356161114) (lf 48933703852101) (lf 48933703852101)) (node (lf 8523817079) (lf 5682263782215928414216) (lf 8523817079) (lf 8523817079)) (node (lf 1053936880133685292) (lf 84668301492250) (lf 1053936880133685292) (lf 1053936880133685292))))) (node (node (node (node (lf 286731) (lf 105557411708939) (lf 107758045659168) (lf 286731)) (node (lf 12416508069) (lf 94566456688684) (lf 12416508069) (lf 12416508069)) (node (lf 8634004080183119200394) (lf 128650914381926) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941725) (lf 7010456377123196321800) (lf 1941725) (lf 1941725))) (node (node (lf 42334217805837) (lf 8456552459) (lf 107758045659184) (lf 42334217805837)) (node (lf 16040452263) (lf 864791190724673590) (lf 16040452263) (lf 16040452263)) (node (lf 6107586627) (lf 1103489670777962516) (lf 6107586627) (lf 6107586627)) (node (lf 3178785) (lf 5682272791614206427148) (lf 3178785) (lf 3178785))) (node (node (lf 99516339626131) (lf 954875281389813836) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279136309) (lf 123153758814266) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332690034775) (lf 134701180829732) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342667) (lf 693635712381304852) (lf 3342667) (lf 3342667))) (node (node (lf 1279039888305635340) (lf 954848890963263516) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953567416) (lf 954875279242330188) (lf 12953567416) (lf 12953567416)) (node (lf 1941709) (lf 134703328313412) (lf 1941709) (lf 1941709)) (node (lf 3187075) (lf 855766398478565398) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 1053947873035026443) (lf 936838887815643172) (lf 1335435)) (node (lf 58827831894059) (lf 864790090541957172) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 1130496974085505032) (lf 112713566560397) (lf 112713566560397)) (node (lf 3162371) (lf 6789149491433807593480) (lf 3162371) (lf 3162371))) (node (node (lf 7527046286980976582794) (lf 85772108251164) (lf 999900278654959672) (lf 7527046286980976582794)) (node (lf 12148170915) (lf 954863184614424630) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269653364932) (lf 1103489670912180246) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195179) (lf 828739301008474124) (lf 3195179) (lf 3195179))) (node (node (lf 7822230218758660702340) (lf 117657945751638) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 864792845495992472) (lf 7822338327135587500096) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1843297) (lf 134701315047462) (lf 1843297) (lf 1843297)) (node (lf 3539285) (lf 7453232284685629177876) (lf 3539285) (lf 3539285))) (node (node (lf 14966579351) (lf 819749694074175532) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 963886876543598676) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958125) (lf 16845045830) (lf 1958125) (lf 1958125)) (node (lf 98966248185908) (lf 6272631660065350516762) (lf 98966248185908) (lf 98966248185908)))) (node (node (node (lf 4630814725) (lf 116557292978260) (lf 7231952430489609371686) (lf 4630814725)) (node (lf 26941055131685) (lf 8265096207105371308084) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 1130525561388253192) (lf 7449731147) (lf 7449731147)) (node (lf 3260681) (lf 7674701293364533772296) (lf 3260681) (lf 3260681))) (node (node (lf 1695919) (lf 98966247784500) (lf 999913472794427462) (lf 1695919)) (node (lf 101716973625493) (lf 105557948629050) (lf 101716973625493) (lf 101716973625493)) (node (lf 122060220809366) (lf 1103489671180615706) (lf 122060220809366) (lf 122060220809366)) (node (lf 3359031) (lf 765688907164893196) (lf 3359031) (lf 3359031))) (node (node (lf 7896026202252887867526) (lf 7084324429206577840156) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35738356244527) (lf 1008911877701107776) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181475939) (lf 138000118513706) (lf 7181475939) (lf 7181475939)) (node (lf 3375461) (lf 882786895523250196) (lf 3375461) (lf 3375461))) (node (node (lf 11476967587) (lf 8633941012189639344172) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 117656200626262) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056439) (lf 1130534363252768862) (lf 2056439) (lf 2056439)) (node (lf 10201579531) (lf 7231952423892539605018) (lf 10201579531) (lf 10201579531)))) (node (node (node (lf 145140366778372) (lf 6845841419) (lf 1071947978161979430) (lf 145140366778372)) (node (lf 1062952877763625100) (lf 98964503199796) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513262256791076936) (lf 134699570216972) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 3227925) (lf 5534689831825006821388) (lf 3227925) (lf 3227925))) (node (node (lf 10403111059) (lf 128653061865530) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 112156226453562) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691900407449987498068) (lf 138001863180320) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3547567) (lf 8191237151226128269324) (lf 3547567) (lf 3547567))) (node (node (lf 50031738707987) (lf 918820090991296540) (lf 50031738707987) (lf 50031738707987)) (node (lf 864796144030826654) (lf 1008923970718318664) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61030076604459) (lf 134702523007032) (lf 61030076604459) (lf 61030076604459)) (node (lf 3285391) (lf 82469277925398) (lf 3285391) (lf 3285391))) (node (node (lf 11611185315) (lf 8265105209906579554348) (lf 11611185315) (lf 11611185315)) (node (lf 12101460473106039095364) (lf 8053899354) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 8523800679) (lf 666607517547266056) (lf 8523800679) (lf 8523800679)) (node (lf 94567329153068) (lf 90164651393056) (lf 94567329153068) (lf 94567329153068))))) (node (node (node (node (lf 548899) (lf 9328869434) (lf 111056580591648) (lf 548899)) (node (lf 1515687) (lf 8264961099116549947444) (lf 1515687) (lf 1515687)) (node (lf 1679437) (lf 1103458883646619656) (lf 1679437) (lf 1679437)) (node (lf 8523800671) (lf 828737101985218568) (lf 8523800671) (lf 8523800671))) (node (node (lf 9887797121271134789642) (lf 128651317035019) (lf 114355115524144) (lf 9887797121271134789642)) (node (lf 1369129474381430828) (lf 864791192469504054) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430134467) (lf 1130517865612050452) (lf 14430134467) (lf 14430134467)) (node (lf 3293473) (lf 675616914617319436) (lf 3293473) (lf 3293473))) (node (node (lf 99516339658901) (lf 963886878691082324) (lf 99516339658901) (lf 99516339658901)) (node (lf 11511308769138242404404) (lf 8053899322) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 69825364451407) (lf 1130517866685792292) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490125) (lf 81367081943060) (lf 3490125) (lf 3490125))) (node (node (lf 121506572230797) (lf 85769960767516) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033730115) (lf 1008918473428697164) (lf 5033730115) (lf 5033730115)) (node (lf 69826438324327) (lf 1103496271069052996) (lf 69826438324327) (lf 69826438324327)) (node (lf 3408255) (lf 82469278236694) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597603) (lf 105562176995392) (lf 855774095059959844) (lf 1597603)) (node (lf 90068884532267570048622602) (lf 8633941016587685855284) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130306155323533) (lf 1130504670667014152) (lf 130306155323533) (lf 130306155323533)) (node (lf 3227907) (lf 765686706665242632) (lf 3227907) (lf 3227907))) (node (node (lf 1187975) (lf 85772108546076) (lf 882809986475393086) (lf 1187975)) (node (lf 819754100241744018) (lf 100063611928630) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1098999269653250196) (lf 1130517865746268182) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3522861) (lf 76971719786508) (lf 3522861) (lf 3522861))) (node (node (lf 152835740327954) (lf 10201579610) (lf 152835740327954) (lf 152835740327954)) (node (lf 1414164371814629402) (lf 918839885556187200) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332689952801) (lf 134701315194918) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178841) (lf 7231889370199221420052) (lf 3178841) (lf 3178841))) (node (node (lf 158333969637404) (lf 819749698637578284) (lf 158333969637404) (lf 158333969637404)) (node (lf 117111747289283) (lf 1008922871475208276) (lf 117111747289283) (lf 117111747289283)) (node (lf 974947) (lf 1130517869235929162) (lf 974947) (lf 974947)) (node (lf 10201653320) (lf 6789149501329412243482) (lf 10201653320) (lf 10201653320)))) (node (node (node (lf 13221568645) (lf 116556286296075) (lf 828753596807315494) (lf 13221568645)) (node (lf 1351106279510458404) (lf 963869284357554228) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448523) (lf 1130485979237498892) (lf 14027448523) (lf 14027448523)) (node (lf 3195149) (lf 882780299661443080) (lf 3195149) (lf 3195149))) (node (node (lf 14026940553) (lf 98966248030260) (lf 14026940553) (lf 14026940553)) (node (lf 9002839869819446395028) (lf 1008911876090232890) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951382) (lf 1130517866014703642) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3277113) (lf 882782497342357516) (lf 3277113) (lf 3277113))) (node (node (lf 101715094462613) (lf 774704905868115996) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823216705591) (lf 105561170165824) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772442819) (lf 138001057775664) (lf 15772442819) (lf 15772442819)) (node (lf 3506533) (lf 909808493555925012) (lf 3506533) (lf 3506533))) (node (node (lf 12013854883) (lf 1008900880974020652) (lf 12013854883) (lf 12013854883)) (node (lf 12027736550504854519879) (lf 1008923972731666518) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 2056403) (lf 6272523563778688778248) (lf 2056403) (lf 2056403)) (node (lf 954848891969896476) (lf 8781478926086960513050) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 10268778629) (lf 123154362826848) (lf 7010591503803715354666) (lf 10268778629)) (node (lf 4228259887) (lf 100061598400566) (lf 4228259887) (lf 4228259887)) (node (lf 15101206735) (lf 134699570364428) (lf 15101206735) (lf 15101206735)) (node (lf 3277079) (lf 6124985642184786214924) (lf 3277079) (lf 3277079))) (node (node (lf 14161240211) (lf 963875883574804544) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 116556688949306) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 16442392608) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162439) (lf 999876089399148556) (lf 3162439) (lf 3162439))) (node (node (lf 10404369013426299748362) (lf 864776895194464284) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 35738356228129) (lf 8053801032) (lf 35738356228129) (lf 35738356228129)) (node (lf 1630361895557480490) (lf 134702523154488) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391859) (lf 6789149499130388987926) (lf 3391859) (lf 3391859))) (node (node (lf 12148056197) (lf 94564845830188) (lf 12148056197) (lf 12148056197)) (node (lf 50033081294923) (lf 8456699994) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577650871) (lf 675614714117668872) (lf 16577650871) (lf 16577650871)) (node (lf 98964099989515) (lf 91265370996768) (lf 98964099989515) (lf 98964099989515))))) (node (node (node (node (lf 1204357) (lf 9329115194) (lf 6789149506826970382372) (lf 1204357)) (node (lf 1351817) (lf 819754096684089396) (lf 1351817) (lf 1351817)) (node (lf 44535388872717) (lf 1103464381204840456) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438225983) (lf 6125057697579801018376) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 112711552868493) (lf 9329164408) (lf 855785090176237624) (lf 112711552868493)) (node (lf 167130062790700) (lf 100064014434358) (lf 167130062790700) (lf 167130062790700)) (node (lf 48933972369477) (lf 137998775877654) (lf 48933972369477) (lf 48933972369477)) (node (lf 3227941) (lf 6272586616372495335436) (lf 3227941) (lf 3227941))) (node (node (lf 117110136316053) (lf 116558433927252) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107974297) (lf 8456699962) (lf 101717107974297) (lf 101717107974297)) (node (lf 123710025162959) (lf 1130534359360454692) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244369) (lf 81369766297620) (lf 3244369) (lf 3244369))) (node (node (lf 990895282651873428) (lf 85770363502620) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15235326147) (lf 112158239916108) (lf 15235326147) (lf 15235326147)) (node (lf 69826438291535) (lf 1103503967650562116) (lf 69826438291535) (lf 69826438291535)) (node (lf 112159246352395) (lf 738675003700281370) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 1409359877) (lf 123154362794056) (lf 936838888352776228) (lf 1409359877)) (node (lf 129204361715875) (lf 963869282075738164) (lf 129204361715875) (lf 129204361715875)) (node (lf 8707854109071898083468) (lf 134699301781512) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3293443) (lf 909801896485978120) (lf 3293443) (lf 3293443))) (node (node (lf 1302667) (lf 94568201519148) (lf 909831584239665214) (lf 1302667)) (node (lf 1387139475112869924) (lf 100063612010550) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 48934106488855) (lf 134700509429786) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260721) (lf 7674584201973245181964) (lf 3260721) (lf 3260721))) (node (node (lf 100615582834835) (lf 10201579620) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953559213) (lf 954868682172563520) (lf 12953559213) (lf 12953559213)) (node (lf 123710025212113) (lf 138000118186026) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440987) (lf 882786895388868628) (lf 3440987) (lf 3440987))) (node (node (lf 1297089473536073756) (lf 94564845568044) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 112163408068740) (lf 116556689080404) (lf 112163408068740) (lf 112163408068740)) (node (lf 811059) (lf 1130534361910591562) (lf 811059) (lf 811059)) (node (lf 10201653338) (lf 8781397861293667696666) (lf 10201653338) (lf 10201653338)))) (node (node (node (lf 11074183301) (lf 117656804606038) (lf 855775194571587622) (lf 11074183301)) (node (lf 95119232770189) (lf 1008905280631341108) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 137998104789004) (lf 16040714443) (lf 16040714443)) (node (lf 3162383) (lf 936823494653034504) (lf 3162383) (lf 3162383))) (node (node (lf 1812111379) (lf 100065759264822) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930791) (lf 105561169854522) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348809) (lf 134701180551200) (lf 53332287348809) (lf 53332287348809)) (node (lf 3473723) (lf 7010591487311040937996) (lf 3473723) (lf 3473723))) (node (node (lf 84122707067016) (lf 810733702887145500) (lf 84122707067016) (lf 84122707067016)) (node (lf 11732696719620923899950) (lf 105561572966464) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 195719848542244) (lf 138002265882672) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457383) (lf 909808494495481876) (lf 3457383) (lf 3457383))) (node (node (lf 8338730055520019054755) (lf 918828890037256236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 117655798071382) (lf 40136939708425) (lf 40136939708425)) (node (lf 1728691) (lf 630578719320277000) (lf 1728691) (lf 1728691)) (node (lf 85770967482396) (lf 882790194058133530) (lf 85770967482396) (lf 85770967482396)))) (node (node (node (lf 221195) (lf 123154631426144) (lf 8781505956480817807402) (lf 221195)) (node (lf 7449468971) (lf 1053942375476838454) (lf 7449468971) (lf 7449468971)) (node (lf 15101206673) (lf 1103466581033435156) (lf 15101206673) (lf 15101206673)) (node (lf 3195163) (lf 7010429357724455305228) (lf 3195163) (lf 3195163))) (node (node (lf 46731190509587) (lf 105563317796928) (lf 46731190509587) (lf 46731190509587)) (node (lf 7010591510958326464662) (lf 117655797940282) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558295504352788506) (lf 1130494776941264932) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293511) (lf 6051225691885624573972) (lf 3293511) (lf 3293511))) (node (node (lf 85772310036618) (lf 8633941003393546321948) (lf 85772310036618) (lf 85772310036618)) (node (lf 35737953509409) (lf 8053882952) (lf 35737953509409) (lf 35737953509409)) (node (lf 129207851638955) (lf 1103489673596534846) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539315) (lf 6789167513528898502678) (lf 3539315) (lf 3539315))) (node (node (lf 30239724199971) (lf 1008900882987483180) (lf 30239724199971) (lf 30239724199971)) (node (lf 58829979607107) (lf 123153758863456) (lf 58829979607107) (lf 58829979607107)) (node (lf 1693419988264353848) (lf 7674521149379438624776) (lf 1693419988264353848) (lf 1693419988264353848)) (node (lf 864791188308672523) (lf 855785088431357984) (lf 864791188308672523) (lf 864791188308672523)))))) (node (node (node (node (node (lf 286725) (lf 100063611633675) (lf 104459510726688) (lf 286725)) (node (lf 12282290339) (lf 94566456541228) (lf 12282290339) (lf 12282290339)) (node (lf 129206375243971) (lf 8456552548) (lf 129206375243971) (lf 129206375243971)) (node (lf 2007277) (lf 6272586614173472079880) (lf 2007277) (lf 2007277))) (node (node (lf 1400971) (lf 9329115236) (lf 104458302767152) (lf 1400971)) (node (lf 12819226795) (lf 7896071254737473241142) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 1130496974890811412) (lf 6107619411) (lf 6107619411)) (node (lf 3473693) (lf 666609716570521612) (lf 3473693) (lf 3473693))) (node (node (lf 86321931657363) (lf 10201366600) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 8053801018) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832803997) (lf 1130507971080994852) (lf 14832803997) (lf 14832803997)) (node (lf 3162443) (lf 7231817312605183361044) (lf 3162443) (lf 3162443))) (node (node (lf 15944730714125) (lf 85769960620060) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624304824) (lf 128651317035080) (lf 106115624304824) (lf 106115624304824)) (node (lf 1941739) (lf 138001460691006) (lf 1941739) (lf 1941739)) (node (lf 3473785) (lf 828744799506333718) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1335431) (lf 105562445135936) (lf 7674611236765148987428) (lf 1335431)) (node (lf 32438747504683) (lf 7527136372163099492404) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510062301387) (lf 1103472077786349576) (lf 121510062301387) (lf 121510062301387)) (node (lf 991329) (lf 738665111585325064) (lf 991329) (lf 991329))) (node (node (lf 6346382602072256233604) (lf 864776900563173404) (lf 999900278654812216) (lf 6346382602072256233604)) (node (lf 3959840803) (lf 918834387998048310) (lf 3959840803) (lf 3959840803)) (node (lf 1531272257522401300) (lf 1103483073842315286) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3309863) (lf 693631314334793740) (lf 3309863) (lf 3309863))) (node (node (lf 6641530511650192507012) (lf 117657945538646) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288703129) (lf 105559827742784) (lf 106115288703129) (lf 106115288703129)) (node (lf 123160269275294) (lf 1130507971215212582) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424597) (lf 747678905225494548) (lf 3424597) (lf 3424597))) (node (node (lf 12819095707) (lf 85770363666460) (lf 12819095707) (lf 12819095707)) (node (lf 46734143692867) (lf 112158642733132) (lf 46734143692867) (lf 46734143692867)) (node (lf 16040943823) (lf 134704133701702) (lf 16040943823) (lf 16040943823)) (node (lf 94568201642028) (lf 882790193923620890) (lf 94568201642028) (lf 94568201642028)))) (node (node (node (lf 4630618117) (lf 112159515148364) (lf 91264163119142) (lf 4630618117)) (node (lf 1053936882281627786) (lf 918833288083767348) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7449747535) (lf 134699301928968) (lf 7449747535) (lf 7449747535)) (node (lf 3178761) (lf 828737104132898824) (lf 3178761) (lf 3178761))) (node (node (lf 1695879) (lf 98966247637044) (lf 936856480538820676) (lf 1695879)) (node (lf 103915996995733) (lf 1053942376416755766) (lf 103915996995733) (lf 103915996995733)) (node (lf 122609976631447) (lf 137999044444186) (lf 122609976631447) (lf 122609976631447)) (node (lf 3473717) (lf 7453232280287582666764) (lf 3473717) (lf 3473717))) (node (node (lf 118209782210711) (lf 128653062029418) (lf 118209782210711) (lf 118209782210711)) (node (lf 864795044384964764) (lf 1008911876090445888) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101296848) (lf 138000118366250) (lf 15101296848) (lf 15101296848)) (node (lf 3277151) (lf 828743701202665492) (lf 3277151) (lf 3277151))) (node (node (lf 3422871587) (lf 7822284272944942678060) (lf 3422871587) (lf 3422871587)) (node (lf 47834058006599) (lf 117654455795798) (lf 47834058006599) (lf 47834058006599)) (node (lf 2007267) (lf 134705073340504) (lf 2007267) (lf 2007267)) (node (lf 10201653368) (lf 84667093352474) (lf 10201653368) (lf 10201653368)))) (node (node (node (lf 1368199) (lf 117656804851798) (lf 91265371258918) (lf 1368199)) (node (lf 1062944631225090188) (lf 98964503052340) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396644407632502292552) (lf 1103483073171226636) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 3326223) (lf 8191291192222633558024) (lf 3326223) (lf 3326223))) (node (node (lf 10403094675) (lf 100065759707190) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 8053653562) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426865737) (lf 138001057775648) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309887) (lf 882782497476739084) (lf 3309887) (lf 3309887))) (node (node (lf 1269787) (lf 819740902544556060) (lf 1269787) (lf 1269787)) (node (lf 105565935550638) (lf 116554944118856) (lf 105565935550638) (lf 105565935550638)) (node (lf 13208400242012121219110) (lf 138004682096688) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539307) (lf 693636810684973078) (lf 3539307) (lf 3539307))) (node (node (lf 10773132750418740527108) (lf 954857687056285740) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120437257) (lf 123153758814298) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147495) (lf 7231790284410349322248) (lf 8121147495) (lf 8121147495)) (node (lf 94566053412875) (lf 909811793030365210) (lf 94566053412875) (lf 94566053412875))))) (node (node (node (node (lf 548875) (lf 105562444922938) (lf 111055641034784) (lf 548875)) (node (lf 11208532105) (lf 7822239241346715402292) (lf 11208532105) (lf 11208532105)) (node (lf 1053955576194228362) (lf 128651317035110) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1941693) (lf 693629114103578632) (lf 1941693) (lf 1941693))) (node (node (lf 9887652997285959254020) (lf 128650914381835) (lf 111055641034800) (lf 9887652997285959254020)) (node (lf 16040583343) (lf 864791190858891318) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 134700107087892) (lf 14430150867) (lf 14430150867)) (node (lf 3211553) (lf 6051207673089068548108) (lf 3211553) (lf 3211553))) (node (node (lf 117108525670547) (lf 112160387399756) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524816023607) (lf 8053882938) (lf 66524816023607) (lf 66524816023607)) (node (lf 69825498701915) (lf 137999715713060) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375437) (lf 8781343814799604269076) (lf 3375437) (lf 3375437))) (node (node (lf 1279038238836817932) (lf 954848891365916700) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953551032) (lf 954875279644983372) (lf 12953551032) (lf 12953551032)) (node (lf 1941677) (lf 138001863196740) (lf 1941677) (lf 1941677)) (node (lf 3219847) (lf 882787995034877974) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 105562176946240) (lf 90165859450916) (lf 1597579)) (node (lf 58827831861283) (lf 8265006135112823734324) (lf 58827831861283) (lf 58827831861283)) (node (lf 121510062301381) (lf 134699301601288) (lf 121510062301381) (lf 121510062301381)) (node (lf 3187075) (lf 7231871349203642138632) (lf 3187075) (lf 3187075))) (node (node (lf 7527046286980775231620) (lf 85772108333084) (lf 882809985267433534) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 954863185017077814) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364884) (lf 134700241305622) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3244331) (lf 855760899175350284) (lf 3244331) (lf 3244331))) (node (node (lf 7822230220957683957892) (lf 123155503644762) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638576050203) (lf 8265060184905422045248) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018385) (lf 137999849930790) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359063) (lf 747678907909849108) (lf 3359063) (lf 3359063))) (node (node (lf 14966841503) (lf 7084369473998944649260) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 963886876946251860) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958097) (lf 134705073340486) (lf 1958097) (lf 1958097)) (node (lf 100065759813686) (lf 738675004505620506) (lf 100065759813686) (lf 100065759813686)))) (node (node (node (lf 9463472261) (lf 1008922873824018516) (lf 828753595599355942) (lf 9463472261)) (node (lf 26941055131661) (lf 954862083894837300) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 1130534357481406472) (lf 6375989319) (lf 6375989319)) (node (lf 3293449) (lf 855758701897170952) (lf 3293449) (lf 3293449))) (node (node (lf 7600842271574581133446) (lf 98966247866420) (lf 122052099637318) (lf 7600842271574581133446)) (node (lf 103915996881045) (lf 918839882200645690) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553951382) (lf 1130511268944838682) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3424567) (lf 7453250294686092181516) (lf 3424567) (lf 3424567))) (node (node (lf 7896026205551489900678) (lf 774704902646890524) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 69823350956091) (lf 1008911878103760960) (lf 69823350956091) (lf 69823350956091)) (node (lf 6778806339) (lf 1130525563669954602) (lf 6778806339) (lf 6778806339)) (node (lf 3391845) (lf 7453367392674450538516) (lf 3391845) (lf 3391845))) (node (node (lf 12013838499) (lf 864785694508711980) (lf 12013838499) (lf 12013838499)) (node (lf 12027664488512367419458) (lf 1008923970986836054) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 2023651) (lf 5460866824533992112136) (lf 2023651) (lf 2023651)) (node (lf 819740903416971292) (lf 828746998529589274) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 145140366778372) (lf 8053800971) (lf 828755793683021866) (lf 145140366778372)) (node (lf 1433647) (lf 864791188308705334) (lf 1433647) (lf 1433647)) (node (lf 1513262256791060552) (lf 137998105100300) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 3162391) (lf 5682263784414951669772) (lf 3162391) (lf 3162391))) (node (node (lf 12013723795) (lf 10201530426) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 112158642372666) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900407449987498056) (lf 16844898336) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178821) (lf 76971720097804) (lf 3178821) (lf 3178821))) (node (node (lf 10404224881745549475850) (lf 85767947239452) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 105015575691422) (lf 117654455763016) (lf 105015575691422) (lf 105015575691422)) (node (lf 58830516477995) (lf 1130514569493037112) (lf 58830516477995) (lf 58830516477995)) (node (lf 3309935) (lf 6272631657866327261206) (lf 3309935) (lf 3309935))) (node (node (lf 12148056227) (lf 8634040091381441675308) (lf 12148056227) (lf 12148056227)) (node (lf 12101460469257547055112) (lf 8456552538) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8523800663) (lf 5682272789415183171592) (lf 8523800663) (lf 8523800663)) (node (lf 819754097556504628) (lf 90165859352608) (lf 819754097556504628) (lf 819754097556504628))))) (node (node (node (node (lf 9518817198302440800260) (lf 123154631229498) (lf 114355115524128) (lf 9518817198302440800260)) (node (lf 1368201) (lf 819754095073476660) (lf 1368201) (lf 1368201)) (node (lf 44535388921925) (lf 1130480481410842632) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735135) (lf 74771488571400) (lf 8523735135) (lf 8523735135))) (node (node (lf 112709673787525) (lf 128652189614186) (lf 130849266401328) (lf 112709673787525)) (node (lf 167129056133164) (lf 954863182198407222) (lf 167129056133164) (lf 167129056133164)) (node (lf 14430134419) (lf 134700107235348) (lf 14430134419) (lf 14430134419)) (node (lf 3326241) (lf 675616915825278988) (lf 3326241) (lf 3326241))) (node (node (lf 117108525703317) (lf 116558433828948) (lf 117108525703317) (lf 117108525703317)) (node (lf 1405189058732695606) (lf 8456552506) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 12913153249393756520526) (lf 134701180977188) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3539277) (lf 855765297221861396) (lf 3539277) (lf 3539277))) (node (node (lf 103914386137229) (lf 1008892086491807772) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033746499) (lf 1008918473562914892) (lf 5033746499) (lf 5033746499)) (node (lf 61030076833871) (lf 1130517868833275972) (lf 61030076833871) (lf 61030076833871)) (node (lf 3473791) (lf 909809594007109654) (lf 3473791) (lf 3473791)))) (node (node (node (lf 7158066364012550996100) (lf 105561572507659) (lf 882795692824231972) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 864790092555223092) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854109071898132676) (lf 1130507969201946632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3252619) (lf 765686709349597192) (lf 3252619) (lf 3252619))) (node (node (lf 1302673) (lf 94568201125932) (lf 8781532989073698357310) (lf 1302673)) (node (lf 1482805) (lf 100064014581814) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 134700241453078) (lf 1761367) (lf 1761367)) (node (lf 3178801) (lf 7231862344203410636812) (lf 3178801) (lf 3178801))) (node (node (lf 152837887811602) (lf 123155503841376) (lf 152837887811602) (lf 152837887811602)) (node (lf 1414164371814563866) (lf 7896161332227578953792) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510338081) (lf 137999850078246) (lf 6510338081) (lf 6510338081)) (node (lf 3227993) (lf 765693305211404308) (lf 3227993) (lf 3227993))) (node (node (lf 158336117121052) (lf 864785690750566444) (lf 158336117121052) (lf 158336117121052)) (node (lf 117111747289221) (lf 1008922872817385556) (lf 117111747289221) (lf 117111747289221)) (node (lf 974931) (lf 134703731114058) (lf 974931) (lf 974931)) (node (lf 116558434197588) (lf 747682205236772890) (lf 116558434197588) (lf 116558434197588)))) (node (node (node (lf 10000375941) (lf 116557561659476) (lf 8191183122324250886182) (lf 10000375941)) (node (lf 1351104630041640972) (lf 963869284760207412) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966989007) (lf 1103466580496564236) (lf 14966989007) (lf 14966989007)) (node (lf 3244301) (lf 8191237149027105013768) (lf 3244301) (lf 3244301))) (node (node (lf 114358941221000) (lf 98966248079412) (lf 114358941221000) (lf 114358941221000)) (node (lf 9002857884217955877012) (lf 105559827677242) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 137999044771866) (lf 53332287348821) (lf 53332287348821)) (node (lf 3359035) (lf 76970511958028) (lf 3359035) (lf 3359035))) (node (node (lf 101715094462601) (lf 774704906270769180) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216705583) (lf 105561572819008) (lf 69823216705583) (lf 69823216705583)) (node (lf 15772442787) (lf 138001460478000) (lf 15772442787) (lf 15772442787)) (node (lf 3539301) (lf 936830091722801172) (lf 3539301) (lf 3539301))) (node (node (lf 15235080355) (lf 94566053642284) (lf 15235080355) (lf 15235080355)) (node (lf 12027736550504854511682) (lf 117655798054998) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2056371) (lf 630578717843881992) (lf 2056371) (lf 2056371)) (node (lf 963856091224653852) (lf 7231979445490303877146) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 10268844169) (lf 123154362843232) (lf 7231979454286396899370) (lf 10268844169)) (node (lf 7449485359) (lf 1008906378532044854) (lf 7449485359) (lf 7449485359)) (node (lf 15101206733) (lf 1130525561656688652) (lf 15101206733) (lf 15101206733)) (node (lf 3293463) (lf 6272559594774731063308) (lf 3293463) (lf 3293463))) (node (node (lf 7748434236364146507923) (lf 105563317551168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 117653784674362) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275530) (lf 138003608223776) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211591) (lf 675621312663830548) (lf 3211591) (lf 3211591))) (node (node (lf 711654513434574986) (lf 7896071240443822080028) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 35738356162593) (lf 8456454216) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407411962059) (lf 1130525564609478712) (lf 131407411962059) (lf 131407411962059)) (node (lf 3424627) (lf 747680006213517334) (lf 3424627) (lf 3424627))) (node (node (lf 99517413499013) (lf 94566053789740) (lf 99517413499013) (lf 99517413499013)) (node (lf 50032947060803) (lf 123153356193888) (lf 50032947060803) (lf 50032947060803)) (node (lf 16577642678) (lf 6789077433839769534472) (lf 16577642678) (lf 16577642678)) (node (lf 98965375615028) (lf 93464394285088) (lf 98965375615028) (lf 98965375615028))))) (node (node (node (node (lf 1335429) (lf 8456192011) (lf 747687702794911780) (lf 1335429)) (node (lf 1515657) (lf 864790088797077556) (lf 1515657) (lf 1515657)) (node (lf 1495239061920104516) (lf 1130485978969063432) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 14093884494345342271550) (lf 6272631650169745866760) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 95118293049477) (lf 774704908015599644) (lf 882806686732550200) (lf 95118293049477)) (node (lf 1466419) (lf 7822338321638029361206) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1130493676490096662) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162407) (lf 6789095450437302304780) (lf 3162407) (lf 3162407))) (node (node (lf 99516339626117) (lf 116558434074708) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526455) (lf 918839882200711232) (lf 12953526455) (lf 12953526455)) (node (lf 123710025162911) (lf 1130496976098770982) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260753) (lf 6789140490831622602772) (lf 3260753) (lf 3260753))) (node (node (lf 990895282651873420) (lf 85769960865820) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14161633475) (lf 112158642569292) (lf 14161633475) (lf 14161633475)) (node (lf 13503516619794991923246) (lf 1130525565414785092) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 117656804573195) (lf 765696601867157530) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 2483101701) (lf 9060679752) (lf 999889283538681892) (lf 2483101701)) (node (lf 783720904639398026) (lf 1008905279020531764) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 137997836664840) (lf 1695823) (lf 1695823)) (node (lf 3318163) (lf 74772696662024) (lf 3318163) (lf 3318163))) (node (node (lf 1433739) (lf 94568201568300) (lf 936853182003937342) (lf 1433739)) (node (lf 1387139475112869908) (lf 100064014663734) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 65427317907527) (lf 137999044313114) (lf 65427317907527) (lf 65427317907527)) (node (lf 3309873) (lf 738667310608580620) (lf 3309873) (lf 3309873))) (node (node (lf 118207768879251) (lf 128653061865574) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953559197) (lf 954868682575216704) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095056) (lf 1103483075184492586) (lf 123709958095056) (lf 123709958095056)) (node (lf 3473755) (lf 909808493555744788) (lf 3473755) (lf 3473755))) (node (node (lf 1335331) (lf 1053936877918699564) (lf 1335331) (lf 1335331)) (node (lf 116561454579844) (lf 116556286443604) (lf 116561454579844) (lf 116561454579844)) (node (lf 679987) (lf 134704133767248) (lf 679987) (lf 679987)) (node (lf 10201686106) (lf 6789167515727921758234) (lf 10201686106) (lf 10201686106)))) (node (node (node (lf 13221666949) (lf 1008923973335646294) (lf 882796791127900198) (lf 13221666949)) (node (lf 103915460059277) (lf 1008905281033994292) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040845519) (lf 1130493675819008012) (lf 16040845519) (lf 16040845519)) (node (lf 3211535) (lf 74772696842248) (lf 3211535) (lf 3211535))) (node (node (lf 1812127763) (lf 963870386016665654) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930775) (lf 105561572507706) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769431) (lf 137999715434528) (lf 66526963769431) (lf 66526963769431)) (node (lf 3506491) (lf 828739303156154380) (lf 3506491) (lf 3506491))) (node (node (lf 101165338640532) (lf 810733703289798684) (lf 101165338640532) (lf 101165338640532)) (node (lf 11732696719070832541742) (lf 112158239719496) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1603336999258325028) (lf 138002668585008) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359083) (lf 8781559987581718446100) (lf 3359083) (lf 3359083))) (node (node (lf 1351717) (lf 918828890439909420) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 117656200724566) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224480056518695862450) (lf 630578720528236552) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 85771236081692) (lf 882790195266093082) (lf 85771236081692) (lf 85771236081692)))) (node (node (node (lf 352267) (lf 123154363039840) (lf 7453367404769078444074) (lf 352267)) (node (lf 4228243495) (lf 100063611666486) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322190992) (lf 1130488178797658132) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3244315) (lf 7231790286609372577804) (lf 3244315) (lf 3244315))) (node (node (lf 46732801187861) (lf 105563317846080) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 117656200593466) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305045) (lf 1130496975964553252) (lf 15101305045) (lf 15101305045)) (node (lf 3342663) (lf 6125012668180596998164) (lf 3342663) (lf 3342663))) (node (node (lf 86871821664394) (lf 864776898415689756) (lf 86871821664394) (lf 86871821664394)) (node (lf 4362543153) (lf 8456536136) (lf 4362543153) (lf 4362543153)) (node (lf 9224444023324234498250) (lf 1130511271360757822) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3252619) (lf 765694405930991638) (lf 3252619) (lf 3252619))) (node (node (lf 1324087980348203042) (lf 94566053871660) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 99739700883462732043010058) (lf 1053965466160939104) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056427) (lf 675614716802023432) (lf 2056427) (lf 2056427)) (node (lf 864791193341919286) (lf 101159767834656) (lf 864791193341919286) (lf 864791193341919286)))))) (node (node (node (node (node (lf 548869) (lf 100064887242806) (lf 107756837699616) (lf 548869)) (node (lf 12282355879) (lf 1053936878858616876) (lf 12282355879) (lf 12282355879)) (node (lf 129206509461699) (lf 128651317035108) (lf 129206509461699) (lf 129206509461699)) (node (lf 2007261) (lf 693629112627183624) (lf 2007261) (lf 2007261))) (node (node (lf 1663115) (lf 8456536075) (lf 104459510726704) (lf 1663115)) (node (lf 16040452267) (lf 864791190053584950) (lf 16040452267) (lf 16040452267)) (node (lf 5839151171) (lf 137998641790996) (lf 5839151171) (lf 5839151171)) (node (lf 3490077) (lf 8191020978444014092300) (lf 3490077) (lf 3490077))) (node (node (lf 99516071190675) (lf 10201530440) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 8456454202) (lf 1515577) (lf 1515577)) (node (lf 14832738461) (lf 1103489671851704356) (lf 14832738461) (lf 14832738461)) (node (lf 3195211) (lf 693635711173345300) (lf 3195211) (lf 3195211))) (node (node (lf 18143888187405) (lf 85770363273244) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624304824) (lf 8456699976) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906726093) (lf 1130525565012131902) (lf 15906726093) (lf 15906726093)) (node (lf 3506553) (lf 7674674279463350894614) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1597575) (lf 1008911878976176192) (lf 765702102512386084) (lf 1597575)) (node (lf 58827026571307) (lf 7822284277342989189172) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912724082829) (lf 1130493675550572552) (lf 114912724082829) (lf 114912724082829)) (node (lf 991297) (lf 8781388844198808289288) (lf 991297) (lf 991297))) (node (node (lf 7526974222789667537028) (lf 85772108103708) (lf 909828285704781880) (lf 7526974222789667537028)) (node (lf 3959840787) (lf 8265096208204882935862) (lf 3959840787) (lf 3959840787)) (node (lf 117112149942421) (lf 1130504671606538262) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326247) (lf 738667307118886924) (lf 3326247) (lf 3326247))) (node (node (lf 7822122132367603810436) (lf 117657945555030) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622745) (lf 105561169920064) (lf 12416622745) (lf 12416622745)) (node (lf 1008928926440472734) (lf 1103489671985922086) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3473749) (lf 6789149498030877360148) (lf 3473749) (lf 3473749))) (node (node (lf 14966579355) (lf 810742498980167724) (lf 14966579355) (lf 14966579355)) (node (lf 46734412161093) (lf 8265105231896812109908) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943791) (lf 138002668585030) (lf 16040943791) (lf 16040943791)) (node (lf 94568201674796) (lf 84667093221402) (lf 94568201674796) (lf 94568201674796)))) (node (node (node (lf 2483200005) (lf 112159515197516) (lf 91265371078694) (lf 2483200005)) (node (lf 1053937981793255562) (lf 918833288486420532) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5302214727) (lf 137997836812296) (lf 5302214727) (lf 5302214727)) (node (lf 3211529) (lf 7231979435594699227144) (lf 3211529) (lf 3211529))) (node (node (lf 1433759) (lf 954862087250280500) (lf 999906875724726340) (lf 1433759)) (node (lf 99517816152213) (lf 1053942376819408950) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068439) (lf 1130504671874973722) (lf 135804653068439) (lf 135804653068439)) (node (lf 3506485) (lf 747674509863337996) (lf 3506485) (lf 3506485))) (node (node (lf 6715326495144419672198) (lf 10201579640) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564735) (lf 105561170067520) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 1130514568553513002) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 7231979442191768993812) (lf 3318163) (lf 3318163))) (node (node (lf 6644097059) (lf 7896071249239915102252) (lf 6644097059) (lf 6644097059)) (node (lf 56630151028807) (lf 1053959967663145046) (lf 56630151028807) (lf 56630151028807)) (node (lf 2007251) (lf 134706147213400) (lf 2007251) (lf 2007251)) (node (lf 10201686136) (lf 84668301312026) (lf 10201686136) (lf 10201686136)))) (node (node (node (lf 1122313) (lf 117657073287254) (lf 1071947978161831974) (lf 1122313)) (node (lf 1062952877763674252) (lf 1053941276905127988) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513254010252525640) (lf 1130507969470382092) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 3178773) (lf 999873890375893000) (lf 3178773) (lf 3178773))) (node (node (lf 12013707411) (lf 105563317338170) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 8456306746) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769417) (lf 138001460477984) (lf 66526963769417) (lf 66526963769417)) (node (lf 3350935) (lf 7453367388276404027404) (lf 3350935) (lf 3350935))) (node (node (lf 32437539397651) (lf 864776894657544220) (lf 32437539397651) (lf 32437539397651)) (node (lf 105565935550622) (lf 116556286296136) (lf 105565935550622) (lf 105565935550622)) (node (lf 13208400238163494748198) (lf 1130507972423172152) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3162479) (lf 693636811892932630) (lf 3162479) (lf 3162479))) (node (node (lf 10773348923200854310916) (lf 954857687458938924) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166948361) (lf 8053882970) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147479) (lf 666607516339306504) (lf 8121147479) (lf 8121147479)) (node (lf 94567329103916) (lf 999883785980543002) (lf 94567329103916) (lf 94567329103916))))) (node (node (node (node (lf 286739) (lf 116557292929082) (lf 114354578571296) (lf 286739)) (node (lf 1368229) (lf 7896026217641687826484) (lf 1368229) (lf 1368229)) (node (lf 1053954476615417994) (lf 8456700006) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1810621) (lf 7453178234893030866952) (lf 1810621) (lf 1810621))) (node (node (lf 9887797112474035109892) (lf 128652189565034) (lf 5906153520) (lf 9887797112474035109892)) (node (lf 1071961176664260774) (lf 8633941017687197483062) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916739) (lf 137998641971220) (lf 14295916739) (lf 14295916739)) (node (lf 3244321) (lf 6272568601973985820684) (lf 3244321) (lf 3244321))) (node (node (lf 117110136283283) (lf 112160387563596) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524816023605) (lf 8456536122) (lf 66524816023605) (lf 66524816023605)) (node (lf 69825498701911) (lf 1130514568150859812) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440973) (lf 738671705165398036) (lf 3440973) (lf 3440973))) (node (node (lf 86322065875085) (lf 963856090218020892) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 963882478899740748) (lf 1597507) (lf 1597507)) (node (lf 15906480301) (lf 1103492972534120516) (lf 15906480301) (lf 15906480301)) (node (lf 3416479) (lf 882787996242837526) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 105561169854475) (lf 7010591500505180471332) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 864790091213045812) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 137997836484616) (lf 114912724033677) (lf 114912724033677)) (node (lf 3195139) (lf 747672309632122888) (lf 3195139) (lf 3195139))) (node (node (lf 148439304617994) (lf 85772108349468) (lf 7453367415764194721854) (lf 148439304617994)) (node (lf 12282388643) (lf 963870383869182006) (lf 12282388643) (lf 12282388643)) (node (lf 1098995421161226388) (lf 137998776188950) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3309867) (lf 882782497342226444) (lf 3309867) (lf 3309867))) (node (node (lf 7822230220957885309060) (lf 128653061865562) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 32439015923739) (lf 918839883811356736) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690018337) (lf 1130514568285077542) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408215) (lf 8781397857995132813332) (lf 3408215) (lf 3408215))) (node (node (lf 999903581552459926) (lf 8633895976193365557292) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926090784102505085681668) (lf 116556286345300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941713) (lf 138003608223814) (lf 1941713) (lf 1941713)) (node (lf 10201686074) (lf 738675005982015514) (lf 10201686074) (lf 10201686074)))) (node (node (node (lf 10000343173) (lf 1008922874092453972) (lf 7453313359374526644262) (lf 10000343173)) (node (lf 24741897609229) (lf 954862085102796852) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 1103463281961631756) (lf 7449731143) (lf 7449731143)) (node (lf 3326217) (lf 882780298453483528) (lf 3326217) (lf 3326217))) (node (node (lf 9731940489) (lf 98966247882804) (lf 999913472794493008) (lf 9731940489)) (node (lf 9002857885867424759972) (lf 954868679756480570) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135254360342678) (lf 137999044624410) (lf 135254360342678) (lf 135254360342678)) (node (lf 3178809) (lf 765688908372852748) (lf 3178809) (lf 3178809))) (node (node (lf 7896026205551422750854) (lf 7895981168451274506268) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823350956087) (lf 105561170149440) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 1130534359763107882) (lf 7181492323) (lf 7181492323)) (node (lf 3424613) (lf 882786896731209748) (lf 3424613) (lf 3424613))) (node (node (lf 15235063971) (lf 864785694911365164) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106405347394) (lf 8634085150467459645526) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 2023635) (lf 5534653800828964536328) (lf 2023635) (lf 2023635)) (node (lf 85771235573788) (lf 7453313352777456877594) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 17717329929) (lf 9329115226) (lf 93463186374698) (lf 17717329929)) (node (lf 3288719403) (lf 918834384642457654) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 1130514566540247052) (lf 123709085573325) (lf 123709085573325)) (node (lf 3211543) (lf 666609712812425228) (lf 3211543) (lf 3211543))) (node (node (lf 14161207443) (lf 10201579578) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 116554944118842) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987481672) (lf 138002265882656) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3195205) (lf 909804096448970764) (lf 3195205) (lf 3195205))) (node (node (lf 10404368996933625331722) (lf 85769960505372) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1581121) (lf 117655797940296) (lf 1581121) (lf 1581121)) (node (lf 1630363545429098570) (lf 1103496270263746616) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3482023) (lf 738672805482364950) (lf 3482023) (lf 3482023))) (node (node (lf 12148121765) (lf 963864886311043116) (lf 12148121765) (lf 12148121765)) (node (lf 12101460473106039078920) (lf 128650914381914) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 8523800631) (lf 675614713043927048) (lf 8523800631) (lf 8523800631)) (node (lf 864790093830291508) (lf 828753594659684384) (lf 864790093830291508) (lf 864790093830291508))))) (node (node (node (node (lf 1106053) (lf 128652189450298) (lf 122052099637280) (lf 1106053)) (node (lf 12416491657) (lf 8633895980591412068404) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921869) (lf 1103463281693196296) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735103) (lf 936823494652723208) (lf 8523735103) (lf 8523735103))) (node (node (lf 95118293082253) (lf 9060728952) (lf 7231979461982978293816) (lf 95118293082253)) (node (lf 1369129474381430828) (lf 1008906378532159542) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 963886882651390098) (lf 1130534358286712852) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3178789) (lf 6051225687487578062860) (lf 3178789) (lf 3178789))) (node (node (lf 99516071190661) (lf 1008922874964869204) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719541) (lf 128650914381882) (lf 106115288719541) (lf 106115288719541)) (node (lf 12913288357932669026382) (lf 1130525563267301412) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3178833) (lf 882786895388737556) (lf 3178833) (lf 3178833))) (node (node (lf 846763051944411276) (lf 1008892086894460956) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13624713411) (lf 1008918474770874444) (lf 13624713411) (lf 13624713411)) (node (lf 69826438324303) (lf 134703328460868) (lf 69826438324303) (lf 69826438324303)) (node (lf 10201653259) (lf 936831191771381782) (lf 10201653259) (lf 10201653259)))) (node (node (node (lf 1089541) (lf 105562445430848) (lf 936838887815823396) (lf 1089541)) (node (lf 129204361732267) (lf 864790092957876276) (lf 129204361732267) (lf 129204361732267)) (node (lf 8707854109071898132620) (lf 1103489669972656136) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3260675) (lf 882780298319101960) (lf 3260675) (lf 3260675))) (node (node (lf 1433745) (lf 954857689203769388) (lf 936853181466984510) (lf 1433745)) (node (lf 31339638579237) (lf 1008906380142968886) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232775721031) (lf 1130525562327777302) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211569) (lf 738667309400621068) (lf 3211569) (lf 3211569))) (node (node (lf 152837888065559) (lf 123155503890528) (lf 152837888065559) (lf 152837888065559)) (node (lf 1414162721943142426) (lf 8265096213702441074752) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287299617) (lf 1130525563401519142) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277145) (lf 7453250299084138692628) (lf 3277145) (lf 3277145))) (node (node (lf 1297089473536073756) (lf 963864884029112364) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 116561924366530) (lf 1008922873220038740) (lf 116561924366530) (lf 116561924366530)) (node (lf 974899) (lf 138002265997386) (lf 974899) (lf 974899)) (node (lf 116558434230356) (lf 7453232287984164061210) (lf 116558434230356) (lf 116558434230356)))) (node (node (node (lf 11074117765) (lf 116557293273172) (lf 8781478932684030279718) (lf 11074117765)) (node (lf 1351106279510409228) (lf 98964100300852) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040730831) (lf 1130488178260787212) (lf 16040730831) (lf 16040730831)) (node (lf 3260685) (lf 8781532959386884407304) (lf 3260685) (lf 3260685))) (node (node (lf 1204243) (lf 100065759150134) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 105559961894970) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106603593) (lf 1130525562596212762) (lf 48934106603593) (lf 48934106603593)) (node (lf 3391803) (lf 76971719917580) (lf 3391803) (lf 3391803))) (node (node (lf 101715094446217) (lf 6715425576528734748700) (lf 101715094446217) (lf 101715094446217)) (node (lf 11732417495893935570990) (lf 1053947873974894656) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 128658095751330) (lf 134703328297008) (lf 128658095751330) (lf 128658095751330)) (node (lf 3359079) (lf 81369766608916) (lf 3359079) (lf 3359079))) (node (node (lf 12013887651) (lf 94566456295468) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 117656200708182) (lf 44535120453701) (lf 44535120453701)) (node (lf 1859795) (lf 6789032397843495747592) (lf 1859795) (lf 1859795)) (node (lf 85771235835932) (lf 7453340374375221149722) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 684626317392527492) (lf 123154362990688) (lf 855777392386883626) (lf 684626317392527492)) (node (lf 3154468903) (lf 100062269489206) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 1130534357749841932) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326231) (lf 666609713886167052) (lf 3326231) (lf 3326231))) (node (node (lf 1220629) (lf 105563317633088) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 1008923970718318650) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275482) (lf 138004682096672) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227975) (lf 675621313871790100) (lf 3227975) (lf 3227975))) (node (node (lf 711654513434574986) (lf 864776896402423836) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362592305) (lf 123153356161096) (lf 4362592305) (lf 4362592305)) (node (lf 131407411962027) (lf 1103512762938409016) (lf 131407411962027) (lf 131407411962027)) (node (lf 3473779) (lf 747680007421476886) (lf 3473779) (lf 3473779))) (node (node (lf 810742502000967812) (lf 94566456442924) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829979623499) (lf 123153758847072) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147449) (lf 7231799291609604079624) (lf 8121147449) (lf 8121147449)) (node (lf 98964502642699) (lf 4698013728) (lf 98964502642699) (lf 98964502642699))))) (node (node (node (node (lf 1597573) (lf 9329164346) (lf 747687704002871332) (lf 1597573)) (node (lf 101166211170440) (lf 98964100038708) (lf 101166211170440) (lf 101166211170440)) (node (lf 1495237412451287052) (lf 1130488177992351752) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1040505) (lf 738665108900970504) (lf 1040505) (lf 1040505))) (node (node (lf 112710479093893) (lf 810733705034629148) (lf 882806687940509752) (lf 112710479093893)) (node (lf 3691421747) (lf 8265060179407863906358) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522516036) (lf 1130494776001740822) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3211559) (lf 7010456379322219577356) (lf 3211559) (lf 3211559))) (node (node (lf 117108525670533) (lf 116558434123860) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719513) (lf 954868679756546112) (lf 106115288719513) (lf 106115288719513)) (node (lf 123160269340878) (lf 137999849750566) (lf 123160269340878) (lf 123160269340878)) (node (lf 3342673) (lf 7453223277486374420500) (lf 3342673) (lf 3342673))) (node (node (lf 8117414155484147122316) (lf 85770363519004) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235375299) (lf 112158239932492) (lf 15235375299) (lf 15235375299)) (node (lf 13503584176538449985582) (lf 1103512763743715396) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 123154362793995) (lf 84665616826394) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 4630585349) (lf 9329115208) (lf 6789167522324991524902) (lf 4630585349)) (node (lf 1053937981860438178) (lf 98964100153396) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 5436465227) (lf 1130514566271811592) (lf 5436465227) (lf 5436465227)) (node (lf 3350935) (lf 7231952413996934955016) (lf 3350935) (lf 3350935))) (node (node (lf 1695883) (lf 819754098428919860) (lf 936856480001867844) (lf 1695883)) (node (lf 1387137825643986964) (lf 1053942375477198902) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 1130493676758532122) (lf 52232641372183) (lf 52232641372183)) (node (lf 3375413) (lf 8191093036038052151308) (lf 3375413) (lf 3375413))) (node (node (lf 100615985504407) (lf 10201530470) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685058221) (lf 963875880085143616) (lf 12685058221) (lf 12685058221)) (node (lf 15101313244) (lf 1130504672948715562) (lf 15101313244) (lf 15101313244)) (node (lf 3490139) (lf 81369766428692) (lf 3490139) (lf 3490139))) (node (node (lf 2617548835) (lf 94566053527596) (lf 2617548835) (lf 2617548835)) (node (lf 954875284410613892) (lf 116556689096788) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1666396739890462770) (lf 138002668650576) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 123155503964256) (lf 765696603746287642) (lf 123155503964256) (lf 123155503964256)))) (node (node (node (lf 13221798021) (lf 1008923970718318603) (lf 882796792335859750) (lf 13221798021)) (node (lf 103915460010125) (lf 98964100382772) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071978771065200842) (lf 1130494775330652172) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 3244303) (lf 999873890375745544) (lf 3244303) (lf 3244303))) (node (node (lf 3422773267) (lf 100065759494198) (lf 3422773267) (lf 3422773267)) (node (lf 31339772698647) (lf 112155286896698) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882121) (lf 137999849668640) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522875) (lf 7231979437793722482700) (lf 3522875) (lf 3522875))) (node (node (lf 828746454143238280) (lf 7084369465202851627036) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115691372719) (lf 112158642372680) (lf 106115691372719) (lf 106115691372719)) (node (lf 195719848296484) (lf 16442392624) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391851) (lf 936830092259754004) (lf 3391851) (lf 3391851))) (node (node (lf 55528894275619) (lf 8265096202707324796972) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453641) (lf 117656200872022) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007253) (lf 8190984947447971807240) (lf 2007253) (lf 2007253)) (node (lf 85771236130844) (lf 909811792090808346) (lf 85771236130844) (lf 85771236130844)))) (node (node (node (lf 614411) (lf 123153758814219) (lf 101159767834672) (lf 614411)) (node (lf 7449468967) (lf 100064014319670) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 137998641659924) (lf 1728595) (lf 1728595)) (node (lf 3277083) (lf 666609715362562060) (lf 3277083) (lf 3277083))) (node (node (lf 10182836931262867980292) (lf 116558433779784) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925142) (lf 123151745499194) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305037) (lf 137999715532836) (lf 15101305037) (lf 15101305037)) (node (lf 3408201) (lf 6272586620770541846548) (lf 3408201) (lf 3408201))) (node (node (lf 1286173) (lf 864776898818342940) (lf 1286173) (lf 1286173)) (node (lf 4362477601) (lf 8053899336) (lf 4362477601) (lf 4362477601)) (node (lf 9224444023324234498218) (lf 138001460543550) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3375481) (lf 828744798566744086) (lf 3375481) (lf 3375481))) (node (node (lf 1324114368627269666) (lf 94566456524844) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 99740291179273090748661770) (lf 1053965466563592288) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056429) (lf 8191029983444245594120) (lf 2056429) (lf 2056429)) (node (lf 954863185889493046) (lf 101160975794208) (lf 954863185889493046) (lf 954863185889493046)))))))
set_option maxRecDepth 524288 in
private def p37436 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bca8b8c441015e196c32f862d0c6a1c5c37b84650a160f3233cc78d0cb908fe11f894f1a9e33dc8b880b5035a06a40d28dcb197233648a7915301ba01f42fe917f015e08941138b1902da2c0c33c850d0c5a462634581b4a2ff03748bf517199ee45c4301918902fe461c1c68cd906d202dc8a95189929e353c8b8918523120bcc69c827703860b6467b8d791aca0dec0fe81b30d3a1e2c345518f836602bc8c6d15b0d15462e0cd815100ed46268b891850c0617542e583010512452a8c3c08302f1454e8a98183010231da8c2c60323070e341b25171a2e235928bec69d007a45de316864500d145c64a78d4f047e092c68d824d18ee015c040826f22ee33dc8be817f014a02d48a6817905b20bb41758cd9197234e406e81c322e145f6137807d22fa06b40d481a51b9632e466c914f23030374057917f8cb6197432f862d0c6218d4345867b0ce206d40b7850b026945f6137836922f30dbc8bc517b834a0d9a8bbc23f129e353c05b80bd04da3594125824d1a3631dc02b80a502fe45dc1b2836f19ee45e60d986398d2218e435d8298a2ef253c6a7823f1aca092c68d82891a72070c13682d905da32e410b8c4d22eb07f434e862d0c8a45c48b9c00300d145c6099916f83fa45b6339876b0d45459e09989eb80d227a633689c98f1619124dbc68d06271e34334423f847e27dc4db83130c4627224dbc5d30b9606b40d48dcb136e32e2189c603062645924dbcdb109a612fc4f4431386de0c4a11fc94f1a9e01f42fe823f0fd62704504822b13d645b41b79167016e032c4db516d929e353c11f89cf0c4e282a8b5c7910ee127ae2e985cb035a06a46e58cb913d636c28b3c94f1a9e08fc1b7894f1a9e27042fe8a09045601f46b29167035a372c8a7915ea2cf180c8b2c36d22af0c741c649eb89a612fc4f8494f8bfa0cbe0429164847f0cbc1b7823f129e01f48ab80b7017a27aa8abc36d05da1ce28a3c1c304ee45a40fe49ed8c6a1dd632f80ae8e73180c1c64641884e1032197c23f129e0d941b482d905e609b41428d391aca353c0e181fd0d3a18b435a8623052508fe4a78cb9065e372c11f836901960a142948d4f096a190406b80dd228d08fe4a7836f047e0c4e05b80bd019609b41428d651a9e01f43ba423f86de0cbc6e58cb9129e1ce42fe85d50b960db416c831d1af20c04102823f1a9e27b466c80dd02660c4c1c791571b7643fe04390fe862719bc318862f0cda18b432880dd00fa0c4c01b80150382346c02d8057192e31dc0c2808c86270dbc336866f0c5a18c4367862f22d607dc18991671a36077c00a516b86de0ad4188516783ee0c4c0f18d1aa2af0e546d843138c3e0c4a4f6cd790c0617542e1808302fa006c06b80e5192e0b440fb81331a3619b415c862d0d9e0c42197ccb9129e180c2ea85c30a220cbc03f84f319b2020c0be9167003600bc06b80e51a9e325c320836f13da0db416c831d027235e4168866d03ee18b468d86970382436615c804703c927b604180b713d7032c13689b79aca1dd68ab8cf68c830d941b482d904da0a2409c8d390c2719d40e181fd09e318f4352432f8a1a1444284894f0e7218042fe85d30b9636ec043916709a6353c4f589b713da152c2b787610c821dd41978cd902fa00c420884530a810cbe278832f0c2643624a7c6030c0217f42e985cb016a02ec06481ad035206946e58cd919ee144428684f322a636ec20684d3129e27ac0ce84270a811d7e3c7875ea2d31a94057863d0cc5459e2fe9165850a090a8b0c08322c1458e0e181fca2c303ac0be515f8522457605786b522b71e2c32d515985221ad4316865b015e11046d8515785221ad435d862d0c72196c34880af229e372c292852b036e05fc8a9817919b14556318865d015d454e0bf81810306325c63b915180aa02928a7c44d1b61453605a80b706d9452e1c68368a2930bac6bc514799b20d9e041817c86cb0d9c0638364a28b17f414685a9226f03241b441d5a26e1b520e9c1d303aa1772891c33d2245450e03a8160a283050418046c18f1e1b0289ec5e1227944fe2f883c9098144f615482d0a277073c01a46cb8f221b2a89cc5df091a141408a84aca26f1e4435f513589061282899c7750b7d1c963c187248e7327fc30f89fc8c87190c39c84f4a26313dc199912f8e7e1d2436e512d8e4244ae3c88738a25311ec2a2472d8f221cb2893c6830d871e0c3615125805e00c42ab51238a0e02640ce5121867a184288fc2850479447626b911b8902127a88cc01b00620ee288bcee904a2422a88ac1cb04b208f2889c2c701ce0492888c5e106460ce4167510f81c60492886c29522171a74884c78b0d69441e05a80b90a49441619d8610a2071be4880c76b0ce5073e0e681cf0bb943fe22c8410a1fb1174066449781d2125a87dc4ff086d11a621f8468a1f3038c09350f789fe10ea87ac5fd163143ce1e684650de613463c58716899713442e784caa1e314ec30850eb987e13cc6254523810e0e5c875451f8a46032428f50ef88aa1492876c06101a601da875c42308a61022874c50706861842873c5070c2143960e8823ca1c71e043a6c78f0e9943862e985c70b1e437e27f8610a1bb176c2e781a3034a0bfa86dc3f709f543662a585be82ef03cc0bb50d7891e124401a50d583a20a0c10450d3890a13d2868c3c907d5) (ReplayFast.packedGroup 6 0x48148f98d1d1a8a30ac22791fd18c24824900520f830602bc047920b8cb61e2c32851fda41648144a591f31856351404091fd07be0f6c6a48d4301a210bc906c0590151482e902894b23e630ac6a2919523fa48261f08d4aa3e717f40428285048647cc8ca52058352180c9029207850a0da41b682ed071948164a581a922c208fc8c082750c0617fc68e91f501a6067c10d826319fa06fc0ff869d0c5a1ad48c58c612407094414a518b81020134052419f80c6180c300918b0c061804026804f033d480601c863d00da07fc32280130c5a1bcc1e7464188a619028ffc44b089e368a31fc6fd015e18fc332463d8d3a1a94316863d0c8a1bec8dc51fd929647cc11f918104ea34746a28c2b089e47d48fe80cb0c82351c1ca83cf0de61bec316863d0c8a1a94036800503fd47f60d49161234e47ee1b691f985b247de8b48200a3eb17fc2d851f3810206a42fe828504860db412d82ed043d47c6057865b0cbe18b431a86450dee46e68dc806ca3df1df437b515da2ba0a628f6c62d23d7196c05751e984b6090a8f3c6a50e8e1bea8f2c1bd048d478e0e181fea3c312dc6b051d188aa329c3208d5b239714a425a8d59235315841ca83d48c8302042fe8640a307180c2ea85cb0602460a8c0d1a9010208fc653894b1a3e09fc8c081a9034a328c662807b239546068d480811296347c11f91d123c234ec0e1827f2302329c13f9168a3c3180c1429156a3bf15841e751d18bfa01ec03e8cc51a760d9c14291cd805e091a8e5c0af0cbe18d435091b705be354c10c821d23c146de2fe81fd22c606f469d8285048d46a611f8ca71296347c13f919518c6253c03c8d3b015e070c13f865f0c6a1a848c0c1ff0ac235628bcc03900d1329e2278d58929708fc8c09179232a0a2430191df071a0d941b482d905e606b40d2894b23a2318a4a5c6030c02067413d807d239609344a58ca708a246dc8d4837b2399477e13d807d0512082c175821106ca0db41b781ad23be47848db8c5d236230528f0ccff236230ba8dbc07d049a46da8efc451234b113c6d75181a2f246544a78289047e31848c082eb234a0db28e2c0d701ba45ec66151819a7601e413a82890c060e34670836506d20bcc0d681a5194235348c08cc2929733d466b91c50306252a8e5cc5318ea315c22891caa3bb02bc32d865f0c5a18d4322867123b701a40018132a3b3023414891d78ca647563c686b6a3a7021c22980cca3a309ec03e82890c060e34671836506d20bcc0d681a51946358c662918188a2060c8c051cfa38602ba8e6ccbd239703748dfd1bf015d47263be8670a38f0dec8af4ca79936329c65b837b08a246da8e2ccf506f635d28d4c275194e331c06e81332352470e33891c18efa197a8dfc661237b44040995179841e45e28ddc2970d7b18f435e51b9800e0f3a8dbc27522bd469e03d807d198545e61448603234e45e28dac2b9062204cc36791b38f1619b28d3c6030bfe0a24040914904c608fc05a81ad035206948d2807d04f6469c64e8cbf19ba345c2289181190302040bf8181014a015464051a7847e0a240409149234a09ec03e81ad234e358c22891b1042a30ba8d8c03d235f01a48d6c0af22b7456c32251a7847e0a240409149234a07040d281a9035a180c2ff82630496084c301838d06ca0b6413d807d234e32f464d8cf501ba1144057865f0c6a33b433891ab897e04e28d3c27b00fa469c35a862d0cb61aa411891a906f6273c2cb80aea35335d422880aea34f09ec14a51a5834a06a40d686031a76330c6508d4d04ea01ec06e8451015e197c31a867104260e341b282d9026519fe3b5867ea2ab455435551998c0602d48a54d099a12309c1ed8d0ca29317f48d2423f8c0617fc2fe823f233202048a4809b0512098c8d2c1d1048d468e01e8068a337442c148409b9aca452468d8d39037e4664040823f0492180c2ff85fd04c60a14123802f22f6336403d9175050a17f48cc8081048e009404d843d229e03340d68dcaa2eb09c4057915f0cbe0dbc31a83650d420b640fe5149a33208fc124825b1a9e359403e826f22ea06b46e5914f015e197c31a86a1229234e48af916306de0b641b25149a2ea466411f825b1a9e01f46b2826f035a372c8a780af0cb618b435a8249052233dc6b2836f06f645241b251758c0645d4144917986da0da4175838ca2eb33dc8cc823f1aca086c626825b1a9e34e40e1917902fe461c66c805701360204053826f00fa09248ba836506de0a448ac86b51b8618b421784270c561aa46d08dbb045e00fc1c98167002927264e4869ca30b0a24180517999ee466c1448d3922f246146265179a33208fc12d8d4f23360a2469c8d6504de45d48bc8364a2eb466411f8d6504b6353c0e1826f04920b640fe91750d3a32e431682ed0d6a35e48d0c37b052146168cc823f04b6353c0e18d6504de092410b8d79230a0dec16c919f8522442c0fe519d8f161a728cdc60322af0db48ab8368a333465411f51978f1a19ea8cac6030bfe17f4133826b010a0a148c8409b847e180c2ff85fd016202dc04d8267232709ac8c8c1cb048d026e11f80b5016e0da46b2836f229a02e405882490c0617f404d80d1081a370c1c68dbb05d601fc69c827122b143ce209842b084e36c46d08dc308820e441eb91711b96116429285290a5612d4879517f8f16)) (q (ReplayFast.packedGroup 6 0x19a42fe873916af187c56247398bfa0c7430f8b568cd317542e585fd158e0bfc18e921316b10a9e1998335054e0a8c1508225062319a439c9157183e0c44936c21724d333141258cbe862332f4663926903523264099866d0f161b3c188837b198949a6930914b8c06452a39cc249199230d49348c6724d632a491d8c89026619b4339878b0ed6199c351926722c6011c692820d1a0919a639c8669199149ae0d191608cd3499412480690c8e1e34334926718ce49a61268d54a4cf020c91d8c8901fe05fc0bc817b016a006c052523b810648ea932c083007200ec6338c89247703940c7817a8e7301f493091570e720da406481a9035a326466b81330cda19cc3c5876b0c8a1984057844d0892110c91d8cd08e7317f439c9263863a0c8c50b5261851a08b28abc1a50c0608b41469156a4bf0a8c1a98332a4bb19a43c68646a4b7330c2b58cd0a1d743ac60f5243a486494292cc5fd0b51495e22b80cca4ab09bc1388d1ca4a711742925251845a180c1c69144a38b35346a291c52355493e1ca8014a49b113469642ed83520bb41b6524b819e462a924c0e522f5454605a80bb22a1491e923924918a2060462b5249830e060c63e524798fe32f40c28c5aa48b05a48be5243845a0a342fe8bd9248303242d4523d80c606a491e523f8bfa16a421e915ea47b0bb40a3517d854245f28ded1bd0cc21a8c057859b0405488e31389cea40f481c9118c60a47745e4614522d810a0a142fe922ca47317f42068c29082648de01c808ea383458c8e08200a46b02bc4a8c95122c548ce3be86a0a43b04cc650520784a2093467e51f38d1e460e3be8648a30315ac6974c27815e470c09c4293896a12fc2948d36845b0a4c4a592071a5e08fc8c0822d2306309c68e807d1a5a113c8f952018d6a0a62149c22d1296460c10c8292a2fb0aec0ea8332a21b1e4436a4c27810e17f41428247006610440648bd986d20c741b6493d8d7218d631a864900d10a4e10e9207047e460413a85ff0526343c686844f0ac216c46138d0d0c82148c62e8d0924010a4e11f9181240e09d44a581bf052630fc8f591ff1b4607fc31e862d87c236da149c1bf047e460414985ff0c5a15842d8846108a630a403c8251243918b68c081bf047e09d40ff869d0c5a194404391810bfa45f48fa864108a6148c60a840d187201e4128804508260242149c94b0b964604903893d06ca17541168301052608fc2fe910d17b2351c6978085050a090c1238369049206f40d681a51b723344228807b22e92f661b282d9047e09d45ec82851a3a3514227856104021da635086350ed216725ecc5fd010e174c2e58369019206b420884d30066091c5ec8d1ca21b17f46588ca1010e0a14123836900660324208493da40e08b44a585fd221a24f46588ca1010e48d249ed10d240e08b48c0894b047e17f49198087127a347491ac285048e00cc8c18411063a2afe064836c927b17f42ea85cb127a0c0491a82851a8a34fc2b082df157d24f62fe9231063a48d41428d450ac224f291ac5fd010e174c2e5836d019206b420884d30066091c5eccd451a9a158425f8bd8a46717f46a38d2f010a0a141218247049200bc0de918322f60c74668836d00f606b48ba84511b714436116894b0526460a614c5fd010e103463684271b4d0a4e03e823f230209d44a582931852113c6964293a302086403e823f04ea0a4c1258d0d089e4432912cb570c3e2d62903c23f244a481c225807f221a4602149c1c3052548c6194922b86420d92886c275015e196c32f862d0c6a1ad4350910d22c54896912823f089601fc8c082752456253c918821d185548c68d8821919f948ae91286030bfe48ac10c8262a45746540408249240e08fc225807f230217f4142922b048d48be10e8c22a45b090c1238249245706f48ba52298462489e35591d505294896116894b2305488e1258c5ca40f08b44a592072305488601d8068a40f08fc4a59181089601fc8f9c2751853087410c8c29236233ea116c6030352481c11651eb9a5e15846d1422d8352458411f918104ea252c2ff85fd234e47cc8f5822d1a5e021c2d8864108a6148c62f840d1a5209340228413052a487e8eb8090a4371e34329422d8352458411691eb23e6469c11f85610386460413a8da324360a4c90ec23f230216548ba521b847e15848c085ff049a27cc636521985b2458a90bccc10ac2333a8f5c23f23e615ac22581a922c2469c8c082750bfa47ac31686b50532485631192138c4e3042318c61f162d0a4e11886a90d5618b431886b50d3e458c16c836506de0a4a908c55b22d716fc8b5874aa3fb18545f851f3845a08fc4a58d1d238315846a2510d85b20d941b782989b2302bc32d862d0d6a0a520cfc19f23152b8e1188a018d3e26ee3c686aa92a34704350422d847e46042ff91f3045a02044a88249049616c40688641137615ac1148da31a1e2b8c02b821b015230fc21783db1b2126ee2fe89ba93e719042d849518bfe16c48f9822d129608fc8c0864104ea17f44a8856b1377303430f8c0a92a334bc88691e2845b47cc03e894b0352458411f918104ea180c30085fd232a06748fe9211049a27cc4dd8a0112a208b40b491751981484603e8c5f240b45a48f151fd8bfa10f42228451089e47fc6d38daf010e103423a8524a3e7252c11f918104ea) (q (ReplayFast.packedGroup 6 0x180c64d8ca904fa0e24934837524f2202c1a98834a4f349ac64d81a519520dd40d38cb724e6457293bc65b24031e2c9005275a2ee196a939c44d195d49b60d282e324ca01a432286470f161e3432d866d0ca649b41388d54a4e305fc0bd526d834a069c6c3926d1912036409a84bf1afd49be22480aea4db06940d38d87019202ec91d80e518ce05ec03c817f015e1124221844d24723602934cd5505c6328a933c63115b119e600a80af0cf218ba357c7470d5d46462fe8cff1a7602148c846f18efa1bc2931c0e324791bf637386fca417482c05744d1815e11ac268865aa4a3036c06c8cc124d6327a918cd3b065a3552914c085158d484e8f981b2a2b702340359157a30619528a4c0dd026544263128b7898af142c5fb4bcf80fa08ba5abc36701ca0682563c5fd158d1b5e3c786d695c706cc09991c90d1d19663a38658958f074414182468c771d1c31d4a1797fe3042470c0af11a3456c03547238cc602ba36accc924d632a22cdc78f0e45089615082bc84030a8419941798bfa0894921859b04021b546aa8ce702f2031c06481a71b0e23846a08247229200cc0e58d25082234141388d8100fe112446848e18bfa2384504c5a91b1123862288ac682f349ac36a8ce71aaa166c30186010bfa05f40bc802f006203940d088e11a82282450b8d89158e10f422584111b012b1e137807d015e471c32e8d670f1a1aac10982310386349250bcce7195218042e585fd0ba6496422b845d1b06361c2a08d7f09a614cc25f8bce941335546a0826f00fa166c2fe80cb08223604504828b1a4a070c9144a099aaa3504137807d1b120a3c22591c70426359a470c5fd1466091c12d80a3019609b41438d05081a36246c0807f089623468e391b11ace087461a482b848e350236ad26b0c061b54415859b0c0617542e585ff060a0bfc103914904160c7413189ca8dab166c30185d50b9617fc1b789cb0c620c1417f820722922382318c36f0bfa18c2100d2430bfa332410088d106de18c636a863121e91aa6354910905212346301924319920804415c3890fc717f44684201840233149218cc904e608942ea85cb0bfa0b641038cc105fa0c743f1828719b232f41ba882b22be113c66749cb8bfa26f4504834d13951f8e66191a703862b8c8b14201a48608943f1820119811f8e664859b0c0617f48a487e3142e26f4504834d13962a3e18e8384942f180c2ff89af841e098a3f1ccc51992180c2ff85fd0fc6098c1058cc7070a0dc4468c6d515b11f8e2fe88d113790806921860303f20e24100459b8c0617fc2fe80850102099c3f14201997a490c6608cc5199209cc11285fd06ea2b644158b590522457c1a986b9087a1df4350820124b2166c66c48e18416098a468ca0906a626ba36ac5fd0daa0d241a98b588dab17f4563834d151d18c61a78a7a844b08942fe863121e90c4623a85b0844b0c4411292508a27473c09b42e58ed60a9e33080ae844b0c449308249129e0b9415386d50f221afc2fe830717b248c40d281ad1986469c66b822524da307c4a288e1125e0c6428988d12362170e15082ba8623170c6aa82e50b8633249358ca9049228cc6a08225054e1b543c886bf04960934633923b1912036418882a105760c1c909837b19cd0b962e182a70daa1e4435f82a305ca2d5c16c8891049228cc6a0926b19520b7c50b8c56a22336042258d889467020c2fe8a3298af359c04182490bfa341415d8217186a355462b8c67049a35040e5824498af49949358ca92476322406c922124ba499a5abc2d9112234945ab820f1a092d5e16c8891010609242fe8c5706ce031c1218b5698af0b644488083049217f4017824516af350450bc24b1aa9225630f8a669123498439cc1a506d90b9615182d90b860a9c36c87830d9a1b543c886bf049217f4664894f24c20d941b68cc30352326439c85ef05ca0b7c66392310646331412582bb11a10b9666482d906ca180c44882e48e73180c93881dd0e722246183838c8e7317f466382bb064629a22e1c2490c0617f41a387390b860b641a98349112a22445ac8a1719860914121802f03a2031c660838505c60ca40a38c98942f17f444a824924d6285c519c245048600bc0638366942f328417182dd1a3a19a61098d3e8b871ce41a386030baa172c2fe8669069a170c50b926b22ad285e12485fd1986315c0428a168cd31ce41a382490bfa2254334926b1986315c50bc1bd0489170e2fe85c3063a48922e1c5fd16ae2b1a153c5d50b9617f415383470e720cdc15282a30542315c9358669069a170c909820b24c60c1454745c38baa172c2fe85c324c6444417f8a168b87180c2e185d50bfa28cc5478319059d315e12485ff0bfa330c04282450486007401981cb03a202dc065826d050e104465f8cc1198a3364668825103fa01fc2258c570d4a02a43a384130e120ffc1c98ccd085e16c239cc3470e7249bc939834d24d2086493486030baa172c2fe8385151e083c17e5273a4d20d1c30185fd0432331c662838506e22d62937c7390bfa0d4c1a48b5924e208641a3926ea4e317542fe8cbf222229a40f08c068e730d1c2fe873906a60d245ac8603071149be301838697ff18945ff4739a4d60d1c334834d0e71484e93586030baa172c2fe91568e7349ac30185d50b9617f439c915785fe0e145474739a4d6) (ReplayFast.packedGroup 6 0x1aec12182490522347a928c227198201ec1a580c7017617f40c181b314121a44196876b1a3a195c121824900720232504c0dd00f628240b646698c0619a41c492508cd3089c1718cc900f620ac09880b5017648dc9368d83250a00dc01c803f18ce35f405280a7049210ac9348d8104e210fc8af434b8262089c05a80bb06de0d2c16c83650cd20b8c664807b24a248dc415926d1b064a1401b8039007e319c6be80a7085649a46c08271087e4a468d6806ea50b089c66480dd026206bc300806b0c8a1e2c3368135096a151428f526da46e089c66480dd00f604c40d780c9017617f4942806b0c8a1e2c315866d002a04d41c784b50822147c6c0852b24d94a1605a80bb006e00e401f8c67250a35f2936c227199201ec03586450c921e2c3be862b0d1e00540da8393252235f2415c0c7017617f40de81c3105548de9368d83246e35f41f38d84a4db0fa46c25237844e332406e807b019202d493681350cda1e2c328868b252206d4295847d082610bc91b8c66a52302d405d8181030632246338055250b10bc0535251844e0b641b282e3199203740bf9251036a1a3c3be8671026a49b66c284bb1afd49463018601044e067416c836505c6332406e8131035e14ac28f84b5026a19b43c5864500de361429580c9016a14dc6c183e708fa10bc6be4a098cfa19ec3be878d0ce21a3409a81b512e312d4295851e8cd30dbc1a582d906ca089c30186011982349403d80dd06920d3c477866902fe066c0b681150cfa19ec5798d350efa1e34338868d026a13540da4669844e330405a80bb0c0225c40c081830362320c62f8b0b00aa029c69a8545085e34a41f38ae68697089c1a58669198201ec8a4866d0ce61e2c3b586450cc228240579251234633ea928c0b5017601a401b803918be029468f825b24a928269268d37035a4944692480b84e2476a1a5c34b0cd319a48a4866d0f16191406391db00d209c413b803d232119a611391db0c6309c4662434b8c061804113819d02fe04c406480bb0bfa330403d80dd229219b433986710f161dac3be86450cc219f40b6816f069634bc2068641085634b46988d2907be0d6e01f806a869701ec2ea85cb09e634dc0d683051a4a18c41a583f9015d089e06480c7017617f40d281a710160d6c33482271a4a34dc66f92911a3a28cc1238249005e00cc0bd841102fe34bc03f8a0924a30dd468f4a09a51606cc571869124a21dac64186572476023462f422786b6069c9359229250a217c8bb822690bf18042e585d300fa01e403f8ce118c2351c6a28641097e134c2a08d490a66217a113d2290cd20d6c0d282271a82477491480c9018e17f414085a91a9d089e334835b034a089c0019265026609e48e742278cd20d6c05d822702f6035c8b3465384f209bc6aa422782fe069406480c70bfa089c32980af04f209ec50446538cd20d6c32d865f0f161df4345867102660364329926d0c5206d2329cc5b247631fa113c17f02ca05e43298227235d194e942866906b6069404686550ca61df43c686710cba04dc05784bf04f235fa942d2290cd20d6c0d381a51b0e33d46a6807d04f24a14057865b0cbe1e2c3be868b0ce249b41ba8d62a50b48a40d38d4d00fa032405d85fd252636e42088daf00620e5c220817b1b3a37040bf803f07b6190463a915b049a358a334c35b1016069c0d280c9018e030405d85fd05b219a469b8d8724520b746a68d7500fa09e41058d1723624a4c9428db8a527032406385fd089616a46e546699016069406480c7017617f43348d2519be49349488d1d1466091c1248033082234bc03f8d1f06ea09cc8af529190164a2c92681a51a4a01f413c91aea51700e401d8c5f2476320a334c66922ef1144938914e8cd34a2c01e866922ee1bca947c2811a9d4a2e33486f70efa197c0d29291060e082c947928aa52319a437b877d0cbe48a41ad81a5251a083c947c07d1a0a09e4057528d9a820b7469f528986ea0a62684cd8105ba35b2334c35b251219a410780c90176019c2fe8d0f082234341c78397097e34241e6528ba45234fc1058cfc8cd30d6c0d282d925124a2c16e9229250e19a2945c0c9018e030405d85fd250a3602943c07d250d4a26914835b02ca05e40d2807f251215ac6a082dd050234fc10591b119f94a2616c92890192031c06085fd041216a40e48d1aa51301fc91481a50192031c2fe85a91b12353c943c27923610d6e405816502f249ac64f922919420d6c16c9287196215ac9388cb8a50f032406380c1017617f4942c41100660822941c3db079d0d6e93581a7196e49cc0d28ca91016327c9148ca104f2326c03e80af0cc21dac37192711972186c1ad928186ea328a93cc53308d549c606480c724b1479606380bb0bfa458c0fe91e51941202e93581a524e232a413e8c9b101617542e581f9060a180c1c48ca306ea1fec93c5271901649c493fc27d23b549f606380bb0bfa458c0fe91e519c1476e8ed87470d4a07f4007800522cd476e326867523b549ee228914ea4e3202c93581a50baa172c0fc8305034e02ec9328ce71b0e01a432286490c961e2c3be876b0cda1a3c93d8133026e2ad406b850f24e129ce55a834d14e549ee3488673017604cc09b80d70a1649c60bd817f036949b605d81330366035c938480ba4da202a8c6c0af231a06e2405c1a524d6)))) (q (q (ReplayFast.packedGroup 6 0x4a666a68c611a9213cc3208d46a52f36c46768c5d088a060c61446658cca02ba640c32d0bfa3202947ccb709e632c2941d1511a8209ec6c452818826103293fc3df00d5496e2098464a46f00dc03651ff8ba614242e584d3160e2bf427991e5897e32c28efc17924b633628adcc6f18ee13cc8a9c56b0801454613c928e99fb02bc654c65b0f1619144d7c03f07b601b2268c53309a1089e8c1871a835f06bc4d782271aaa49c44a54227935e089c65392711ac925a60c18968990315ac30b8b18941309e41968011002605cc1fd8234844f089c0d79229234e26bc69d8279015e19843b586e30cbe1df43388227135e33140d792291a760cb430185ff24e235946718c811ac606ac65180dd0266282416e817f0302060c6a98c8718c6082c1319150990348a469d8279065a186c1ac83730426354a4d7d271135e06bc4a58ce7195206bc914894b229e26bc11391a70c0617f467b8c83015e197c65e8ce107121df41968add15b21bdc2b58c8099d7092c1484ca9835e26bc4a5837719cd320664180c9017617f42c98cef082233b41c78397079e0f6c67549cb897e309a4d7c1af2452180c2ff915324e2252c1c4914f135e272a62ed1ff1b62111c6dd49cb844e06bc91491a70c06180464091df18ba06ac0448039033a33f412689cb199232a491b818322b5272e1ba89b51396457c4e7859719b133f63018601044e02240ce81ab035e48a46618d411942060c1ba80dd14122b8c1a9897e990300f403486490efa1ae414a92890496350262ec1af2452089c05a91df0356479464e8d05197e31746408cfd065a28228f2c20f035d477e1078d16a34b19046c05177800a01b24dac375065a26d28a9d177044e06bc91491a724e2252c8a780af19e2196c3c586b525120a641bd820b1acd453e32982731a8133c60578d910cb61e2c35a92891a82092c6824c6da34e4814661482b815e0dd493b41af8192031c2fe85a9035d0d5e2268d7e835f06bc0d483570dc31b8413f82811a491b8669c827d1b110d5e0d781a906ae089c06380bb0bfa1b8469c8cd919ee36246e5914f00f602bc32d878b0c8a20ac6a782470396468c68d482b844e336403d914f015e19743c686ab0cf6032405a80bb0bfa0cb40e1822f0492454c0b681710022000c2798dbb081a10446d88413072e483c6d08c7707b619048b88dc28dc306bc0d48357044e1b8469b8d8719ae20ac6a6832d234a20ac6a681c3044e335c03d80c9017617f4057865d0cbe1e343be86ab0dee08d42b58db9082236bc1c783970ac24a0c6ce482b844e335c03d80c9018e02ec2fe8247006606f42088db9089647f42b08dae8dc306bc0d4860308a20e243708cf100f602bc32f877d0dee31b44158cdf1a4a34bc68f861b23c920ae8ef860303520e2406380bb0bfa06f40df882b048e464430d8ce11a8e47961ba84f31691477e228807b015e197c3be86a10cb61e2c35a860303520e240fe82d924fe186c8ef91e519de13cc539527f818e02ec2fe8d411aaa090c939c2490529477e30d91e506ea477c53951e580f611445a4927f23bf13cc6ad4cf18c0606bc0d4838908a2089c6608cc9197a331430d8375106a49fa370c1af03521144113807d0dc233046648cbd198a0dd493f4c6d8192031c05d85fd082200cc1c78397048e350c68e91df1a891b86228807b015e19843b586e30cbe1df435086f70cb61e2c32881af0352032405d85fd0dc210342088413071e33c41cb84610c824794939926d18da060c91c527380f634a462f803f0306023a936c56123c5479666f8ced19d6477e2b0928299e302ec06485fd035e06a4228807b015e19843b586e30dc210441c7865f0efa1bdc8f28cdf19e233b41ef91dea3cb0d5c0d786010a8217f405d80c90352114403d80af0cc21dac37186e1081a104c32d878b0e2e19448f2861b065a0d6458a8b0b036214cc91c85611a6147966c18d7f0a660f7c23246e18bfa1b8492891e51b01494630d832d06f20d62370c5fd19ce33bc196856b09e62c0a0d7c357035e089c64c8c9f196e01ec370927324e232e413f91fd0ac232ba8fed16903fd4796279856b23f9165637d87470d4a07fa1abc1af035606b46548c9b250206bc0d58c9f0dc206b4654827d0baa172c182835703fe328c1138c9900f632a430183890fc649c465c859524fd1b8606380bb0bfa06f40e1824719410d5e0d781ab035a32a41138c99193e0d5c13e869d0f161ad414c926886af09f406380bb0bfa479434e86a10f161df435a86e106ae0cb4650824304920a446514c83889e33b20d7c1af1906494493681af19cd49fe13f915ca4db06bc06480c70bfa1e3c2d48cf68f1f164411647738f1e1dcc2df5251844e494465e46598cb21a92928c2e304fa4524339876b0d4649f2641c1af19bd29ce539835186920d3c583434b950e2d241a98ad0835f06bc06480c70bfa16a411641af86a206bc4058d5506a249fc0d7c3510262089c0d7834b1982349406e914924a22b8c3388c5f02fe06043be8c830dc245449368d1d252b09e4334c32d06ad0d460988227035e0d2c3348cc11a4a494462f835102fe0604641915124da089c6608d251a3a0cb4301838925272b74942c61f15b549b6124825b1a3e33ec139893d807a24f41484351844e33041a580c7017617f40d98a090d220d44196876b1a3a) (ReplayFast.packedGroup 6 0x32a62fe8087048e00cc20889ed88a647d211fc23f1b111686049802124f601ec6a78d1d1a8209fc65489ed0b4132a60108d4f1a3a09fc6a2816b010e17f4065840d0822104c1c78397254a45da2d0c6a104fe06bc1b682d92381024e0b58087004249ec03d85fd1952032c1368411072e024c9148d4519fa350a049c16b010e17f465480cb082200cc13685a1048a092401085cb0bfa05ac0438411072e103493d807b0ba602bc32d878b0c8a451c30d91f508c2190404984751616142c2648afc812701ec057865b0f1619442fe8087081a104c0b480932472317c2b09250a28f36c44d78da08b4300842d08d4e995305ac010927b00f6451c9148d4522a202bc8fa85231952350a8a3c021068e1b842fe816b010e49ec03d85ff015e196c3c58651228e168412380332567104422985b08cc700e404845a18c36008493d807b068e1b8405786630e8e1db46a28d1d0ac216828a3c08700f606bc2fe8d4f0486091c12480330396103c68d841321e600f40488c7682d713cc8a392b5004213cc6dd92b31a8e451c136927b00f602bc27986610ed61b8c0b552b3804249ec03d914704da13cc05e8ac71b760a146c0861b23d6494605786630e8e1db42d05147804213cc6dd92511a8e09ec93d807b015e00842798dbb24a2351c13d81af0cbe1df433886a12566451c6c052b38cc21dac37192b31b75494601084f31b7649ec03d9250a56b49846c0437786ee356a90cd21906d94ace13d816aa4a317f40428ac7048e34bc0de827f23d647f28a3c36d05b2458c69782f322924a3a0b5d25119dd008603d81af0bfa00840b59147010e116c95484111b5e35341cb8d9d007e0f6c9598dc10c8231d4176826d0516358c69b824d038608bc03691830d590bb6043845b0bfa0bb2959c07b0882496413688e0a28f16b40b58db900f6370421f914704da0a346b191751b0d451e8a39258a55f10fc1ca92ad87be0f3a8a3c16b1b72370405f80b91b5e4abc6c39147255a3532958d1632403480434e52ad87be05ac6dc802100f64ab41378d62a55b10fc9565147835e0db416c8ac7228e34da957c16b1b5e0f7c05c80bf087e008403d92a71a9a09e4956c0af0cb619743c5878d0e2e1aac233841307ee105420b82331b3a31d4906c24924194a9e2fe8ac7048e34dc0e5827d11a2345a0b5c5ad02d54a8e22689ed0dee1a841e783db23c634a28bbc07b253235146a18039089a4a9a0b5c16b051a09b406580bd09e617f48bb8d7f1b02360c206841108260e3c952517782d609b406580bd09e601ec2fe9177081a1044209838f072e4a8c6d38d95089a33f2953c3db11c14a8e03d8443254a02bc6c6865b07ca493e3c5871708cd47fe1ed91f0a2ef36cc6ad844322eb02bc32d878b0d6a0dde1bb829882d717f4955816a95ef17f48bb416ba4b200840b5917509e601ec30085cb0ba6116c6d192b109a64a3c8ff84bf0a1a150457b517589e617f42d4807b0bfa02fc21e845b1b0245d46a3416b8b5a05aa8bbc08705db104401382ec98df31bc1339171849a26d2176c5fd010e4abc206416b804205ac13c92b30bfa16a403d84f31b66110c057865d0f1a1aac33d865b0f161c5c32280bf0172368c1ef9177045e0bb40b68357800601aa176c17f0c0217fc12482ed014a02ac02c843485db36cc22186010bfe10dc637808b15da1434232416b89e601ec0b592a9254635120b5cdb308864a846d1402182d205ac17683570042030c146924f1b0d008665b81af0042361c1b6836905b20dbc5718cf4804317f4196924f1a9a0094010824686af05a403d92a722e2118495a826d051a0a1c8d28d4106ae355401c824d241602328b8d2a700f618042ff85fd255a021c22d840d0822104c1c783970876022495a826d051a46948b88d7ea56b4ab4959c45b24b14ab695384f305da05ac0b481af251e3604146836d06d20b641b78ae319dd466613791dc85db05ac0d785fd00c64ab49278d87051a0bb41b682f31a6e4664955c4570b5146660d7828d06da0b648a391991b71451e6e0807b087e4aac8a38d4ca557370421f807b245a358a927c07b035e180c2ff85fd065a35340428ac7050e090c95482471a6e36e40de81cb04fa345c01e924f1b82115c955524f887e02bc32e878d0c5e493c6d752ad8b5a018c95392b31afe0a340d782ed09e601ec95692b12333021c22d9198a56336cc22192b0a55b4acc95384f3255a351422192a91b654ace2d684f3254e1134956807b0c0217fc2fe92b1010e116c206841108260e3c1cb843b01124acc136828d254a4692959c5fd00f613cc22692b108b616a2958c1af1b020a341b682d905e6451c69752af88f20332956c063035e4ab4043845b2552350414682ed2333466406652ad80f617f46a38d81010a0a148bacac70486091c6978249037a45d46ad52a789e60cb49538d452552368a955c0cd01a209aa954c0850bfa0a1c123803308b61042953c32d254716b422684f300f618042ff85fd2542021c22d840d0822104c019838f072e10ec04492a3254a4a641438246a54b01ec8b8c3df22e14a8e2fe826d04e6091c69d52a18bfa351c6d98085158e0a1c12383df1a5e072c13e8d0f11a302bc01e88d0a53f372c25f8cb8a53b174c2e584d31a8232846a68d4f097e186c5e5529b98ee19046e151a59b0e360c63384f32349)) (q (ReplayFast.packedGroup 6 0xc401381af0a4a103423a827900f606bc6988d95038600fc1ed806d0c8a1e2c315869d002a458c06d80dd05b20b6c6498cb3028e054c6b84969810e17f4010845908220e5c0d7840d00f6059430186011b4243cc94d83db19ee06744b44d99804206bc11984590a4a14ac29484b5010e17f42088397071e103420982ed04f201ec057865b0cbe1e2c3be86510e2e1bdc6cc8d8d007e35646e48c29049a02426e4c3e508c936661e683e107b63662119c2331b92368c17682331b920cb41fc83470c0617f46ac8ced071247a61ba8ad89b93111c220923518b928260378971a3e606e2119c2ed046625c46408da292e308cc01089711b6236fc5048da29b7f17f49404aed81ba04d2504c021035e25c4292852b05da09e403d80af0cbe1df4350865d0f1a1aac32d878b0e2e0cb41a386031a5a070c11a83f708d2369c23a838915da2b341a79162812701ec049497188ba36c2119c2ed065a08cc640862d0c2e2b9a1bbd1eb240908ce01085fd06ee08cc6dd845d250108ce176827900f602bc32f877d0dee19743c686ab0cf600840d78a090466032c14592090a510dde176827900f602bc32d878b0d6a0ddc176827900f602bc32f877d0dee19743c686ab0cf6196c3c58717065a08841a38021035e28248f48d291b9214a414784b5079a0f842d68dbe84670bb413c807b015e197c3be86f70cba1e34355867b0cb61e2c38b8645065a00840d785fd141237241ef8971079a104c1fb8417096a48dc40b82330a52092405c845d015231da904c4b525420f328f4c1af07be25c41e683f7096a08d429481c308ba34e26e4c1af0bfa34a429484b5079a0f842d48dc89a53115422e8dc292e30f7c1e6897108c90bb6010807b0bfa47a40438459081a10442098033072e0bb44b992a9048a09246948db11ab23634222803f1852487c95c4d29889e11046d0929b228e00fc8ab809092e7021c2fe845908220e5c1a381650c0618046a28d4308820f6c6a4864118c206746708389030634ec1ba897285db06bc22c8529096a021c2fe8411072e0e3c1a382ed158e4aa437080af0cb6197c3c5877d0c8a1bdc8a38d0d079a0f541ed85611a510bb60d784590a4a14ac04385fd08220e5c1c7840d082635146a1920907b61bcc37b878b0efa1c5c32f8465015e352413682ed22a147a60108d8918ba47a4140802100f602bc32d865f0f161df438b86f7255a48a46a38d4524520e5490484551a920f7c2358971079948260d78529096a48241e652ada3d2008495692b700f60a040578d0d810a196c3c586b50c8a17f46ac92b9049209140e591a31a194ae6140829106ea33b295bc28100f602bc32f877d0d42196c3c58645256e34bc8f581ff000a01a295bc07b015e197c3be86f7035e0e5495b92bb019614a425a92b907994aee042865b0f1619142fe8247039633ec01e806d25730f8469a52b7872a0214057865f0efa1bdc0d785fd0ac20f5425a8529256b032c12381bd23f94ab6140807b015e197c3be86f71a8e34746a281af072a15841ea92af096a3524952c4550a5147a60108d891b7631746a78085158e0d1c370807b015e196c32f878b0efa191437b91e91b614a8e25a8c26a3d30e548f492a187c237228f4c085035e17f41e6806d096a00e401e852918ee346c06591e89b1317f422e8d8925030a2c2d44d89a3fe49446c4525b85c6476a928d2391b4610fc2d68da6a473111c22092358b5a36ca8ffc27304fa347a6c4c45d00f617f4057865f0efa1bdc6c491a51a8947c62fe91a5850e16a26c4c1af08ba14a425a85fd06b20e541e683e10b520a1c6a543598b5a4a82049c0dd05c6309a010c02101260d648ba8d88a2ef15848fe517580f6372c13d85fd1b5e113c04380af0cb61e2c3288d6319523704320845315f231d26cec00700d5362601080931b960d646d7844f010e01ec6a68ac71a6e09fc2b08d8923e236ba6c4cdaf07b60f7c6ce85231b812c462b08b1086b3024c6dc83591b0e008411645a186da0d7616c923486b3024c0108dcb089601ec6b1816b850245d2049c093004205ac2d08359047e09ec043927b00f617f4057865b0cbe1e2c3be86510e2e1bdc4a58d551afe0d746c18d8923492be61268af89af30f7c04385fd1af11666057865b0f161c5c32f877d0dee0d7604385fd07be11ac233850b08260f341c7840e86b301ec1968279044249ec05785990cc2186c3b586e319520d741ac91770c82180c2ff82671382083c1098b1b240e0c346a951779aba0dc41098d709af34ab41e9838f0a16496c2074599a4f609e405786610ed61b8c32f877d0dee196c3c587170ca236c46b291770b320d641b882131af145de04385fd2536370c6c4c24d08a62be694086628b4300840b580930b42362411f80870bfa032c2088397071e09b493d807b015e196c3c5864515f24a8c2b089af1a5136261108347051d32a62ff8afd88c216c257cc22d1afd1686010816b0bfe06bc2d8845315ed16661ef80870bfa144428683cd08ca0e3c209840e812717f4010927b00f606bc2e585d3012608fc2d092291a8a3504144836d06d20b64179836f1942134c67080dd097e2b8c613816915f2166457e45a18042024c11f816b010e49ec03d85fd0b4232a4065826d050a10446bf8d25072e15848ff8d7c995316840108ca902d533f613a827f1a3d) (q (ReplayFast.packedGroup 6 0x1df4350865b0f161ad411585fd046602146c88299049229cc12282d9037a07f2119cd4f23821584580835317d9038611985ad0ca608ac06f80210c0617542e58d311b06070c19680e10496344c10c82fd070a29cc56842338b5a08ac06f85fd1a6235246c1827d010a0a1c1238243037a0924070422b845608b4115834701be35742c88d94845735646aa807b0536359414080af0cbe1df437b80df004208cc914822a846735946ae823308aa0f4a14dc0df0b5a3572115cd3b05360f846b040df81be10f422084451b622bdc2228441087e36c469a843d004217f46bf8da3010e10449548973072e0cb46c683e515c1037e23085ff01be16c2070c07b015e197c3be86a10042457c1a881fc81bf08ac03d81af01be0a341b682d91ab2038491482f3195e46646a240e19ab206bc146836d05b201ec6968271245a02bc4a88d4481bf08ac01080df245236fc22e923481bf08ac6bf822b1ab21644010807b0bfa09cc057865d0f1a19ec1ab832d16062c1c0b980e101be2c042a785eb0a63158c3b9875886af08ac6ac835723e235121abc02100f617f405f80cb1a5a35fc13e80af0cb6197c3c5877d0d6a1a846c88299049229cc12182d922c63512115c4610bfe08ac2d842339aaa347c6b28d630c3615845f6422b845617f4904822b1b7e0f7c03d82330ca64a4214dc07b0ca602bc32e878d0cf6196c3c58645044200849188356846708cc14d91ff04e2349214dc23304560f7c2fe91a500f602bc32f877d0d4219743c6867b0cb61e2c35a8645004234746a0806d000600140b981fd06920a62119cd551a764aa46c485311ac508ae23085ff0b62116c22e829b2452032c1ef8021035e172c2fe85d304660da41b6836f05b20bcc26986f30c9209bc4688bc704562bd2324c3df00f602bc32f877d0dee19c494b88d10c92477465b46498c924792468cd63097e328a379cd4d1a8e32841ca91c5097e19dc37e83cc8467116c22e80b9017e0f7c010807b0466194c057865b0cba1e2c3c686450e2e19ec91b846b08ce104c3798db91b0e105c1968c7502e205fc05346f387be14b46d58d848467116c22e829b24520f7c03d8d411a9a08cc69d429b88c217fc14d85b081371b8467e809a85371174065807b035e23441b682d9053634dc6b18271015e25448ae429b853608843798cfba4aa09dc68f46f3853606bc06588d106da0b641b4836f08b601ec057865f0efa1a846d7864922c634ba324c07b015e197c3be86f70cba1e34383865b0f161c5c1ef8021072a10041e684b5247e08a4235852b25010a6e06581af11a20da41b7845b017e0f7c03d85fd1afa091c12181cb04924574379827119f600f403686490efa1ae414d46f38196356c8c88395007a01b4322878b0de647841e6515d8bfa032c05f81af06d20dbc6be8243049202bc32f877d0d42457c6d7c1af01960db416c80bf236e347a6becd3b1a3a09c48ae48d188ba032c05f83df004201ec4688d87254e35341968ae091a3032c05f83df00f617f46be8daf048e072c2988d251aaa341413888d08a630f7c03d91ff015e196c3c587170a6211aa6bec45b017202fc1ef807b0ca602bc32d878b0e2e11ac2338dab082636046aa8417082a3644633920d1af936be22d807b1a763504119c273015e08cc25b8d4a88db11b46a292b71afe36bc95cc32d0c362c1a95bcdb1255b115c6d352a188ba115c6e0529b899e14a28bac02100f6372c6a691751b72454e1ca9152a52f0f340088395027232c2940cb0715fe143c57a52359afe351491a8dae9b570084119832d0a1e2c1a4c1c27722c5146621e802102ca180c3008c5d1b4e1904291819d1b1a4a5c6d583e713050d661ac8518a46b0cb430c8b06a43f1e343834d9d8a8a1492206c087081934d62218dae86af0d5c0b9478f815e196c3c5864500da00148fe45198c3614621acc4b71a6908ce32e865f0f1a1df433d86f7079a008403d8011072a05cc1968358804308cc3c7802094f71a2c0dc423394f608cc11f8af7004136562d6823e804308cc0108d7e962302bc8e1813495ef17f49044021804206bc53d8529096a08cc03d8af71b7e08fc4a5844f1aaa361413a83e11b312bde53d8233004201ec57b823f089e0f4c67e863e95ef2c440d78a7b046617f490f8d9d088e48d41f083db0c5a36140438411051a0e5c57b8d94a46b29ec588921f1b3a111c11981650c0618042ff9259051a0a1c6c18d551b0235043208c6704ce06746738183049a253290fc5ad1a6209c46ae4d9d94f608cc2fe8d9d07c23614904c28d0b51367601081af14f614a425a807b1b3302bc32d865f0f161df432286f7195336741e64b11804206bc53d85250a5614a425a823319520f7c2209259051a2c441e6838f072a43cc6c043d3889e06bc29484b51b320e3c1ca90f323d618b41e950f38bfa368604384109b33113c0d78529096a0f341ea83e10ac234d2588c6f30f161c5c2354a7b8042117422a91f492d315ac53d446d88aa369a176cdb31b8615ac2fe8b111a6108ce176832d046625a404385fd0042116420883971b1a06bc292852b081a104c11081650c0618042ff8d5908da30a4044824d04ce33b40ce8183129111b601f83e500da19243be871b08d925a66cc802104661164176832d04f217f4227844112d24a046b8c0870bfa11642088397071e) (ReplayFast.packedGroup 6 0x2f1e3208b0124d647fc581d25b195d2c060108cce8c8308cc6df82330c8249ac8ff9259050e2bd457ccd2f24b632c257ac395088e01fc8ff8083035e05f406b926b015e196c32e865f0f161e343be86450c5e19c43508af515f20a4e64f829302692be604181af02fa039406b926b0386005401d8c7905c6458a57ac083035e05f40728ae3a4423212320c233004233446df8021198a00846609259050e330c0e1844700fe09cc0bc80af0cb6197c3c5877d0d6a1c5c35085ad052a0a640fe8cd304520d3c1ef846707ee2c1a119c1af0bfa02fc065843d0c8205f401780e5048e194c1198da3191e01fc01d91ae8467032c05f81af0c8205f4017926b018a2b8c11946538ca6453c69d4ae38baa172c104821305fd117e6428d49007649fa119c0cb0bfa02fc0d7864102fa00bc12380e501ae49ac22b843d23fe117c03e80af0cb61e2c32282332442324a119d1ff019617f405f81af0c8205f4017824724d6035c22f807d0baa172c182860304661112320c02108ba115c21e8cc519a2334c66b8ccf04e601fc1ef80af0cb61e2c38b846b0a5a3352309ccb91a9e34e417186130c81253e04181af02fa035c935802102f201fc225856b1a3a253c6504a73810606bc0be80d724d6353c6e5864100fa49ec8e749cb8042477a4b9c07d184d222e6508ae319c11d16123874490273534445881292a306f48bb494f85c646fa3a2c43d004205e422f807d015e197c3be86710c8215ac69785991961190665c85991a71117e21e80cb017e190468e8ca100fe0b8c05791c32439037e06585fd017e06bc0be802f048e035c93585d50b960c1422f845901bd0f4e2b58ca081bf454421e802102f2037c445807d015e197c3be867107a6158465c859985c604ca06fc43d019602fc06f8dbb1a5e190465881c300fa1d1222fd26b0baa172c18280cb0bfa02fc0d7817d005e091c8a880d700620f7c230843d08be103c209894f0b324a7403e80e0929f45446e58d4d1a6e32dc03e856103861d1617191bd158516668a88745111601f42cc488b9a9e158468e4745a2a2204c03e87449027353c68e8ca10c360b8c56147598042336466085610502118421e845f19ae186c4458745815e196c32f878b0efa1c5c37b8d788e0f12fc09a42338042117422d843d017e06bc1198cd11b7234bc935817d1962035c17189ca8de745fc322463f804206bc2fe8cc91a82020c31f4641804206bc2fe8cd11a8e18fe8e6817c846700840bc83f700fe0f7c070c0af249e196a06fc07f0c7e4aba010c021045a038401085fd087a4822010c0e10042180c2fe82330c820d4406f832d16062c1c2cb838919ee14661ba8ad081bf038432080df0a3208fa320c5ad0466037c6c18da701c210f46df80df088e11346d98d711b810d2e539834a8467038406f802104660d441ac8519889e1462236c37506950d6630185d50b9608fc6a78085158e0e2467b8375069623d41abc32105f90d466538d64846703841158d411a8a113491c89731a9908ae21e91f081c3038411680e1051a037c0d7836d045608cc13783510b5a0b6403d8d3105e636fc65992ad254203744e54351845608cc13781af01c20a341b682d906d20dbc958423381c20a3411580df0b5a06bc1b682d906d20dbc2fe8d49010a2b1c4a782471a6209240de8271233d038611580df004201ec0709229229e02bc32e878d0cf61aac119835706b235fc236914f00f617f41968b03102605cc0b891f5001e036c0bf822f049209341258c2906a215ac6d1435986ae08cc06f807b04560384914914f015e19743c687070cb61e2c32880210bfa0d646c1823f22a63604043864108a62be4633435986ae08cc03d822b01c248a48a780af0cbe1df437b865d0f1a1c1c355867b004206bc2fe832d16062c1c409817302e2004400780db02fe08bc124824d049647d41ac83512572164c8ba864987aa145e25a852886a3325c63b8d1b00b60d421acc021065a204c583807b01721154229917522b6186c0528c9700b6346a1abc07b04560384914914f015e196c3c586b506b20d5c6a243599a82453c69f837105310d5e1ab80e124523504119822b229e00840d7860306b21116539838906950d66914807b05b20bbc94e8ca10a520374951435781c248a406f8d491a8208cc6a7807b0456453c05786610ed61d1432e878d0e0e196c3c586b5004211548ba861b0a2e18a414c423381be01ec11580e12452453c057865d0f1a1aac33d85fd051608cc1ab92ab1b050d5e06f802100f60cb4409817302e2003c06d817f045e0924126824b0b5a324c6388d131b7e016c05c80a484670a2c91485fd25563522070c07b01c21b84057865b0cba1e2c3c686450cf608cc1ab83591afd0f4e8c08d3886b301ec010832d22e605ca1abc2331afe08cc03d80e10dc202bc1ab8d0d1b610d5e6a2823380f6038437080af0cbe1df4350865d0f1a1aac33d865b0f16191411591f504660d5c1968d2524da08fa1abc02100f617f45818b07102605cc0b88b01001e036c0bf8593045e325c8a38249049a017463b835181a20292119c0e10dc208ac03d85fd046634946a0823f010a15848fe81bd048a0a6e1248d9084670084070807b0dc202bc330876b0e8a197c3be86f7046634e468e829b07a60d6469b429b81964aea119c02101c201ec37080af0cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x180c1c491ff00f617f428c86310e8a0cb43c7863f09e633d41ba8ad907f202bc32e86610f1a1dac33d86ab0dc601b4334824b05b6345c10b8d748f1f1b846b14745809a022406980610c060e2423085d50b9634ec670929908da18b4182815500ed18c630186010bfe099c0ce8631065a1d143ac84f319ea45c463a475995a226e41ba824d18b51d166718c631ac6060c279896c8c6334ec6308ce11a9a060c1ba84f312ed14660108c2b185e308c875832d0a31184e3098d1d065a347c30186010712337c1ba8ad109e618c469b46e189e618fe10e862d8c0617542e582fd070a0d2a309c61323fe180c30083890c5a18c40b8c0cf00f618f419681c30cda19743c6867b0d5608bc124918b0c7e05fc0b8816d01ba4a3a336c64124de3702320c43f015d18fe067819e8c7b18042a08d3b19c235346a4837509e614cc5a2462d8c060e2430085ff086e067431886030bfe099c30085410c7a0cb431684f312da2bac57f8ad11372022c0d88c5a8c7b18042a08d3b18c233846a68d49082e0dd42998b2c8c270084615832d0c02184c318c45d1b39026e27992b9013518b663a8cf51b82060c20b896a8c2718042a0802121d6312c6218c230a662bfa208c32d12d10a4e22a80cc8467482c04841af8b96174c94d40df837e07f204dcdcb0c0215046e1832d25722bfc2998cf680db08bc00781c302e634bc2798d368043037c11980210526252a010c233010e06bc2fe802102fa00c420880cb087a116c04d8612804308cc06f802119823314138806d045908ce06f8233035e0a241b682eb229508ce06f81af0bfa08cc136836906da0dbc16c862d010649ac8c3817d02fe00bc06b824719f6222a316c0210c623302119c0df045a08cc21e8af701bd08ce06f823324c2184e04181af02fa035c017918702fe49ac06f85fd06d20db4123836f05b2222c03e80af0cb6197c3c5877d0d1619c40d98133193508ce06f8347004233146688cc10466112c21f8d9519a508ce0108cd100fe037c0d780af245a197c4e58cc30efa0a34350921881bf00840d785fd01be3324041926b02fa00bc01880d704663604208840f1afe032c21e845b08a61164209863f048e4a0c03e8613015d08ce01080df199249940bc807f046634949148d410ca615ac11f8445235d117e22e8dbe888b10f46df423381be355401086d51992020c0d7817d01ca322491086450f1619b432d827100fe035c0578135087a112425a85291b0d037e11980df2452194c14985fd010e00840d785ff088a333c0be8031256511162fe8087035e111422f817d0062035c208840f087a114c22c84130c2602bc03e8ca110be3532309c65b0cbe1e2c3be87170ce2184c65987071b81184e1ef846688bf00840d78c99234e336422780af0cbe1df437b89ed21e60e3c1cb8ccd07b60f3425a84bf0a52335a222c02124d6469c66c844f015e196c3c5864513da43cc1cb89af19990a4e22d8dbe81bf47fc01080df199e34b49358b0281bf08cc8ff806d0bfa021c0d785d50b96174c149926b02fa0c14018841101be114c22c8cb31a62370c6e084d305c6186c25f8ab0852747fc036802119b2330490b844f18da0a4c8798397199a0f6c1acc78f0c7a0a6e00581fe8527008466c844f242e33042298459088a334c3ac886a80db00840d7845b255243cc018839706ce333466791a7007e0f6c03686450f16196c05784410b5a334a119c233053648a44e58083035e05f4072926b004205e41bb91510526019c30183591b6232446a3803b00fa49d405785970712320c1ba815b11f90d66119829b2452272c04181af02fa0394935802102f20ddc8a880670c0601fc1ac80af08960fe41c48cf702b60dd447a4359804205e4914865b0f1619141ac856b15c50d6632d878b0c8a488464b429b84660a4c3708b0124d62be411986e105262c04010817908be088414d835108960fe41ac429b946601fc04181af02fa035c93580af0cbe1df4338861300fe0a6a309cca30b32347a22fc083035e05f406b926b129e184a149c233004205e4149922906ee272c04181af02fa03948a88c5d0c82117c6a38c9100fa00ec057865b0f161914316806a88bf06bc93585cb0ba64a6c8a8807f015e196c3c5868b0c8a00840bc8083035e05f4072918702fe115422f856b19ee19ce1ba81b28c83272c04181af02fa035c9358c5d004205e4320807f015e197c3be867107a619cc2b5929f026919ce3838d4c87a70f4c65c46419a8e32c46dc807d097e2c421bbcd5b1a7615ac6b2429384661b843208083035e05f406b802f0b9649ac2e98673253608cc3708641010649ac0d7817d005e035c3398c5d102602bc32f877d0ce20a4c11986e10c8249ac4098083035e05f406b85d50b960c1462e83770e8a0a6c51948138ba6172c269807f1b7632c46dc91eb097e218a3a2cd5b24d2328c468807f184d0dde320808324d606bc0be802f01ae19cc62e8af5102629cc03e83768ce717f406587448c8331740108cd919a233042b0807f004247f48fb81bf05b632fc10c8cc6888b02142fe92b4846708cc6df82330c822c04041926b035e05f492c828701ae47fc6148529096a2f1c68e8c9f1a5e01f409a86730ed6198405785d50b960c1401081790c060fe42224c29846619045809259050e47fc5e38d1d251634dc03e924d235d) (ReplayFast.packedGroup 6 0x307403f918702fe06cc34786910efa1dac3388661026a02bc25a843d089214a46254379804230ac61786030bfe48ec0728c1504ce0d9c12681a7139e1864625437781b204ca04dc37301350d461b991b4813729b411489ac80db0084036809b042a307a176c24b1a0508be01983be813701b404d8021042a30d204dc603071201b491485fd0136356c6778d4706ea0cb456e8ad90c26117c6dd859315ad067e1068262813701b43018389042a48a40108c2f0a32117c04d4171a2aa08d2036c06d19a233248ff8cc5197a33240b88447199d05c603f882a8127014c876406d80da36040498ce700f635546928271222202bc32d878b0d6a008461a821d1ace05ae1bd8298812735546738d2504e201ec0498d6706f605ac0b880ae82d709c493b40939aaa339c692809302d605c62238d7e82d711742fe91a500f609c4010816b1869024e2d6809282d7085c678409399ce35546c384f30c060e243008d830a8214cc1bf8b4480db024c8ff807b0c0617542e585fd071201b405d80c702d634bc6ad8dbb19de0dd41178db903560c1465887e305c629b4549832d0b2e18c46a3416b80da031c05d86030712024c01085d50b9617f40b581ab060a05c4121819f19be338c6118cf719360b8c3168371043a33920cfc2490baa172c182834b23fe01ec0cf83750fc60fe48af419f8baa172c1828d1f1aca49a41bc862c82e317542e583050c060e248ff85fd02e2067c66f8ce119ee326c1718410833f0d2c03d83750fc60fe41e980af0cc21dac371819f0ad618fc68e419f9a72353c171866882e317f41bb923124cd05ae3018389012600840b58c2f1aca05c46b1406d8c060e2404991ff00f601b46ad8cef06ea067c1178db90cf610f431e422f99de36ec03d927b0c3602bc5a48add0cb605a43c5868b036e14bc6db419f9ab633bc1ba8021187e018430183890bfe0a3c6a3819f065a0204067822f0c2501b63018389012601b4176816b06a216541b88ce5004248ba31fc2e30c5b185c549459599ee337c3168cec86a347fc1ba807b06a2112c057865b0f161a2c31e85950a4918f604285fd019618c6121824922bd0d461ba807b06a214942ca86910ed6198405784471b61165629581b886a302142fe80cb1a52090c124915882d7180c1c4809306a216540b58d3902e234da2cac6e119e905ae30183890b2a112c03d816a8c5b158430b8b548b2b47fc03d8dcb24f613cc057862d08da197c16c877d0d42085c0fe81bf1a350d460108c4d184643ac62583750c362d22176c603071247fc03d80210c0230bc68f83511aca05c46b182ed0c6214942a2863d1ab215842ca91d08c7b02142fe81bd037e091412d8cfe8c6302142fe80cb048e25446ac42ed80f602bc32f877d0dee0b9406591ca85cb021430185ff0bfa464c12141718baa172c279861b0c5a0d2c1828155126501b63018389012617fc147866d00da026c03081710102033c117c0cd08aa16c20b8c0930c060e2433686010bfe099c0ce81710eb201b4301838923fe08bc22a85250a5214ac31f422f8126180c1c4866d0c0206740b881c3065a47fc03d822f0f1a197432082ed1b4d08be196807b0d563204117824d18ed05c68ff8ce118c20dd40c182e50c4225fa04dc0210bfa31346158c230ad60cb48f4406d8126180c1c4863d0a32026c0368744813718c428c91ff02e2026c69b466d9a7632046b2409381260a1c2fe8085048609248ff807b0cda356c67783750456457a336c5fd01260a1c92085ff0c0617f404282870486091c0e5826b004a09248ff807b004208ac336845d019a033c4098c2e8cdb180c1c491ff00f61e3c40980cf019a115c03d91ff0cda196c3c586b50dc24a2467a48138042308c1ba915e8f1f00843008c2f19c6358c06784f3019a115c2a08d5d0a662d1457f834d17c9024e93880928eb3337c8b88c5e8e8b1b8469b463d8c060e2468e806d0c79024e049874480ef018403b47459a8e0cb46ad91ff0c060e2467783750c26117433dc5250a5606e4348876b0d764a22309cad115ba18046dc850d0a7e2b4a0cfcd471ab6180c2ff8c6e8127184c22b91ff00f6180c2fe83890126347468f8cdf065a0dd456c8ad107f213cc0578d370cb614943c5852b14f5024e30183890c26115c8ff806d0a4a14a429584b50c7e034433d832d0eb21e3c3a288130126111c676409383860cb403d80af012619740cf8c9a902717f41ba88128f1f00842fe8c23188e0dd456c8ad107ee2b342178c3915960f6461e47598c2601b48ff86030712115c29485250a5618fc33d80d1096a1e3c3ac481395b20fdc23a8acc8f1f111c6ac4759804230bc0e1832d00f602bc049865d1946067e3c686ab045e09240cf467b88ae149429585290c060e248ff80210bfa30ac69d8ce11a960dd43a2867b15b20fdc566842f1a8a350c1ec8aca8e8b01342ea85cb06960c140a090ec8cf701ec0b481b70d221dac3309251015d18fe25a807b0c0618042ff85fd04ce0674172832d038618fc3ac867b18b609344de822f07f2455233dc67b065a1d643018601033a17f41ba89b515b2259c126920707f2491c028809318a60544876467b8042308c8b88c148c7f0cb40108c2f19c6318c0c1894912ce093c1b98cff042e354a172c07b0bfa34ec6308ce103060dd40db897b12ee1a441fc82e480db)) (q (ReplayFast.packedGroup 6 0x1f8e0d687e291eb049c09780e7059d234629b846491170e441e6486b8b4a0332431c0e3029d10460d480630821217e16c89829057486c346481387320ef23fdc2f705e217723f1c28d21f903fe04680ff0f2319ac32a478f8b0a160a39fc2710e7d1e368f981b48e53460c33591c90e5201aa3c5c2a106611e0e20d808e8efb140c256477b8a6e06d23bcd10100291dde2d786108ee302dc05a83688edf00cc1dd476d826a46cc333476ba3da46223b3c49d02011d8e2c1855503ed1d7616c8c268eb70b641b147598a0618423abc1cf03ed1d468c1806a8e9f033c02680768e9306a4132c0e3028d0986132860d04c11d1e137922704611b96372865e8caf037432a8657239219b409981b305b21d161b783628e7f01a439bc64d0d7a0a6239ac0d1085e02a2398c58904cd0fe603e824b03820fe2394c10109ae04d21ccc39b0732177238fc06913d24522365c6cb0d7d1c4e13883038086094438942fb85f6174418143cfa3ce0f3a1fcc26f07f105f600f817c8e2701e48ec423380f208ca388c44324f11c2e13992888cc701e43314705804243aa0b6c07b02d9024603c8090846301f4118416f80f605ba0b9c07b02e5023603c808c87ff01fc1ff43fd80fe0ff2047c079011d08d603e8234880301fc20047038f0644ca366c7830d991c063c1874e8c671df431946f78efa1cd2368c77d0da11a6e3be869a8cd71df4335462b8f1618aa377c78b0ecd1bae3c587048dd31bac37446df8dd61b7a364c6eb0d911ace37586b28d131bac34446e78e921cfa372c7490e611b8e3a487288dc31d2438946d58e921c0a343c7490d0d1b4e3b787628d631dbc3ad46ab8ede1c42354c76f0e011a963b787508c6f1e4431b46a18f221d7234ec7910ead1a66373871e8d231d1c3b6467b8ed61cda338c76b0da519b63b586908c5f1e3431746698f1a1bba330c78d0d3116fe3bd85be8cbf1de42df465d8eee16fa31bc7710b7d005631b80148c6718cc00a462f8c5e0052315c62b0029196e9308bd88ca7021488f464180b6444a31fc085222910260438408815b020405640a9810202a2169c5e105a50b562f082d48817021c205440f810e103a2bfc5fd0afd08260328208848f0214123423d810a08f2120c0850481090e04282428c7b02148724245810a0912256c5df0959160e2fe8582828f018c0a3414d80c605320a7c063029d029e04080a6814b020405240ab810202aa0a5c0630295052603181488967177c25944af8bbe12ba255c5df095512c62ef84b08b0317f42c0457d8bfa15f2168c5e105a10b5e2f082d6859f17841674177810605da0bac08302e905ee041817a8c77054c931463180ca4352316c021188d184e0108c3e8bff008461e4597804230ca2cac021183914660108c1888db008460f4445804230d2208c28d24ad0fe6354823086ff0dfc1a543d3a42601a21dfc07b01b606040b643798a6e0fa450443518aa600d21a5c18124264882176c76f0d61066619d8262832f0664307819685cb09cc1ba8290847f4754355422b8b1e10d20cfc2e3229105f601981f6815f1d1c372409b8dce1c2a036c0210c0617542e585ff00da059493583d3070a0bfc0bc809b187e36046ad8d6d196234241b88a6d02fa48a46a38229033e02ba0bec09b19de026c6ad83d31a5e180c1c285d50b9601b493582ff196234246c08d6d06e22a4c53687fb04e605940bc817d1a8e28cc12491c70b2e08ac6dd417da2c608a48cd40af935a26ac1a689b2813701fc03681650baa172c93583d305fe05e4301838506f2026c6738d671aaa02bc6929229041a194c6a08d050ad6092c11f8445238d02be1bd81650daa01fc0bc82df04e22a1c53683f9238e09241148a331a81026e03683d306f201fc0b285d50b9649ac17f81790c060e142ff834b07f20fdc0be9229041a194c13183bf05da0d9c063809b015e339466e8ce106e20b7412589ac815f194c0b285d50b9649ac17f81790c060e14172923b015d026e6718d531a760b7404d42ed8ca605942ea85cb24d60bfc0bc8603070a035c0728351015e339466e8c7f06e20b748da40af86ea02bc8af82dd05da4a321a8cce31aa633fc64382dd06a10efe03f83be82fb01b41bc821b02f902be1ba915f015e29b432f82290efa3214338837687f701e4128804301190f4e03683d3004230fc1088d2f042e343c0df8d8123fe49ac65882e303fa1a743c586b50baa172c1828d5b02ca05e4301838919de0dd45368291045209245198d4687a708741bc417d8c060e2493585d50b960c141bc807f02ca05e48ff834b07f20fec1fb83bf02fa031c05a83d319be0b8c8b4927c87a747fc93582e524760f4c1ba80af22be196c124878b23161a2c0bf81b285cb0b942088375240e457a208cc6319fe34ec1278043046505f68ff83bf010605f406b80e50822337c66e8c7f05c606fc02381fd08bf005431d86a48823020c0be80e5230e05fc8ff926b07a60dd48c743d39a3e321c67f9269037e45bc1bb43bfa4d6326c6518c9d06ea457c124824b146632821bcc07f02ca05e493580830042180c2ea85cb186a30bc139838918460de41ba8a33158e0924182915f07f211b21bcc07f24d600846178c1d18460dd41bc8c1901b20efc0d38c4b089202bc32d865f0f161df43458671037204cc09a82d90a160d2a1dfc02124d6) (q (ReplayFast.packedGroup 6 0xb9c1b1836d005202ec0a387cf07151fb643d862111351f6617387d68f9f1f3c3ee47d79062188c44d47cf82a61f621b1c7cf05ce0d8a3e8c58d04cd1d0636986da86c7201c1a9889a85cf1f3c3a0836305cd1f36352855886c70d1c30780290176051c1b18329070d1b36040808501063a6c7ce81871dfd0d8e41b8809069a1ff2173c6cb0fbe0b9c3a080bb017a0db401480bb028e1f643078153070d0b9e66c86cb0fa202ec05e83630e821b2c3e787cd0bd20a8c01480bb028e04c40438081010605a474f8fd706661b64366872505ce0c343f687d709fa13fc3ff8823104203dc241841909451f5e04080831d3e209c7d181871e06046c67d88228e8302ec36587cf017a20543a087d706da200467a87d981021fc43ec48259e92061477147f199c23c540c28eac8f9b189c41247418176205436587cf017a0204041874106c61ffc3e687fd02d220241a687f08fff1ffc41bc34906a620da3ffc7d102d21f6604080830fe11d0605d8029029e205461a86cb0f9e02f43ec853f0a120db43f787df02d21d0467b47df8c3e1f7a3a0c081010605a43a0885906a61fc66718fa28e8305a424184e509ee1d0436f925f10851f6605d8029029e205461a86cb0f9e1f643e687ff02d233da3ecc36f017600a40a78c35028e04c404080830fb205541928cf102d233dc312884f0fe2139407e8e6d1bc63be44b8c03912e201aa67bc081010633dc78547d98fb20d1c1c547d98bd20a8c31287d902d20ccc36c86cd05ce0c2c3f88339071930ce2f08c3299f70204041848309c6128467bcfa9030e3a9240ac0bb017a0db440a4cf586a621c240ac815017600a40a38153071518d631a868e99e318943ec4815817600a40a381530d96205466cc6270ff9205640a87d18c4e1f4240accd91029337e01480190bc2177c09648039fb240140c18ee28ff3455c33146cb805202ec0a38cdf0ff233c43fc80290176051c3e78131017a0204041834706c60cf4677819701ee044c365862510051b2e36586250fe11b2e2f482a306160af436582e699e333b419e83868fff1ffc271880299df02040418501033933b631388158c3e20da3f7c61f10111fb63f787fd061e1fb23f7c30d06161fba3fcc0290176051c66f87cf017a1fe43068343067a0d041b1881499bf02040418153032d205604380810032021440388310fce1fd41a4830920e63b6c114824f111e1d8c81747f98f9e00a405d8147029e44e40408083032e067407b811302a6141c422886f100e21543fa87f906120e3441847f98906089436386e309460eb444247cf90361fe43e780810106337c0ce85011029337e3fc87cf067a337a3fcc0bb017a0db43fc4ce78c1e0e32672cedd03063ffa3fccce507161fe240ac6251029339640d80290176051c1948cde99c73c0c0c38e9e99c306040c18e7a99bf189c4064cdd830a3aca3fcc81b101a1fe405d80bd06c63366040830d19ba336476d81831ff533760418fc919b30d241a7881e99af01640544cd58b6616e42604cd38282334624684ce83af075c0ec85dc999f01f41378722999b316c1a180a6999306fc3154cc5889646a2661d00103063f52660c52f0a6e399265fc1bf03c932f608b82d6997306940ba4cb780a201da659c61f0c4e2d52658c063099532be2808739891a1ce2653c54b0ab9328e392876095d72bac1e64ca184e209d47974c9f8ad61d1a1fec4f307f9327602d812a993718d432a4c99a2ae02323b3c0490ecd167e2b5859e992f021414280cc9927161c2bf4c8f87ce1274647806a9923036406e8e6c991f49740804c89872618bc3234c8780be00d2642c3930722423211fc26f052208fc5e74c8384de070412582309903068c075814e98ff0aa41a082d098f3069414283628d0b022c2108685031931de28380a3034131d682982dd1eed31c62a4855a98df1a743a54c6d8a924842633c11305a1318e27e861098c313f4255412f81ca05d2094c12f003604a262fc5850c2131762ac8c238e021d821e0cc23083d0ede1db801f0781316e06880a898a7016421583970771313636482ba98971cf4355841e988f166c3a685590b72127a621c5ad0af930fe2f984d2987b17cc17f4c39891a12ba61ac48d095930ce19c8610985f0aa41694c2b83aa0892614c5f302820bfa611c6a10e19307e1428368983b048416a4c19822a12b260ac6b304a918fe142863e97b31aac39e4bc785420cda5a2c07f00fa2c0a596c45508f60332581c54b0ae51ce609084ac89f7120c27d46fb850a1ce2342c6ab0d090a6e37d91ef09e20a6c3ba4b0180fe112c8f64aff8c1a183c21a482b836620ac0464af980b2029a57bc40d1b420e5c87b4af58a020682575c6f300d52b8e56c908f07ce422256cc3db07c2422a568c04d014d2b360d180eb02e92b2e16e8132958f023441581b494f703c40ba4a738642053a519c163028d1d1e12581c10e8d0d462aa83509413155c2ee49ed8a0a18424f4c341059d05c603e8279065a05c24a7c2e3129d272e09585050339272624684aa937b120c27a49b9837e468c4e481fc936b0aa416749af888647b24d6c1a906d925ee03181a9019925de0359157011d0b2e02d80e30596054c092496d8356051a4b5c5870b0525a616f8fce92a346cc8c4494f86ee19d42788982929709ec3ba4949819611f20b6c32d02d9) (ReplayFast.packedGroup 6 0x367601380170bbe0ef26b3c0611cce397c1ee83d91cca395469cc53f19ab009c00b842d09520ee243eccd50ac521d680383df201121ce170883b90ee187c43e465980ca419441d9062884b40e41f49036838f071c0308de7084a14667aa83e91ead109603081c71bce32347ac80630a3202cc00b84250a763d5c0ad83e71e96358432c842f109b33343bb46599e0e3c640cb8d671cfd109617081c708c201846f380c5016621dc23e887310ea10941f384e509be3d2c426885d085a30d2212c8770bca17ec3c2877f0d521cb41f583a30756213428184b108fe123489f885c838f071c1f083db1a72353432c80610a3210926a6c3e107be3d7a69cc1c707b60f846a6806300c2056c69c4d75830635d26a6c6cd1a9a3d3a6b3c1830f41071e17081c71ace01846ce83d91bca1efc3668d4c9b3b01846f541c79ace01840318de11b2a37aa0e2c1c7038a18da6cac4bb0f7136366f583dd1bd1362637c91ef22021dd400481349b0f175c2e684ce9b0b008c00b812b024e35062f08d409b070ca46ad4d798daa1e1a170c6251af107a60df8271007a202c03482e10c8a191c15e919d0cc207a46a981fe9b030194823908b212a40b4211844f04fe424403f91b09afb09f492d4d798c42225a650c7c50c3e1f223f0c32702591c262818c348cb3009c00b85df077a322a212c0c5016611f42d68d430fc201947948f510ac209fc2278413018600942128f4d072a1c242b4856b048e3cca212c0651e523cec7a8827f0826030c0128425084e1ddc73e8079194208f4799824d23c6196433147e18826108c217842d0eee1f847ad807f088e35e4650c0c1004609241a1817519423c4c73b8f411e0200e413f920e994309c46c847e180ca3c947958e731942111c01c87e1049208ca3f0c0651e5e3cac0618025047a1604791824d0ad61f826bccd791e823d74744827100fe111c01c91ae9af3113c6be8f3d1d0201e46bc4d7d8ac209fc22780c3004a01fc1ca87090ad215ac1208e751e6235e601c80692306345a6bac0391ae3326c0474791830e1e426b1cd631f4e06147584d63830e06047514d479ac60fa46a38539202127ae4f581349acf018c030815a9acb0b8c13e851286d70dac85c4d639a8e01846b185371c29358e6a380611cb934d60df8d349ac3030401183669a97030c0608d5c9a8f0f746a38d4a9abb0e0c1b54d5b8c4a18a44164d5983c2157a6aac027002e162c1dd4791811e1e440804d538a9215626a7c33b0719353601380170779352e0308e6707be433241dc06500c20f741f48e2e907320ec26a84e1107120ee41d84d710b91fbe3f78c709a93018473485611cb9351e06280c10a491ece3df87b309b61ee26a2c06300c2399c6ff84bb1cbd04e6101916d0271350e06280b30b1611f263bc34318ed35061a090e69a771f3c1124d398f861ecc1e487b88dcb17c4372913e9a6f192c37c83df195134d613891fc9a630e441ec83cc9a5f09fc0ff4d2d8256049428284aa9a5311943a8c7510e35349600f8027005a00cc86b84ae9a3f02e405b85a89a3b10ac68dc3970811345e13a87748e130ffc2ce86910e1105ce27981729a27124c1cfc39f0bb91da62b0856b03861da40ff4d0f8686067457a80e506cd343622d8575073e102a684c6d30e79341635086be9a071b243c485fa99ff233445680fd123133f6013801719f7151423a83ba8f531e843da80fd0f5133de24685f30bb933d624783ba99e30eac3ecc54b0ab116d62da85b70fb1338e280854099c30c6c63f4c5d87521562626c3ab188d22062a48559083a21c63708752909f152c62e856e908f0d0c2c780a304cd1fc62a5855b0fdf31343aa47a78f4e1fb63f8881a8f4f1fb440f87ef0f4e1b2c3f387dd0fd60b9c05e80bb0102020c422808b10de05a47458e9d05ba0db474f47ed8f4e1fb2410c7010db1201e1ca86788fdf201c3d3c7a70fdd1fae27f88208f4f0b9c36587eb0c4a1e9c4e587df0c3e211c27e8880908f187c440861f017a020401580831042211c0458ce119c51e9e36587eb0c4a272c42787df0c3e220436582e70c3e2084438884702d202f4040802b01061e9a671c20919c5210e0438081005a00642c3884299c73a7474582df1d3133860b488708f4f022c3d38e8b05be082474c4cd98c3e2202427c60f109d272e19e838c8cbf197c44dc6e3093d21662838436909f1b2c05e80bb06da0e123d3c087010200b400c80831d3a3f3c20c83b91f951b2e365882306521e9a3f5c61f0fd520862c5882090870ef421c48378ab6209e35286c490470cec3e8c081010a1f423d5c29f05791b2e36587aa903f0cf467747f18c3e207a3d5c3290f5d1b3627e8c348d970ca419186cd067a1b2a366c3290f4600a419480190646049412480810056020c36687f11046209c3d581f70f82078474b47f186520c8c0148019024a1b3405e80bb01021fc2418cf0f030639c23f8c32d06da1fc2413c24d030e3e7a411c081010639b41268f009043021c0408475086d20562a5855a8d9b021436688150306061478848158d9a02040428e7503023aa2404c0bd0176021c1b6806c9003152c11485708f6f1e8c3d580fd0f6d1ffe2a582290ffb0fdc2b947d989420af43e7c6c90e551b2e04080290032020c4e5819686c7020404280831d2e3eac1268fac85cf1f6405e80bb0d96)))) (q (q (ReplayFast.packedGroup 6 0x364283876d00c203dc70a87b303411db60138017077201940308e2f00c637e4629842f1cb2396c03f843f1c7209c4588419380c2018c07b80c100461db46ed87d51c1a05d40c9815b0f6a30d43dc47d580c203dc3b68ddb0166005c42480a70faa203c42d81691021203e384884b02d2203a3eac7d50e121f4a426c06100c603dc70a815b03021e82424c06100c603dc0ad87b50f7220e62828c348edb01840318df901b23584706876d0f7d1f8635b85448f7f01040c281008cfb19ac33e46b7804e005c27e86b68f6701840318df901b2019471780c301821ecc0da868f23920ddc2cc82d91aba39223d9c0c100c2008c0bf818105911e7e02087908f3b06bc07b806100c639740ad84df0f8919662fd8d7907d91466308843310990b060bf81e884670b8c40541e98f1a01a2048c2510121071e39586c9058106be06280b3004e005c11981c7035e07a428c842d077213f423e451980c2109472083e7213910961f083d91c7d07a60d781c7046601847a28e45214633541ed909e835f08cc0d785091962009c011801703d213fc28084fd07721464212812d064e049a28cc8511092139443241e9838e08cc0d7850919620314059806300c211f421681e90f6610960308deb1eae0f6c7a741e98466180430581c7018a02cc23e8d610862141c281842d082606bc2848cb100c6018401180171b0a04b4192842503d2146425f8dfd07b63e3a28ccd5b10b9109641c8851109107a60308e5d20223bb46ba8fe2838f08cc0d785091962009c01180170c9214642a181e9038e1094864901107ca14cc86087bf09520ee428387e0884b018c41c83e707d242fc7c884a9097221220f4c5090a8632c403081e910720f841ee84b707b221242548e5083d31424658806500c61e740f44233835e142411984250cb21e7c29e81e88f3f19642848cb100c20f7425b853d19fa217232cc0610a1232c40318e5b1cba37e429684b90a7a2172212c6490a1232c40318861084a0fa47c884b910ca150c273885c884b196428490c9211e110c1388219084a14f480885330f3e46c2430c5091962019403183e10f3b0f7c8348f971b1a424a119c861035e21cc6a680210a1232c406180c100ca018c6608233211e36a47c9906504e21ddc405925b05b2357485c42338b5a14246588cc1018a02cc23e8d81046611342848cb100ca018c7bb906b097e086413a879d2362407a119c3db0826142465880631b1a3e3c10c842f1ee23a5401e82329b1b113425f879d1a9136061ed82191b01352613891ed162219148b94cc19a96328626d84df10ed21ce43081af10e632848514873835e1424658806300c20f844394861835e14246588d8d10c2330425b8d4a9983018c0308cc090c31424658806300c239746fe84bf00c2019471885ad1a9221826c6cd4d035d359e03085ff0c213536284853e9a97217427388648f67056c3d945199a96353428c4d4b80c236346f34cfd8a5e385a660cdf91c2a12e4297885c90e73e1425c887299431424658806300c20f847c484bf10e705843dc46498c9221cc1f083df215121ce85183e921410dae6d483e71b1507a62848cb100c6018470c8e631bfa14cc25f885c838f1424658806300c2385472e8cc11bf212e442e41af838e21cc0d781e907be0f6c1f0836b1942431c29d90c486d721cc0d781e906d60f841ed806500c633f484f8f8f20be2b64405827124b60b646a590b299fb33f44394d3983c20b04571c8270abd0dae1ed83e107d60dac2a243eb9b3a365a1b5c0210eed07a60e38873035e07a41b583e707d2359c85f436ba1920f946b390c085c309dc8f141e9835e2b8c17081e9218200fc03480631f264044032906501860304325866d03720dbc847880b06ea0b641b541e980c62b8c7c981af00ca41948518461074608641f590390dfe1d3436081e9211d2b8e43981af07ce2b8c84e84751b712b8e0d783e710e6071c69c853b15c633f46d94cd38be6334a6d9c53b004201940318f8d20ba362c40582e30eee0b646a590ac95c733f4571485189be135c4284c9b80ca4074761803d04a2326c3314dab80721c7a69cd0cd07ce0fa48618d39219506be43981c700c206bc6d58e5d1cb60f8c6b38e4e9b5701846d58e6307ae359c7294dab80c20f741ec8e511acf1514650c027002e12a435bc4ff077119260308e411c8a0f7472141af80c601840d78161194106be43981c71ace0b846d581ae859305d470641af8c9214ec0d78061059236e46d9884d1bb60f646ec42c98c9201940308027002e0b2471783d9077638b2164c6491b720b22330c6610d6d36261288d90859314ec0d780611b6616b43bb8d89059236ec72785611cad36ee03083d91b7638e26c4cdb30a7606bc03085ad0eee0b246c48e3707b238e26c4c07900c601841388dbb1c9e37dc72b84bb089e2c446c4801107a936ee03083d9008a38546dd8ac704a208647104dbb81820184011801702fe060c0968e0d02ee3182324c0c50a7606bc060806500c239746228e31109a377403c8db91ca60e442d68e3d1a9239a4138844f0eea47bc3244db9804e005c1dd484d8166005c4264db78b1a1842119c271037e09441198091078e195491981fe9b6701846228db198760f6461b41af818a030403181ae9b5f0ca40924dab88ea21ca6d3c24d04a238726d1c24f1c65) (q (ReplayFast.packedGroup 6 0x1e961dd84aa86b315841ac45358a6a06d23d0c07b00fa2f1a3cec45d050e03323cdc45908191e5e0f082548f232d140f08c150ec9040e24e81028eb73664000800d15d51ca616f80de8d6f176c18046af829a218c0b1467781a202aa32bc24b05c9192602d812c8c5f20947ec45ff8fea22143ee884501fa0eb4645437786ee33747d4459989fa12b22cac5f10bce17b4607455197020ea45d04519977a0eb45cf43a580720e9224fc0f306cd10c60df827d03f910b60678ad0884b013c0718151024d0fae0d3812e878f239446a830b128d0f0e13e82db23ed0e9664c806886ff116429242c98b0e154c202857c835f14041a18db68323072410440c580b20292061c05300ed02ce2b08d2e804f018c03280b3032206bc01380c507c23ddc030859507be3e5c1ed8f8f1f06030c74a803b01ee056c7b58219030e064c7b840c580c601842ca8dfd07ba0f646fd8df71aaa030c6e78df3018a1adc29f806300c2306c2ca80f721e2056c6f78219030e37c43d0825106861e92062c0c519810b0628381a0854b140c25841fb8906127a0e2cbcf0d5e333a0d9c2d918f1030e6ce82c8818301e403f8ec48167030c0c880b307be0f841ed80c10fc24312060c0c3035e02cc0c883db00760f8406c80f700ca018c030815b0f2e07ec06087b90d9a1ed43e487bb0906127c390912b09ea13dc2238395026a19bc33b91970c5e1bf41ea85eb0aa2071431b8ff3054a0efa060c1af0166064403080f700c6056c3cb83db07c201941e280c120be06cc56c40c183220f1406181af0166018407b806302b61e5c1f083db07d6008403282c901823fcc0d98ff8818314ac01d837f0182008c160817486ff018407b806302b6065c3d08377830e060475241fb8a1212fc65887b88187030c43b80271b061f12061c625107502ce0c880b30976030c6a580c5818a030403185250995030e0d780c300c203dc031815b0f89030e0c880b3035e12ec07b84e501861b3430f8856818703dc031806102b61ee2059c1af032203dc031806102b602cc1e387c2816701840d780f700c6056c3cb8e1900ca38c40c880b305b20b8c726806500c238c406c80c5018238f413882a7162219b425a84bf1a8a149c06180c10a561d140dc40b38f2e03648df806500c238c41388e3c804f192403081fb0322009c2128e44804f009c20981af00c207ec2cb8c310592375c02080631bea036470983770eda12d432a91c90269009e0d780f7018a02cc013801708fa0ee4366837780c2018c0fd8df5032206bc07b81591b2a3912164cd55018a02cc00b842f08fa333435b861083f706bc01d806903f60b221b5c1f7043d07ee32291b30c8e06bc01d819107c203dc032806300c205643cb836b1f12414c291837701b2429c223839503f50dae03081af01ee018c0ac87970c8a46cc323819107be00ec0328f8720a20ddc06c813507860f140fdc62f03f647b2164c19107b60f8484f419384a206fc138830303260dbc32a869b246632fc0fe82b505b20caa0c9c251011906460c88ff7035e06447fe81930182008c164817f0f3a06bc0c981911ffa0b240bf80651fe2488432686bd04e202cc00b927301490b260318f6901b201947f892210c8a191c189921b0076040424c82c9201e0dac80383a7074a023c75882191fd6332403f879b084e40321b5c027002e0ee4209842f011e3ac2164c027002e11841f283bd10e906460c882c9032606bc01d806306d63e4406c92210c8a07a48d9852b026a3284864436b832606bc01d81e90a561eca164c191035e0304011817f03020b240ba8fe0859306bc0bf819307ca0b24060802302e90b260c0817f0166019400b8d631f6a3f6c053842b1fbe01fc21f8fc50367488413891ac8323064c0d7803b018a030405980230a3211f46a18413032206cc164837f1ace140c283842d02ea358c3e9836b018603040318ee51f1a3f6c3b680d90cae195485691c90b310dfe07b80630c0e36746568d8b18d6068406c81870f220dae1d587da859303140598d4308fa10bc218836b1acd06ce06280b308fa064c03085ff035e019469581b31d8610c43bb41b380c601947ba80d9018a02cc23e84130076061c3b686550e5241920c8c0c50166146423e8413032606bc0328191036641348228219193506ce01d80c30182018c03486450c8e19348d9921b0d7a1db47498ed506ee1c2c138829905b21d147704191818a02cc28c847d032606bc01d8017004a10bc21382c900d21914325864d0cda1af40d9819104be02941a081f6832300ec03285ad0eb60644830906704ea2c020c8c0c30166005c0128271052a09240528191047a0dfa3add08d00fe1f521bfc36f06ea09c414a837f04e2030c060824b13721d6c83b437f86fe3eba3eac06500c641147c09089205203646428cc88a33064c0d7803b0c6a14ac0c981af0182008c0da817f0a321e760ba8d628a3305fc03085ff0166005c05384ff085e109c164879d1b1614623cec0610bfe0f9c6d480b3002e029c27f8518859302cc0bf8017014a060401d80c100ca018c011825d04be05d47ef8faf1f7e3f6c7da8f650726468c06c82c90c8d064e03081af1c821e740c98e5c8f6714cc6a3476d830e023a164c07d038618ba0c9c19300c20304011884d0591064e0c98499004e005c030849d1c9e0ee427080631bf2) (ReplayFast.packedGroup 6 0x22de5d3830b141922d645b84e51169401e58f84df1669400648384d712512b8e57182ba9ff7133c4b684c89fe33f144e74feb8a9631727f0c4730a513d2e7a590da9fbf17ac5ed4fdb8c4629aa7ebca0303c2298a694c4151a513f3e2a5856e907b009c41e4fcb8f0217ea191c32307193f1614f8f589f7f3e5c1674477875a11da7dac9cd0c46282a7d7cb871f5b188c5934faba22e40d27aecf5d04ad3e1e28085449d3f02e4294447787562d72237c47708de0332684cd0921b5233674f88cc9a8f3e1c15d479b8f36351a7d3c56f1a1213e27d1c3b309613e7e5a3830915653e7665383f70e9644ac27c4f9783da07cc01a4d118a7234427c9c5f3064245027c8c58b0875337666e81fa8ec31d847af41c584de07124f7c1e113dd1f4e19387d29e973d2c6534f8d9e521afa732c47f1cc93e1e4138ca69f0b115429046438c861d2a7bac5470ab90b0604f82c09ed314144e449218a1a143c4904f5f8a9615c212ac1e11ab209547aec6b30ea93d660f087f09eab11642904f51894633743ec441d87ee10727a6c1e11c253d2e895874a9e830eb40fd8f3b99ba157a799cbe50c3e3aa2791c01d005e3c8a798c05502553cbe2f884810cbd244e48988fe9e4b3c9448140c9819211f2249c4930bb93cae1f883a308691bd618986f49e5344ac27b4f2589ae248a489c4db12253c8e095819a9e3311642054f15874e447277cc31f18513b8620e86ab8d561c9a762c67f00292ede24190da974f0c3c5414a2d89c613944814a13945a0c345094b77976e139c5b44b37956e138454c4a4b96ee2cda424c849147e296c2708a4e9093292c42484e71471292e51e84e514952dde2738b1e954f2a9c2728a9696d724d4461c90709c2247245fcef9117e230c18688d296c72d0c594913f16a928365278a27061a28325b0cec51dc113565b184d516c23c525b1cb6316d62dda5b1cba7176a137c5b14b6b89b213945b54f039212187c4834ef99df23c0c47d4b7796ee135c5e84f159756136c5b349018bc617a42f28ac289bb137427389009e27240c26f89229e2317a42f38a849a8f10346a384d29e070c3c18488e29df30c2c18788d89ac3358421c4ee1956e0c245a54edb820226dc0da4ec586160c3c5444ec3872e103a758c05501492f162868bc49d5b16ec15f4ea997c618845f94ea38a2214345e84e9f8616237a5e6c51117993a6630f895c9d27438c2fd4e8b872e01741dd4e699666022c4e74e65874612aa4d8c3091361397e02f805b096139662c685b0913712041d58cf111361d4a72bc48309022f2272ac209043d39163128bf69c872e1c720c62116ed36364288d8c99c7338c6df4e3f9812188c5a74e3d88a638f25fec6271665285e50b861f17f938f623a840c9c6f061420f4e31875603f46dd8ca69b6f36dc3a94e2f86520e32716ca470c3e2912709c29f0575365642d8d949bff03645884dfb99e2288a6fcc41f10e215726fbc41f10e21f626fac4610b2216c26f8c057015937be14f830b057537a64ae861f12b50e7e1ce839e9bcb282c31089f89bb7153c2c9856e90a318944284dd98c3e29826ebc1e10116095242dc62510b5373e36482be9b970eb43ec4ba5853e0afa5cbcb970c422e926e1cc090c422fd26e0c827057d36fe6cd8cb18c4e32c26ddc7530eaa1b2437185bd857e16f42514db981a2029a6dbc6e3094936ce2f38b4290bb21743108625178536761d6855897fb18845fe4d9b934a188c4be4d999662188c5d24d95934a18844ca4d8d94d6188452d4d8588a632626c1c453081536061d6911a9af342f485c83d7216535d614685b09acf0cec1354d638e02329a6b0cda108a610ea3d9c087006a04943d94bc58a1e2f126aec3970955356e18e82fa8ec31d846aac7010fb12fc65f886230c3e2d1a5f8cb490c4e2fca0bccbf102d205e26a5c169178d265e6a58623132d352e59e86271785351e064814694d313fc5344d45a42a4892697cd2f1a871894313861f169934be69786230c523002697cb5b0c422d2a687cd0f1a57189c4124d0f94d6188c51a4ccf818e03246674cfd834a0da267bc493006933862518cdd8dc61d4a66ac45b050e333e12380331b4133363c086c10b360af42de84a0998303f44594b6189ba139c5b04cbf892a1772633c54b18ce33c2658c61f12fd32b624a8143187d32862e08610993711c464cc45b0b611abe3578160990b016c1354c6b8c46189c58d41d5978e07542e14c67984615ca425c84b14ba188c5164c158e4a128a5e7c3ab22392e0618587aa94d311d42a04895912a29a256ccb0b0c3e2c22568c4e109c62dea519c6c90449071e0e384a4932f187c59d488194a2187c52748778c3e2d420e8c1d10506091a43ac33b071121ce072812c89ab138427184d516dd219627084d5120121864c6861f131521765da861f176d216e30f899690af296c428c61f14b9213630f88d4909718a441d484989c2138c51f484399d214cc6cd483b946a209630f8a368ed309bc3b448118a02343a407c1ab1465040e02481028fc30ea444047bf81b61efa048c04301211f6e2ef8cf686ff069c1bf47d5834e05d23e9c34118cd1db6020876c8f9313fc42147c381a233323ddc17b006217f48c380c91b420694036449f834e127a3dcc11319c105de0d381768c7b0a0c31e47b580ae07da3d9c3970961))) (q (ReplayFast.packedGroup 6 0x356c19482e311b50a5e1b78e0704e60a5a704ce111c160e0c2fc8e0889df13f42758183241614fc0bf83eb06de14ac24c921109de1bdc909c68f037118fe12682511c0a18fc700521186de4832907c03900d548364b88e10a41716642758187030605fc1b784fd0a5614fc0bb89711bc5481e36684fd02c614fc0ad84ad063e06ac077814ea3fb022c45d4969803625a27e9c2a3066505360d5814c9eff02fc2944f7d85e60bbc1c544eb89fa13ac06985449ef7465c346423f8382092c11f410181b204024b4c03107750ace0198031056504060c38041020206e2159c2b3073113ae27e91fd06de14ac0dc86930d7a1a3c37b85450a7e3f4c61a81510a3a12d44b4849906521154030836f0716325c7be84eb1efe47fc7bd4f7d9f063df48ffc26f053113ae2fc84eaa3ef13f45d34fd389fa47f42a28fbb8a7e0ca47dd496989fa47f42a283290a7e0dbc29581b90d1e1a2c8e48969026e12d47ddc38b1f6f06b4952496989fa47f4098854523ee0454194853f08aa018416c838d07160cec0d687a707d60a4c3f1826d0512148c29484b5026a03744b48b011f760b7c7e9496992d23eda8fec0930a8947de194815ca1df06ac877510f809e443a8fac00d1e33004c8fe48d187ba23422d1c3971e31114622885a2a3e70cec1c251f18e9e087a0ccc58d033147ae0a991e981c6052a8f3c0fd0f55276e0a081608e871d0c4ed422f80be08bc0fb51e5867a38ba233c43f08cd478e02f81f6a3c3427401a810705a1477e07b8598a3bb048463f47438c3e277228ac459081105be28a816f232e1d0a8ecd0d709554756110878aa3a336142d2857ca39f16942bf51cd8c1e12b28e5c3610715470619c91c0a38f125426751c5863e0e2a8e1c3172279470618b89b4a317152c35286d32316156a87fd0ff099144be89784f6a37f2b045a9830914c500561c9804b002946f60c78174a36f12e47ee51b5889a34c28d8c441097634c2149c0d300c206b414951a9810a0a0c06651a7888e0e541e6424381b605ba0ecc243047a07642be51a58a5e06d28cfc0eb0fa9323e01d8c8ea3370e441ec849d075d0dae0688453084e029c012c01f0811005e0328061002e00941b5519985c6426a8c9c579081544862829120a3230cf40ba518f854218da8c5cf5f03ba08841315189850e46060eb824688bf06fc22f8430a2ef09d414c5069868241a2191c339064530662828c1899ab15e466a43cf8ac20f3c0594d3787ca0d6a575cd3707be440409a801100062baa8bac4fd0a8945ce0278076a2e30cfc0f782cea2df03f41125169867e18421dcc05d0771057e0a0815ea2c7025c13551518102021c21c4cbf8286133a543d093197d28ae8a88a93061628da508ca11150e28aa8afc13b06012a1e1858a8694230c3c1868a10a2bb173c2e880f4a2b72b245ad830914d5456606780a8a2a7454c68749239246421c1bd9004a2af187c59b515584521e2a8a9c61f0c4e0c2c5494a1396c2284a54ac84914960c2454a5151861a0c3c50d48b7916e28328a7c5d90b9a0bfa806d1970c8d4006800861f20193f7e2f18fdea297139426c8b70a28f0cf457a51458906128a889c6232226265a46bc34d11ad44fe0d68368a267188c5bb4b2380ea035254aca951645447e2488366a22f06840ce80e519392f267518bc917c542268448b5a892717cc2494bdd8b2a2f7288ac1150a7e065c24f84aca2272c9c26b8b40a223169c2bf42538452094a803d00709b21394590506d8c3e189c47e4101936e0402810c3c917bd3b26836902104a23b22873c08721cd409e81390711dae093c8165027a04e092c1288ecea04f3af4126902693570d3c1a689aaa1fb490c0364b5796ae0672876c2290661032605a80c88f0701143c150eb839609124d6c161028226b2873c397006943961cb8d8508113f7606c81348697402c7298f4f06963f72871c263071243561428246a19b187c5bb50cb94ce269a863d0f300d90e761ce8408954f0c0417e81a902912a5655384e715293a7e05a8e9e9fbf16547ef50c388ea316a85ecfc706ea3ea2851d0a31415422658d8349159137fe6c2840c952f01fc2258dfe952b2a5454b84e31531417e82f9088a1532b741148b589e27203c0ac44dd89ba3c4a853c30101de1772533ca1f0452299a851cc1104522c6a65fc5f3197d42862c185a70479042e0858034a13f274c27189d0a13b0aac1568034a1270abc84950959a3e16c239ac0590e6927e64ea89f909c22792849c2b10069423622a847c9207451403648ff91fe138c481508995b60d4c5484bc98a1e2f22840cb170b262c4a83bc12105ad41962f9849505621772831c4850a2244fa5bbd06520c62dda839c5f3228121660518858a0d7050417d506982260b5a833c5db05f92cde47e8947061e2352591cb371555292e5258b27167613845a54a4b949613942718b22a0cb2e1c5e184e11801418e27284e316f124b684d908106ea3ffa491c37106e63fe2490c34911dd244e490892d0a22248a432c86512254186499850b12552a0e56783531505417e1a7834d14f941760a28c3ea08f039c07485dca08b16242fe861094eb0a8414f8a74a06f070c0b84bdd8bca2f72817c589068617f480fc5010c2140762c485fd0a024412806c91f1212135c49550099652137c5a15001a00224725d3c4750a89) (q (ReplayFast.packedGroup 6 0x363c1b4495995a20d941908de31b1e17042e4860506d2307c144828d060216c409d80f70c1218142f0816300e6086c13190c315ea25d40ba83f5131e0c3c4ac4de39b1e17042e491411bc30a241b44d8f8c0e34f60d6853e986f2b442ef8d3d17ea2da424e8d8f1b1635a48d3821d0dfa30dc32792209a7b181c2ef8ba7076d2fd65fa8d8b1ad20f8410e8c3697eb0f641f38d6b043a30ea5dac15b043a0572568cd2f0c1238ba0e9cd3d03a635a24cac5c10b8e133c0a082e68133026430391288c5317842ef884913f207845dc8ad117e902666f0807501ee058c2f085df1092181c3048629176a2fd424e80fd132a068404b8099043227e41db81e11a0d18a62ef86091c5e18a4525415f8642057a6f0c5df0c1238bc3138a4a9b5f24d431089469b4f18241c44da391a6078449c4d5b8b82171c03184ce9a37188c5ef4cbb8092466a4bac5df0bc22cd451480fd12e9244e4899061126d31661fb8fa698ab0a84114833693db177c1a189ec95c3177c17e83010352429c3ed814895bf0d1c198476f803a1dba56bc05501592a1e543803486070dd41398302936b17cc0a084ce935b036476d49718a0a47624b6c04d22b1236e02b8c5a82e3112c2b58170915b431c1cb806c8c87120c2a583ad0ab20fdc32148ab8d9a13f4454c05d095522761a982a306610b2e44e82cb030a3e82453c62908d52296213805518b5228628284b0913f0c644da489d830e0b2a431c8a511620c3445048218c3e23f23efc5cf20cd1efe5aa8ad706a62a321acc44f06b118d625d8fdc8b5f08a456f83f715c115b6143824689d7140c25943f587ea32ec0c38c5487eb06140c08c5887e70fcc0c281811d5d0fce75081871f490f3e7428f0b03063c6a1c1cf0503063c5a165ceab03023a720e9c3d90722070c22783ce837722143f381e10fe9040633686ba811b0fcc87e84eb03a60404165836f0a5606ec347868d24360fcc31a856d0b5e177c27e853f0d16460c1f5808d00ba30cc882838311b6049444e802f23c6022481383f51c3e0f8481443f5849a369c1f09022870716bc27e85df220a30cc27581d302020b2c1b7852b03761a3c346921b07e618d42b6853f0d16460c1f5808d00ba0e8c1c1830706520494451889f005e170c11e82450d8a0a1c2be86a51eea22b21c1c161071604940178652811b010c046824907f601e43df838307ea381c71d8e390c7a03741ca8cc91c511efe7c18df307c23e02357c02d077516be27e85af0a891a6e01c808c8c7f187c49d456d89fa14fc044856c8c771f7c3ee4635859613ac46d81d309fa14fc04488a70adb0cf414b81a716ad0fe61cb83ba87e713f40808545078b108c7454383808601a2165c4fd020214fc2a281d309d602241b7852b03761a3c34691ef2306486c1c1852305950e0e0d580e300ba054c4b68317024a458414b42cb871613f42a283830a7e06ac071806308aa129c02e85df071a0cf419c833b024a1abc70582cb078a0d7c146828910c60acc25a8035039e45e41fa83f31c450fd602183fb1b4602321f9ce1b1c4e331471043c58a7e06ac031854508aa03344d68e9e859702c43d3814105950e0e301852300da18ec1c64297867a06720f4c1d70479040627581d30112451c0f484990a560dbc0808383240e06ec347866b0f7e13f429f8d5b052e37b21c1c52b06de07a402081d30c6a06ea0f4c4fd03d21512111c4591a3507a627581d30112451c90388a70112451c6ad84eb240e02248a381d300f20dbc27e852b12e206dc347868d0d16486c0f48de70072023c046853f0492104c27e8455052e12b477a839d01ba3d4c45583f507e618cc8f681bd044609b411e8f3483d3074c27586cd240e02248a381e903ce0a5c1c141e983a614ac01c81e8870737ac6f084bb11510a5e36684fd035612b4248814883cf13f429f41d382fe060c0c3829703a6079c6ad8f0b07c23c1a0f3c1d309d605fc0c181871ab6378a0f2c39b0775074e2ef84fd09d605fc0c184ef078a14fc253805d068e0dbc1d1852b07d636bc19c833b0706380c03180e3024a3824703863f0d5e382c70281d321ce383c8f18e0104de0a4435c869b00860fe40e0823f03ca079c2b68201104215620e9c1d3039e087a705c1d70ca51abe0d682f7098e1aba701c17f07d601740c18161024a00bc3298e031c1300e431a81b89c07381c70281b90c7e09bc8dd86929b5f13f40bf85df22ea13ac0c184ef0eed0f161e2838a9ab713f429f817709590f1627e853f052e061c0c1817f09d613f41e284ad02ee25c67838de307c23c2a1e2c17f07d6017414b84eb02fe060c1c4833906de36bc29580d701c601e44b881b90d1e19b48c191c9026a356c25d83c51fb23f1c13982a69ab745e470649719bda3d9c1f08f6489df1eec2364297a4160a5c08d8f02852f0a5c306917509fa482c29f818309d614ac24c84ef07120e3431d89711bda3d9c907864b0cf613a425a8fb692e30a5c306838d241601740bf80e51b5d13be905805d02fe13ac1b7852b093204c427780e5024a236e19481608def12ec27444ef830648340dc868f23061bdc90784e909763832165c1ab06be3dfc4bd429786de14ac4b884ef09fa13ac0c1920b0a7e05fc2ef83eb08da4414308836f0a5638241a381b90d261af414b838b1c0e09341288e051c0218f41658e031bda) (ReplayFast.packedGroup 6 0x86c73886a31ce604cc64881a51cf604e47bf413399d637343518e7302660b7c7bf4ceb99d639fa7d3ce7304e239da675cceb1cf60694736807b035a3a1c0d48e6b0d4639cc22684bf1a9239da675ce771f4e39ac73781ab1d0e0dd46758fa71cd6068c736807b03563a1c3518e7304fa1a2c8f68fb7889a39fa7d3c6a31f4b39cc1198e768d471a8c73b4ceb99d606e2351cfa10d460dec73746a38d461ae48c18fa499d714bc74246a38d46083c73886311cea09bc6754fa59db6083c8d18e708d47083c7388e77042a373401e82d900d219148d986a31cf63e6c7d0c2131cf11a8e0d481a50d4639aa7cdc37104e624f4124824b0c7a39d27c0c20f1ce13dfe10e8e789eeb084c73946a3a29239b2101c1a9029d04e616e81bf04fa07f4351923322021dd40048132801f0b8c09c8775184e48cc00782028273002400581389edf09b414482851ce639d47488e7105c2442c753474584de092c3a2893c9deb12d425f8ef489a3110c2684f658ad2091a539c1410276019c05a8a729d47187c7514f5384e647b279ac1751cd93c5e03e82790ee9321e1cc8c8682d705ac73b4f0f83560522782c21b1ce105ae766807f087e47b435a8ecd043a05ac73c4ecd84e23b3274ec2710882117422d8e871d0201fc3ba91ef1c663a7277dce33007a01ac322917f114e3a2422e845b1d0e3a0474ece9d234d3bd60a78e6a9c77113471d8e869db708546e64ecd842a39ca757c4bb1d093aae143845b0af2102c01982469d4f092c14a4e9d896e3a1274dc07d24093a467318e8d84363732731c27f07be0d6271dc44708823a047418087052538e692d8e6a914f39dc13a83df06b239cc220820f1ce200f4035864d0c9e1af434c88a7053138ce1ee8e849c530554713cdcd19530f847424c2ba3de460c6544b6b8ac20e4422783d4962b30ac1004a2d945a394c1ef90c4945b0f5c1ed8e6291ff2dac47f8a2d09ce245a545c2cf227a016c09348598b1a216253ccd8d01fa36523dfc7bf162a0d245614a77957a2d441a48b0e935726ac545835315a926ae1a7834d14ed24863df834f069a29e247ec9ab13660d244e048e591ae248447e48d791ae2392711d05f211138866f28e1f8c3e387631289fa9c37386c127824b1d21386e746824d1edd383e59d897d01fa28d2660ccc1123d38368498c3c925b248c4964e0ba2020052704c4410a6e0f742354c37986e36f2703c0550259381602e812c88cf1054233475187d21d44235459f872e0ef213dc27b0b3d380e00883cc91b3069c8c348d791ae2362660ccc111a937ce06991729bab2ab457983491679374e0b491309ba33e5c16944298852088a539c16314e6056a40bc48109b212821e7c229010e0204042808301163b3474d83f702d2205a1bbc377079d33663128cd88e63020404287309b37163c8744d93811610823d3c33b0f4d20c64188efa966b3a9c7cd81851e1d201e223880682cf059c33c4a8995122cd46e8824b1ba92cd6126824f1c3d1b2e3658b349a23021c042878e99b7060c0da4b35a3e61e9a365c31d0d952a266e98e1d04a238ca4bac11518ed216619f81ef04c5210e30f8bd68f6b182407b8307071a381c421830f0132366c15c830b10b225d42ef8b35167e2c841d58d151b2e182430381a100ae177c2f083b7077a31dc01987b490b31824183838d1c0a380c3128a889087381c15c8d9b060e03dc30386090bbe18142f08df3071a2d045a78b3b1c0a03f45a5897d03422c9c1d58e0319b6015c4218d9318a60ef401987b510b20eda421c6090c0e068402b85df071a2cec5a78b27075617842318b3118ee1ed410d802f0066056440783bd1085336e6888cda9be702646f94e079c0a17846c64e058c0e1512701c5c10b9245040a0821502b1380630f8a409b3738041838609071a366a700c609060e02641c688fb1be733cc1bd8d5e9bdb23ec6f3c623128d369e0fc821e9b3717848ab4d5b90461e9a683c61f168530de1ef8da897eb187c5dd4ad1884221c42af48c38b760aea1abd17f0e6502665688099093a0d5c30f8ad1013212741ab84e512110d5e2ef88c306ad1bce37991a686af24a4303893506ae15142ef8475076e16b46cf4357928e0d5c3e2c62311f50d5e2c883570f8a181c2e286050b6214fc6d3847b0a3a325c49f857f0b26250a568c0990bbe247c2ef861f123928368b58558932b07843f7495981ee058a4a6c42f076d1bb68bf86ec83a710bc57c40998c1238bc56880990c0e25646ad899506ae253406681d30a7d22de45b8a0d15560c2459d494d8c0e0fd628e853e86af181c28d84730a79074e56881d306ae30dc30385ad0a890d5e2e286052221074e0e9835712b22b4428d851d01ee181c2e286090bbe18142f082870b6211d41db8bb522c2066c61b857d046e08ec204836b003e0fd40fb8d9b129a22dc5fa8980929b12742728c691aae341c128894c986f03dc303860915a218142d889590a3a2ed48b0819b08ea30dc1838163085a0fd46df4c378c0a16c44ac8ad11c7a03dc30386090a3a2ed48b0819b0bbe11d41db8c3717ea187c2ef85e116ce28fc07e89849bc714fc7f085449b1f189c803495992b2187c2ef911292b3177c5ef914b17590d5e2e085c9040e0d5a0e9cad10bbe18141b2832112b2363c1428289051a16c46908d771ad611d41db81d29b1f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ca11ac35901e239cc04d8e6b0862035c14682871cf639d4171897281e303c47438235050639d403e8431013639ac06580d70266145c5884235813639ac21880d7005e0d6411a8e8906ba1d741044235846a08546e683cb914e39fa1acce7f01363abc735423581e23a1c73f809b1cd6008c01481331d06115406680d31b9a3abc73f809b1cd610c406b8b110eb601fc1ed80f39d02148c73e40f181de39b411a80f105b21bec73a807d06b103c61e58e73046a0a2404d8e6b1cfe12fc0778e6d01e603c421880d7005e31446278c2700fa01fc73a8e8103a208242bd82f50bb908d673d83d51cfe035c04d8e6b046a46ac8e483cb1ce612fc0778e6d01e210c40178c271e2e39d4141835d04123a2461e861b10d10f561e58f74846b0f2c11a8e7286bb00bc03e807f1cea0d7474043cb813639ac73f84bf086200bc14d85611d120d6403e807f1cea3a041e1c28706bb15e41234359813639ac2188e7f097e0be606b8b1085370a6c8fa83d481df026c73582f91ce60d641718e7b05b203bc099836c86b339dc07782f91ce639fc04d8e6b06ba39ec1ac8e3b101637321aec0ef05f239cc1ac8e7f013639ac0118029026610f422080cd1d06034c09dc2331b9903be0778e8905f239cc04d816522ba39ac73f813301960a3473d82e306b2113474391c70a5103be73f844f05f239cc03d84310e4613c473b813b016603bc6e642f982ca0d7404d8e6b05f20a2473d817306b10be603d809b1cd610c40b2835d1cfe035c017820905b20be21aece7f0136008c014802f026610f4227844d1d123a1c1458209019a0ac407a84951d3d0d6673f809b1cd601ec06b843105f33abc6134235813639ac0b9c2dd1f410536035800503f903b617181fc813739fc04d80ed1d120a2c739814d050e39d473b828d1cf6260c16d8e7905b203ac736832d043239c4130824b11fa08fa0a6c09b01da3a241458e7301d639b41468e7b050e39d419681c3019601ec21880310d3e48cc4dd8775046a111c2b4814c81db03b473b414d9b423a02076c0ed1ce603ac736809b051239ec1418e75065a05341ba8e6e829b08fc7c0413b8ac234d478240ef800a46ba076c13b013603ac736807b08621c8c35e84f101da39ec3858e6e81db0a1473a81c3016639fa057cca906b1026e73f809b1d1204cc0a68e7b015e39cc0758e6d00f610c42b0844f23f5026e01480230266026c066814d1cf602bc73980eb1cda01ec07780ed0862314462782f902e60f2c2ee857706da0d7473a4173826605340b98e7a85f3026c0a692091cf505ce17b836c813702bc739809b1cea10f40a68e7b01d639b403d84310266168204dc0eb1cda01ec218843d015e39cc332809b02e600bc1238e89087a01ec21887230d2215a473f85610b3905ce21e802f08ba116c73f8e871d0213cc1ca871e829b03ac736807b0862035c017814d078619fc228843d08ba116c3328e7f1d0e3a0404d84f302e60e5419682f9080111460a6856d01d639b40578e7301da03bc0148023026603341e585a90266314462785690d7617742bb84508d77131c294456d829a03ac736807b086202bc739803101da03bc0148023026603341e5866501360f0c33f80d7005e3a1c2b68e8109e605cc1968e75048e15a420083951cfd15b67368da10ad215e4228d0371ce90f2e1e58fb71d0d0f2e0998c51189e39fc2208e830796111c74043cb88f211ec68685dd098e149a1e1c4310d7639bc9448e7685f315a41238e74829b3a240758e6d015e39cc03d843102761dd48f7814d096a39fc2b08f1907a905360758e6d00f610c40578e7302761c8c348814d1d0e0be42b08e7e85f3186c21884510ad20be20a6c0af1ce603ac736807b027639fc2b0814d078639e20a6c0af1ce615840758e6d00f610c43ba918323de0f2c0a681551c5246e46e643cb815e39cc2b080eb1cda01ec21891f885f302bc7398431005e091c73a8e9b0277113c73f40af9cfe03ac7368edb05e639ec1778e7901da03bc6288c4f05f2177416c807b08623d94744813b1d06110439180af07960dc473b43cb805e4a5473a85770ad904ee0758e6d1db60b641798e7b05de39e473f8f651d1204ec0a1807b0862008c014813308ae39bc066837301a63df46e688f911e60f2c1e492909ecb01ec218802f089e1c8c05786bd1cde39dc8d0837304924a5411e8e749db700bc104471f9eca1002351cceb235d10c6136802f1f4e082415882d90d463a242188fa718a2313c73b826f04e639d473d857705e60bd42ee8e6b01e639b476d871f19d700f47c04c91807a459a218c4311d121a8e13a8e7688633e9c13680d7005e1a8c22b845d08b63a0c73f8e871d02082416c8e33086239ac25f91ab2206469a218c02f1f4e09b41048c51189e03bc17c82f31cf6462421846a384da16a2218c2791ce906a673b821b1ce239fc7668215043a39cc73c81a9054f16b474441a99cde0dec0df92010165067e037864f0d321c4209cc3d7111504ce3518e731cee09c43518e73033e3a1c7db813900f6002473681a3034a39ac73d813305c606a20cfc19f035639aa0cfc1a71cda06b473d86a31ce60b8c0cf81a9a2da39ec3518e7319d6373410d84311ce104e66758dcd043639c41538723220213c40d481391cd506a63518e73035239ec10e8e7905b6037a09ccceb1b9a) (ReplayFast.packedGroup 6 0x58a467c5df18c5230e3e68726915f15242b1417382e64322453c0fd094921f607e818890d7156c413879890d32fcc0b489a490cb28ac8ad431b8636478408b913c901f2cf407e897e901721947928916900f140c25546918d22386c747479985420afa2b7c3f71a1215ba3c7c96d02b11d760f0874d0d821d6e756855a8e8b07843a686c10e83230c2ad473786a21e3a385c28d035a1c2c19e91648e3f0c7c1c6470b851a44fa37ec44115d51aee2a485f10b7d1a9e1508ae28d4717c4396869d10f907d622c81f48d3f3d2479f8ef71bd608cc79646918112386c7b682511ef119fe00e802f024d18e602e88128c3722bc48d80fd119d071e07e81c689d301644094357889a14bc25b83cd06ae13a211fc375065a08fa2d0c07b03823b140b6459d88a610222bdc77b136e1d9a2bbc0db191d0ff622483fc8ae3067402a819a8adb01fc4034517875a3d42237c0e919ed1146190820706be41aa218c32709fa046c25685db091e12446e844018ae21d0419843f580aa36e21eac055014d0f463128b9886bb284c1ae43cb979230021aecb6114b50b26019823d048a0a1c1644359864e41a2181cf5d0ab507fe0ff85fa85f3162c86f42f38b1a07c413542ef8bfa317a175c5a710d50a961da82a485c70ce48e0805b23850b86154831b022e0b4a16ac2a9063630a2153c34303350a0e30783f4846b0aa418d907283ff178c2f28bec83fb0cfc0f7889e83eb0e5c6d041e58062007c09241bd8c1e0e1a0dbc1a71ea906ce0d383668353173c2ed82fe832308a47644173945a0f9472e416b8b0a07942be414f8542078462a82290f2e061415f414d8bc245a20a3d26106d104ee88691d4826f0d0460e413389b23602079c165178d03c603383ee81df07d409182d481db10e4059c0d1014902be07291bc8137235c472834f06a6239a037c1870605004e171845e801f0cf41c4400d884e316c00f8d8280170ce48e140098856335a002c00d000a02bc73b80d504ea0a9a002c0051cfe004c735800d0882113c2268e831d12026c7434005800a39cc004800d0d463732004c00f026601ec09b40059cee00241b78737001a3734034800100090026004800b000b39dc0098e6b001a37348f68775235e35243229233000a01bc0ff83c91cfd002e0098e6b001a373403e807b1cea39b40d991da8013004c735800d1b9a39ec7d2800d1b9a33ac0068dcd235e39ec0098e6b0002002400580b31ce203bc32291b3233a03b4739820b159639e2077c00d00d23732059c0131cf600346e680b31c7239ca059ce7b001a373400480131cd605cc64840139cfe39dc0778e7304e2053425a80f10c8a45fc8ce813b01e602cc0ff801307a103ce00680d5015d03c60068dcd1d0a0f8403740ef9cee03bc099800f028e0bbc73c82f31cf6083c738800d1f363732077ce7f1cee02bc0068dcd01de082c7428e7101e6468a077c14d0282053c743800d1b9a39dc05780b7026603bc73d820f0c6203c473840ef889a02bc05b800d01de37320a7c00d001e203a0a6c00d1b9a003c0998149029e29cc057c0af1cfd02ce2b082a6815f02cc74182a7001a373473b814d1ce609c405740b39cee05347398271001a37340998e6301660f7c2208e8902d639d40428287019a1e64948416b829a39cc03e8441001a37341ef8e7704e24a420a6c00d1b9a05341458e8902d60f2c741416b9cfe06440b585231d0106460a682891cf60a0c73a826d1cee00346e68e7d007e0f6c0068dcd0426083c0358e791ce219341b8824b237505360328133029a3a0c8e98e8102d739fc0068dcd1952111c03f814d1d0639dc0068dcd0b5a3a2413a8ceb11c1053673f8e77041e39c40068dcd007a49fc32686bd02d6053473a416b84de3a9a0a6c065001a37340998efb235104ee0068e2681bf104c1db400d9cde003473582150436087473b8e731ce239e4766837b05be480406f413786ce39b2006c1a91d0639dc73f8f7f1c6639bc1bd844102763b3409b800d231904ee73785371d0904de737837b02d63a0400781371cfa018402990e7037a11047668133242647bc91983cd096a053c16c821503fa39ca09bc39107ae39bc2208ecd1d0a14dc09b8e7906f618e40dc41379cde003c0998155029248f425a8e7b079a0dd437c91ef0cda1dd40db807b02fe3cd2059ce7f1ce604dc73881bf1d3a3a2473180b31b9a48cc35c8e6f22ee0dec7bf413784e210f400781331d223a2422d845d1d023a1c03f83951c661c8c8f6877509e219148f783cd1dea0b640a68e8c81e7082c738864d0d7a03cc73d81371cd60bbc09d41378c8a03cc73d820b1ce2193435e91b302760b6409b84bb1cfd04ee3188e750cae39ba079c0b7041639c409982eb0c6203c63a28e7481df18c40c88e75250e39c204dcdcd01de026c73b40ef81de021c74084471cfd026e04d813300ca39cc405823305b20db473d40ef9b9a39dc04d8133165a10f4099852481370a2c1468e73046639ea007c1330052008c018809b1cd639fc0778e6d001e10f4227844d088e11047448e871d023a0c204837f08de0a2c1468e731cee39ec0d4813a801f003c0788e8906ba0d6404d8e6b08620be2078ce7f01e239cc2b0835908620a6a007c35901e239cc73f809b1cd610c411a8e890ac2003c73d82851cee39d47b782e11d061a9c37e8cc516d6)) (q (ReplayFast.packedGroup 6 0xcfc19d824901020dac12e825f1c0e074c068802301ae0334136816702ae48ac03d8f8b217641e481990b315da0e4c0e0803d0ef1059e03d9071205a42448458f830382382c576415786ea06e449e868f1ee205568e48aec80c70cec0a0815306ca00147a4825d04be08fa00ac06706860cec07b80db0076056c031814105ce0d9400a818102e21a3c3469183232e01ac1df81551dc642e40e983db21650556451816712fd005603d90111d660d0c1b5825d04be074c06880cd04da404c7fa8fed20160e4c22381c10cf1004e01b80f90a5612d40ab80150026440457682b2802b14ac07c803702ae036c03d84b506761a3c346868b2392465c5768015030208440a0815506ca3774726825d02da38d2108c3431bfa3a541b5825f03a63e547b88f8f0726011c66482111eed004e29580f9006e055c00982b3802a05c60c081b4802b38640aa8f6a8027036c07b803700f603e42958343067604c40ad817105660dac12f81d3064208441b28013036a404c7f6801520150ace0b282b282e303dc0b2852b02e20ace7598377036905c607b813102b614ac1a1833b06d6097412f81d3064208441b2801302e206d47f64171838206fc8204157896a0acc57691c922021a3c0b8832b02ae377412e825f1c6a0704712432b800a097412f8f3903823c820b8c2b301ba01ec19581571e3605c40da432b868637741b5825f03a6398471280151ca505c603d816506860ddc1b5825f03a63d6c79080151e9d00de28d851d01f603e429584b5049200dc0b8818319b62b1c34780410072472457682b38566054c0ab8dfc85673bdc0aa8dea82e312d42958170838b44647024171811205940b88aed1ed605540a98e1906ee0e920b8c08902ca19bc0b8921b02ae085c1bb8ff907f63fb201bc4b506860cfc19d803702ba0584030804f01a604b4014803101ce033413e81c515da19d435e833b06ca09b41a18249056624b41488ff884fb17cc8c28e0c806f0cfc1a1833b0492050409e8365006e2194159827d20090ace0c18dbe806f3ffc0c18ac7006e01040968f4481f703e41a1833f067618243018249091a1b340f38c9b0212074c07d80630282131c17382b317da245c0eb826081f7326c29181e70d9a0fac29580fb02ae0cac7b38fa91fca3f4403f84b519a63f8c1b28865088e3f6416e83730a260d54536432b993614ac36681e70a4603ec0ab81d306563b74669836510ca09f4771432b8d9a055c29584b519a60d940e28aed23921a3c66d90051ffe219413ec61f20bd07161b28f8b1f123dac43283730306259c0b3c35312bd03ee0e984b501f6334c1b2816702e22bb46fe8f6b03060e920b8d1c922021a3c3258cdb22f238620b3ce951dde37747718eed15da111c8e48d7d1e2e3b1c3188ece81f705841f58f671fca01fc25a8cd31fc60d942238fd91aca084c7dc40f98a5612d41a1833f13d603e445586cd024a035c07180e501f63d9c7d4813523921a3c31181b881f703e41a1833f19220cec3078c9b0a8a074c36688ab024a038c66885f3117e0cac67240f999220d0c19f860f049204a462f851d0a36461c0b8806301f23c2c7ab807b0a8a0ddc1b5825d04be074c7ad8f391e423cfc7a78447072a09bc0e0804b02ce071207cc343230e0cfc13e832d02d23f8c19f834304fa0cb40b487b7230e04a4307854506ee0dac12e825f01a203341368fe51f823ec402381c101f2231c07d856c81f303e42b6432d922a03f446541718686317c28e9187067e04a464884b50676183c306817106ca0da460f82d904da0a342a2837706d61604196827d129e05a40c0892f1fea40642b59012865b3c2c77b8f631eb601ec06e844b184d05c662f851d0a36324430781710a8909f613e88c082e30d0c8c3833f025212d4306837701020dac12e825f03a6034434f80cd04da1ea41458581065a3c2c7a48f631e423d6c79c81c102e10cb64a78181200a404c7fa9019065a15ac475494f9ece3f9454b8fe88f531ea40098f671fb23f044a78fb8802701ec0c080db1ed640148098fed20163fcc1c9804700251ea678d8f0b1e9208fe7908f39047e3cfa34fc12900c201943d4869e93d7183c29f8c91096a0d0c19f860f0a3a461c2a288ef126605a44f58c9b025233047854c9b891a31824f5c09303a638441bb8ea50072017409280d701c627ac7b34c9186860cec6df4c8f8c4e3142631cd3b2269317e307853e98a3247445880fd11a523a636b833691470d341a4896484fb228c07e88e883a30744130427984fa09e481f47cf894a1f3c3cc4a778f9e0afa4d5c9ab14ed313e2e885c90baa176c8c04c3d8c422f7a60ecbc917e52fb6084811900692f76194914284f7112c13d4b998b0a47425b5c33d22c504e6220813881df0cfc0774b618a063e8a575c151221d2b8e25b91b4848706041214acb80ca46a2539c31f2395296e2c68d669157123445541d381a2074a516c4fd096528ae2c690e28bff17842ff4a138562429a508c585214126ee28091148ed3113c3b449b78bc62f724b9c58b1935246e5088f9f14ad245e02d913a8d37093434d48fd80b20e5c21583ba91f3069464b46b78b9e1ada0b9c173145a0f841ee83d91ca105ce0b988f907ce0f8c72d48f9a17e0fa4727417382e64302461c54909b2230a473c11b186923962c689ec9187230c88d48d7822a) (q (ReplayFast.packedGroup 6 0x3e5a3d9c0170f6521a600b8c9690bf005c59647e3802e1f8a066c017019900d600b8034909f005c86b48419946128a0a6c58f029920f633b85b082672c740998b208eb7078407e91350e4e1cac35286c90eb520ce27f8ba69063163c0518268905b0fdc427482b868e0cca3e6c16901163a5a3dbcb6708ee2dea3d4c5dd06a3005c1a8479d802e3efa3c7c58b21ed042e00b811d02151de60718148870f00f41e9432587220eba09bc32506720e1a06bc58b05cd009e09081370bb612b200bc027060e035c6a78323002d009e013883d0c3e21023b4c5db0b311d6622083cc8dcb176c258419783361f0c0cb46af8686028c2c7826a8d3f1c9c349c5490f99035e06b86928d2f16340a64693905a187c419414f8e961d5488686b30d92053a33cc4851ba519d619c8e2e83d315f42c1828703d118ae640878e8b431414259456f8c3e39122b6c56d106108ae216924b09fe08aa2b6cb35030e060474b456b8c120e32289c08b000913c611688ac8927229c07e8a768897401c5a084d716750e762ee845907390da605d836887f7060c41543bf89262a1a153cbed095d09de28082a681ff010407f423188f616c20e1c1c304ee08c21d2c243201a488214dc561089e0a6a1cdc63d065e0bf21b5c45b23250d56042879c865b409475d824d20550cae5e68bf6860b154c2aa8bec85cf177c3ac42bd89ca138c4e940ff81b6061407f42b3a2062bb214ec33f03de0b5a148c07d04de1dd213ec4dd120d098618c8c7e84bf0eb46db8d9c847f069c22c8367006243ca062c437018a10d2105c48502d215ba0e0c1770a9245aa0d4c2230a4614f20bbc54918b905c626d84850a161b920b6c3c90be218343a587530d3a1b544578df521a1004e19d80131a5d055e6818224827b02448eb920280c3424c01a85550fb5008e00c86ae80270d0c19f833b0026008c313806081cf116c204406181ee1b346878623178603f44d240238046004c09e834905460d0c19f80e71fb60c2415e86bf221a01847e940e78c4e004a011c0130046188c3138ac881af188c313889680cb147482e4023804605c4307833f068605040a1816d0d9a0cec29f813d02ae0cfc1a18141028605b436681c08047008c09e834306762fc40b48dbe804717cc1a1833f06763344265851d004617cc26785db0676132c28e80d700ca0c141b4828d183e146c11f847501ce0d0c0bb8cd1067e04a40d48f011e1a3bf47838eff0ed23c220d4c5f319a2070206bc5f3099e06a406b836880cb132c28e851b0be6133c11f847b1596081c0328b2d041609760408260847f176c19d860d04220c1410981a8842335d41b440238642008a031c98d09ca261a011c0630562008a0abc509166e22cc499891f02ae23520e0c01306860cfc64741718c46004a0b6c129115604920b3c031003e04b209ecc6b0025035e2f980d680c705040ae89db009e04b2011c0631851004e1a1833f06761824301813d11561b340b68167002605c4011401382da180c304860f06760cfc1a1813d0382059c2fc80128383326c1d186cd115625f45a38b5b02d205c429f8a9120be142492f80fb0db216e43808559169d059e301833b027a059c0b682110c12183c19f83430d9a03dc64d88ab0c1a0af435f910d252608fc4be81c1168d08fe15e86bf221a44ac30f897f169205a45e3853f0a8a0884284852309f213dc2c185b916b215ac62c84751665084614e829f05421f6c53641c196b605a4100905f02e34194669812482db04f464d88ab0c1e0e6c67d4167867e0cec41d413d827a317a0adc16922de449c43e413d80260cec09e8b3d16b61394594413d86762fc419d813d0906265a09ec33b132e04f407c850906860cfc19d8dbf0c3e05a4707847509ee2c9c598873b074e30520abc16909063e34112415582d2120c07d413d86764a12080c1550d1d03ee8978fd281f3183c2a240e7873a133a06bc4cf03520a2435b40138c1e004c2a240618c4621a201bc957061e258a011ca6d143a0c2c56d401380260d0c14191870a560cec7e3803700c2008c1bd8fa880c73784839406184da09cc1b48fd8804709240114037868603e41419187002600dc1908fd0806f0d0c141918700263f1c295833b06ca3f6485e824904e6008e0258fa88027183c009853e802b07ac0f88034802703ec07c852b096a0cec12480370026008c00a8edd1dae0dec0dc868f0d26472435e8aed1d2a05041b282e51dc5005607c80fb006e004c011851b0a3a14ac1a1833f06760924040836b04ba097c0e980d1002a018402680cd04da018c703815d02820d94496804b1e7e423c8439071205a422c06d804703020e442d0406384da12d401880d7027a0574073827d06ca24b40b3804b852204040dc402380f612d41a1833f04923acc1b5825d04be074c8098ff51fda402c0e0804b072600540118e0715d6035c7b5877915d9008e7ff807b1e36036c86c862b0d2d00560b08163027a381a009c0370a36147403d80fb01f214ac1a1833f002600540118eb31e360dac12e825f1c0e074c8098ff51fda035c80581c1007a32248d140238a5603e428e851b006e004c00a84b500c6008c74a8aed0cea472488084f10d1e192c0dc8ed70676468c1ba8ebd1dc6096410583651d9e217c763402381f2004c03380370a56147428d801500c6056c07d84b50686) (ReplayFast.packedGroup 6 0x23a44e283410336401c2fd87810e9a166c09983410bc2162c534901f06ca08fc03649c5a0da350c3c488e90bd2126480385fb0f021d342cd813314d2142463b89c709021dfc396861f16c504ce24c8b2519e204ca474c4990bd203dc08990070bf61e043a686c10f5637ec51747899a86140483685e90f122c7c1a0819b02ca289c59790070bf62b3c4e28781054623a2597c34119de10c258fd06d1a862c7c0cb9006963f17a43c48a270bf61e0436081971a91289e63b85a1200e3a4c51345a18a020d0c0d0809d18ee306467a85a0944f2c7c59c47898bd203dc08a8113144e1eac3648789200e17ea592cb39167e2c9478a8b2e963f2cac7f58b1e9b03187c6878ff110ed271e51489c71f8a2cfa24dc49b0fb1287614f8a1c8cb30f2432c4d7d857616dc2fd4d7581163b72627c58d016e313c13149c5959e08a44e24a1d854628726b2c61f1665358e64d8d2e9a932ce44e28f4d144d337e2c6826304d618c48f849f380ce369a34bc58d03de0cfc13584fd119e0d94036869713e513a62ed84e886731ee419c4b618ade370a3c7c4750f1d28ae2478b60832700e40c94a15867628aa2ffccdf0bfd27e618e838a91a3110446849df942a46fa15ec9f9213e0af427389de9a77163446741d180aa013c0e8821e92170eac1d4890a9a6b176c248848f10fa0b4a686c4e5123d2ba61d583a915d123ce26f88f29a1301e46c44d03868241da67dc61f17590da605e8368975b2eb45b884d916d12eb626f84e5175913a615584e9054a225a457c327112e22ba67bc48f0f3933ae427859899cb14048a380e5052d205e59f881716711ce62828738915f22bc017879c9993046c3664cc5829647a42488598840705845468202997f03f440b4bc5867638ba546c16301c60582195cbc506550e9627983a492430d0c04e82f28f7f24843df4a318066103a50aca1506160c345184a15951a0c3c50a411da152273a085c11d03e607b40854ca98bb60ab47fd44e39572138c556411d868227a416b811d112d042e1a0810b112e0b42651c0b7016a0db40074c978b721572648c6271a0d323e313861f15251aae355841e9913074c1354c878d9a31fe0f28b1c98bf163c173462b8a0a0cf489c8115034218ac0cd46978d2e2164954806c98bb14740f348f7861a23da62cc47b0fc52ea60948004838f0e9c0e3468192ca0a8434047d38c3e189455c435989be13945d44339864e17843e9834102260d642ea8338984f0c2c1868a2e983f25b40d04c15a08e049a5fbc49516d92fb618e89ca97c3189c7348cb0979b13f422e853c97871234032497b88f611cc4bd4b8192262e025c2c0d505d52e067798e671f3236ac7f34b73827e0bea5b6c5f3197d11c623c8471019921de313887695170aa45458b65a24a419259dc01b01512cd630f862517f50cae1958be0965b15c4054829683b307642c04b27933627fc0458b9c9427015413544e98246284a1dac503076a12b425583b311f10ed6281848f109e23e41da84b2886b10d4274843696432db426c8b64915322a42564b1d91560eec64d4ae79256136448f4ac9835a0332553c0e502f52a6e0a390c6950f0c5c8ee4a778bfa0182497c92f0449284e087803493770ac48af48db94c20c3c5a848ad8c3e266a381ca13154d1b0e1b080cc8d03120407e8a7709410b860f982e08b5f04dc5c38a990a3616bc720898515ca2e1c5bd868116e60a8c1a9816924be1b74343808d16de14442429130811b1b3464d80f701191a064c28b670d022dca341c3071a9d1a0615185ef02d2120c92f86d90e0615245bf4675a21a1e2a2d7c1370a360cf471789068a3704dc7d74339855a236a09bc137067226ec185861f0646290219cc1370c3e2a6c1868b28826f187c09b4189868e21d209bc9bb13d62a1c57381372212177c57382a3130e13f40c483470cea2dc43668ac9193603dc29f8b750a12146c456808d0d061a04361912b221a2e0427c833714820ce434b82ef05f2275c2d78b848ceb06241a3898716fa2b9c48481e70cea142443a8a4116ea275c0b484851f1a3d320c4c98715ce2c743668ac9193603dc7e986dd0d0e02360c4808d03192c76573898716e2079c2848b7502d2121407d4137a2122da44c38b7d121220cc5af83ad163a0d1c09b88751482275c07e8d38963b2b247e986d90d86479c33a8a40959305a45ba4a978c3e4422543c9eb0c3e479448448db8a022bd40d782f911b625b4789854093d7187c4f54a6d8b1a0d0c13149eb8c4e2ca24e9c3430146141c0ce414d89fe05324ddc61f153525c630f8b7c92cf14040cd926b02b909160eb82448ae7152c36c86db0e020bb4369855d0f2e10642b947ff82d212143ff495f853e1fba4abc5df2241253e194838a927b11fc8ef47ff9a121ffa497c1691f19245e42784ac906345ec007426186ce0a5a090c12104c1009e2828121004e16842cc805f19e9127e6b186d889270d0c41841978a0a26ec60c81150b42151429f8059085e127c0cb43558aba16ec2494017802e0d521dfc017077d0a9e00b82a6860b005c1824061802e018248ac017122d005600b801491f3005c5f648eb802e23e218dc01706351cde00b87368863005c218446f802e11ba175c01705d5232e00b91d2918f005c64348c1802e25c2457c01723c1228e00b90e6912f005c84e487d802e)))) (q (q (ReplayFast.packedGroup 6 0x66c42c81a0848b0c8c1b28117189e14042f082ef02260ce41678d030bb617542e881af05f2091471183e508ef0edc28d90010f5d0f9608b8c4f0a020b3c2ea8d030ba20c8c2f082ef0226388c17c901f035e176c1b2833907ca218c4cb82cf0bb617842ea85d1048a340c1918113076e146c23b903120ea42bc2d587a3193e420a42cc0a9016a0d9a3d6cdf30a891e8e85a907b075613a23b4d08116351cfe2a4856318de156a274cbc1138e2bc2202c55305930b24202437d8aa628421a4c21b02e50b5e10d8160846f2d4c3118c0e8267187c7d64117822e45c42ea8c4f029a313c08b9171055607bc27481330b1a21641358237085a39520f4c7a30f5a2ee208bcc4f06460d9427481e90bc20b5c3f582f908ea045c2c588af00da044c2018af71c46492c22242d786460b5c43b8e3e85af0c8c28d84e9189e1da41db81e9015a0d941a482d7132e0eac76f90970436083c7239059210600e41be873e85af0d943b483b70a360d2416b8aa7132e36fc1d58c268693146c3df834d069e0d241d58cdd17e1218e0898e3e9007188c60447c9a1460a1e6df8623139a022c59841178ed207a455f87c9022e22bc0f68553050d0d3e71184e5069b3754541834d069e29c23b4c11b0ed107a60f98cbc822f17f416b82cf022e176c2e885d903d11ebe85987af20f11ef63d187b198e2329c60547af944e1e8c3d689e0850f161c4b582870af91eb61d383ab17351e8e1d483ab171507a62f08abf0b0e07a2389c5d71a22213a0d8c935036223ea34bcd1105d62a1229dc92d20663b8c82d908710061c4a274c4e9171201c429d821b11e914ee62784e91712034c8ba44e989d20c8c1b280830f621eb404d87af0f461ef43e38169061a3f22274cc1d0a760b442ea84e9189e178434b82f9076d1a5e191853b05ae146c16881f3112e17542748365189e178417c809b11ee4004859909b1216237a2acc1131bd914ee2748a231472156419184e914460d94627883308e619dc86386970136251429d8aa710c62ba6265900090c7218c84d49458bc21dda34bc4e912f247a407185db0ba23fea2acc32302e6146a1a4c5490ab205dc1d58ae9153a0d2459544e98646313c34b8c4f09d21da63b482d089d3313c27e810f18ae12ac27483230bc2251417781130ffd315e2ed8cf6928b043c62784fd064617842468c9b074613a47fd85d1059e077462b84cb0a120bbc08987c51289315e62e826489d30ecc27442db85b62a42627c3231a5d309e6618ede983b07bc66f48639006218a47bc031024e0b442e88ca891bf24e447b88de85cf17f41734a118b0a28442be416b914628440b54c199c9a0f6c85c47ff928622c4494893111da24e448787ff1175305662b8be8926f189449b4bcf9a220efa202c40512d52f2630f893697672e5c30f83d0972718845fc43cb97920f2c60e850b17bd2e2665b8077009e0b5a5b1cbb3074e2e4a4ecc3a90756276259fc3a907562e2258fcc9b07322c724a2c93b122223bc49988b3163e251259cc22912dd2cbe0d6836c953f189454f47398e7223fc316479b9ff600c487f43e58f3600c420743d7965e0f5c1ed83e5216d2cbe8588e4707be42b2592c7e30b6122d645a88ba964300c41de497192e22dea58fc1691f390f5e72483d71c952bbe8e784088f3b14a429f44dd925224c4288894684fb09f426e879c95ab140c21c4acf89fa441255fc087080a22ba143c28704792a162bf8581010e0d42524c05d182928ee712903b07be40e251cc05d077928be54b8e4285b728bc16d91991f110b6e16f82db1f1528be63a905a944f2f041d38ba2944700c400f812691eb23d416b4531890a14c250ec4550a7d1e7649a84db125113a6274879c93c32bbc11489e0938f08a44f243d380720f4a4e2c0cb157d14c61e4853092f30b3c168805b21f123a61d58f3b179d239e2a4825e8ebf1d343af87d91e563f3a2d0c1150b41044e0898c8e91370c3c542425386e2094a414c3ab1185205e2dc84a28227044c6a24269810a0204134480d9066350a3c4c50311cd190e24688068227044c26cc8331a5d044e31381131a8641b426c833919921e2226cc62709b2187c4328d8089b3189c6a184d90c3e190c3c4c61f132e2d446588b3317e2372c1d6848307ee1d2c3a9851722561b8471b8bb68c87140429f899716a22ccc284864317e113666a181131936079c2c682230026233c1acc36500d9044e313811282670c9c09985d522e10a7614e84e509be292214eca3b09b228e20abc3591641044e08988768267178419f858d053a07bc8b882f9022e09ac62780a68227187c0898b43047e27aa089c9970226350c2f4906d09fa046c25684b308fe0e8c0ab82a3026620a42184157901a10c2089c15702260c2c61388b7145208fc511411382ae044c44d8a2f12f22ce43c480fd0d8e1b8c40b489b82ae17a480389eb0bf61e0462689968f1328bc4bc91e71671055e0ab830b1a1d055e6a189eb09fa17a450e815701ee1664259847f07461e220abca1d09fa17a4474889b138a2cfc51784df02ae2b524e2c54b0ab2399431b489b8bd21d5435286c90f0a226a474c5e90d7e1dfc44dc7ab0bf6137c514478990ee04ce2a58a0c822741b46a1850102660c1c3c481130682066c640815c8f13454c099423f89be226a099cd430a0241b42f487890932) (q (ReplayFast.packedGroup 6 0x17cc5e7830105fa154c0a1836910f90e7689e860f04890cfe163913c86330bac2bf42e7877625a4451837c81eb0aa419182d5046a050419f8207020e125467e80f485a7083c03042c980c20c8c0ee8d8f0c3e21dc3138bf1132e0aae7a08b3283df0e9c1d5898880c316142fe820905520a1c2f08c2f113e27a430782c905ce07bc2f982d30246043c1558061010a02040438a850b5a10da169c5f3055227a444f8c2f0bc219fc16282c305a616b433f85f30c1e17f41ce80870aea0efc52480551f210b4e10385850afe16042d88479119605146c341ef85ce0b24104889f0c1e0aa414389e9185e161419181ef0246043c0a4834d06a208140ed82d319aa16b410f924b086d0bd628f8b8083df0b9c1648209113e183c154828713d230bc2c283230bc20bd421d81ef043d0bd630782f50b9a0c642ba85ad073b183c2c285fd086e2bfc02a8812863316141ce85b085eb288c24b867f058617f464985dd05ea16b421d88331f22202c925892d02e623c2173c209050e30bc15485fd06460c641738123021e1f6c6768350873f084489f905c86cb16142c0859d0b610b1615489e905890c661048287185e0b9c087812306460b240a483510552227c30785fd063200cc1028ae10b9e1e9218cc209050e30bc173810f02460c8c164814906a2227c3078713006a357450842e7850e082461782a913d20b2433f82c31446227c2c2832305ce16742d6858085cf183c17342c98412227c3078287185e0aa42c2832305c2046c083833f06320d3c1a8834d059208140ed8365073b11d4697436586ca33541de8afe86cb16142d8434f805a0ef48a8434d86a20b2401a433f85c217f415483230bc20b5411a8369040a0d441df4319850e0c8c104889f0c1e161418c802b006608142aa833f0b3a310a19fc585069a15f419f85a5064d0d3628a833e86330a1c1918209055230bc4f4889f0c1e0b8408d81070b0a0b0c18c8a84867f14f46a143279d3e14a43f18b72863316b4173c5451a850b0e31e865305860bea169c5b11be6087a0a4c0bb06d234440a4914e85a3473489e42c585520b1461742c781d22db2162c3010587109410f42ad8c1e180c30682ab0aae00d42ee84a722a10aae30683b3073e2b540598afe853715242b242878632082211ec58705cd082611e8027064e251c3118208847b189c104c027064e0c8c47d8027064e0c8c41041bf9936265a0d8c4e7179105d64678d2e822f2b741518a9281ff0eb46708d9c813706c44584027804e026c627860d0c1e0d0419f83e50412492c039807501fe11d487b859f018903fe10482150436009c19f834124960a1c191860f07ca313c1a6851b06ca0edc07f811303d20d3c84b8edf206241648418f47037e09c412890d90cc2480a07fc3e5076e082410d809b00e6009c19f83412496313c14385f506460d3428d83650c1a0ad408b85ad05360b4c2ec82ab055a15fc11e80c702ea03fc28d81e90586189c22542c386ca18bc6df429b8c1e180c30685e1058a041c542853f010a0d441ce857c822f0d9408b42098136313c14385f50646009c3078341067e0f941a6851b06ca183414d8475041215642d88d1f018a36141cb85a9077a0a2c0f9821e84130cfc301860d0bc20f5c168820903e60b0c16342d18c061784162863885370c8c1b283e5069a0b42143c02706820c8c1b2833f0c1a026c627828310660f941a682d1249601cc1db851b0436085414d811303d23b7c818908304a20a1a14dd24b076e146c1b282b5022e16b414d82d314f614ec23b80ff9dbe40c48418fd51e8e094407f429b876e146c1b28117249612d40838151025e2a14265853b010a217c136847720b242b414d90b488ef146c0f484e5132d0b4628d83b705a10d3e419853f03d20edc1f58edf2166330c4c784d713150a1e1438a0a869b146c1a68e23069e26ac30f83ab191e189c2f48add0f7e0a8c2a4865f09062fc2104c2d30bb20aac15682c91a2200d4039821f0c624444104443180660df21f2c09b07ca313c3f5843087cb026c08d80270c1e11dc01183e488ef046c25944038b3e43ea04dc09b04cb20cc627409b81360994013860f00460edc1f2cd350959026e2018323004e0d9419f83410a3634bc04d83e508ea045a1f2c09b07ca492c1b2821b08ee42cc76f9031210616ae12888b48ab311d41eb44778a3641b40f4440384ca009c30784b284cb009c1a084030876009c2018c4f058a0cfc301832304ca20cc3b74265821e01742f088a304ca17d41cc83bb0fd600d2132cc5d04ca33442e68a110ab110ee5118a388807313c013860f0f5a0c8c1f2c51b06ca026c1684339867212c40f681f30e250b461f282d118310b1e40982c7076d0f968568e4707c242ca19cc6e505a50b461f383d91c910b3e801908506f64262163c3bd0b9a0b22122c713096107be9258df30875045e6bc811721620f74856411787b20f8c85b410b80e6087a013cc4f1066313c08b85010bc20bbc12281ef0672042c875832306ca044c711802708ed042e1918117189e14042f082ef0226388c1b28339058e162c17c87eb08ea01b4222810b08061d3c57b42c78646313c122851b022e14042f082ef0226388c65781ef21d607741b28339076e07a483a84e9058e0b4407b81e910c61ef43a986e30946120c49842c783e607bc28082ad058e) (ReplayFast.packedGroup 6 0xb342728b7c88ef0eb41d48b6888df25740458a4688bb266c1668a6088972cfc5b1426184c20df221dc9010bf61e043a686c10ade354c6238aa9149a3d344f14439920217ec3c086c10c3e18943e98d8d16c23d344fd4437804e455a21aca1d0a890a9e24682a6880f334c19c43e58c3e0f5e49584df12110f3e30f9222877f2bcc5288bb11a9626321cfc80f146d0e766878997059a32c214ed007061e0a72065c0cb226d0e6e096816287070c748f941a18a0a047c0d04261a2f62cec130437d8a020cf459643698c3e24da1b2c54508e60b0a1a4c5271f0a11742d8434183ce4a948ba4327891a30d44548326867f187c45e43398d9a22ac246832796da0492130c50119ca098218dc31d043e3df40ac42f582820572170c61b177e0b2453242d58c4a2a5c26f8bd285a30c746a742cd81fa0b262da8ccd0bf50b1630f8a21148e26a44ae8a5902d21a12161c53f071606b429442ad94ba0c2c55c42878ff245e2025c27306ea012a132c1a7019908ee13183d5016e091a0fec61f03f7343448441f389ca07ea07dc35302d203ea0f6c5fd0f51076e1cc8146805b00ac01685568387260c50081c282d719dc2a2414992620fdc4874147839e2822093c169126104863128b948237016413540278646136401340f5a0422e1a030c20d067e01da013c32300c2046c143802703fa03d41a08121113e07740ba82ad1c7d046e1918d2f01ea0d042f0850105dd043e2ca810787921cfa07ac287004e046c08382a901ea41cc102820705a903d6030810f076e05d407a8323050e009c0fe81070be60aa41cd811b15ae288c207814881eb043c08d8287004e041c07a812703e60992093c323050e009c0fe81070be6043c08d80f5144619fc15482c505860d942d685850cfe288c161816b0bae081c56b85f3073e0bfc0718145084a049c00c8b8482370a1c01381fd185e041c89e860d021e0c8c03082c903b5043e0878287004e041c19182a90bc2051a087c287004e041c2f98323055217842fe8b1f1a5d041e030811b020e0a1c01381fd021e03dc1918e3f03da265c11d8e5710810ab63d8874b0d4208ee11b8d4517e236641fb8ddb21462c0a0f6ce3f1b320ea47d7411b850e009c030810703fa043c08d87fe821f041c143802703fa30bc89e860d0646018408781dba1d637c41db81751a5e052471e8c99081905d60f487b6829335145f88d9907ee3b9c3e4907c821f0a1c013810700c207f415682d0820f0a1c013832300c207f4087810703da1f5c0a482cd02ea0c6c1be83f1076e03dc7d781e9069211844cb8d991cae3b842514175804e07f416681ed0552288c4bc820f0b0a0c0417d85cd0ca605aa083c287004e07f40a4810f00c20c8c083801d003e013c16183b706ca16b40b98fae820f0a1c013889f0c1e18340fe810f076e052419180610fae05d4083835103b60b0c01a8a11150a101c7d78d2f04760854169c5ad02e508ee19385ad0a79076e013820505520c8c03087d702ea041c1a881db0476227c30782d3084a0bec89f853f1a5d0b4e1b4802682eb009c44f860f0c1a2a9c0fe8ad705b20c8c800867f1446049c16180e302d6453c3b8836500ee16b42a282f482d72bbc5084149850e009c617832300c237b4091c21b02c5043e14380270bfa0c8c15485e105a6043c08d812302920d442c282e102d60b340ba42e18bfa2b842ee82050e2505ae1438027113e183c0fe82d302460c8c08d810f02920d442e782e102d612aa170c76f09550b4e143802703fa44f4617860f03da07cc1738338858f022c56842ad911e1f7440d87e7108a0f3c437423393ca2e2c045898a84130fcc1c18004823b05a458440ff875a3d2a076c54901fd018603081fd041102fe76b8ddd1d8e3a541198ee2817700f493f40b389521842030c06104120aa41438323023a0b8407680b3005600b405d80bf0aae2a6c3ed40b38f12477428185f30b160aa42f082c70246043c1698df301660e7401983b3055a10e444f8d13041e490c17e439d806a21f41b4c205043d0b4e163810f0246140c8ee85f30b160aa419182d300660ecc1568f91113e0294107833f8ee20bf2169c5f305520c8c01a820505fa0b4c18042c794560da2076c11d10660824170811d0b160aa414380ed0f7227a46a0821b0e7103b6170811d0b1601841048287067e0b1c1a780ec858f1784300860f151503b62f982a90bc20b1c89e8c2f06d20e7430181f31a260e6407642c7944610ec1638d6100aa049a1cec5f30552178489e83690c06344c21a43698bc244f4617860316ca21f21a7c019069d0cfe1708209050e08d41028207067e0b5461742e1823a0b842818ba706d10b4669a82d0855b1784091810f05590da61918d42828f051c69742d3828a08420a3c5f319362f0c7618b1f028e01b208ec06106460824143811d23ba21dc30f86271a8a2f845998b2907520b4c6fb433f83da08d40a08207041a0b540ac42e180c20c8c4f588770c3e189c11fc9971a8a08fc5a142d58be60c8c17082d502820da489f846f09a50476030832313d60474169c61f0c4e2fc46a283f71665047630f88770c4e265c6a2811d18cd0b2610783be84cb0b3419f812680c3099403081ed03e60b2410482870b0a17f419182e7073a0b344678d4285930a1c104806105a60b241dfc1f303da17f415483230bc2))) (q (ReplayFast.packedGroup 6 0x189c30f80210bf2009c031825f932e2d542a4839f04bd0d2e30f802100c6009c59b433f875a128a144c1411f2630a4144913f09950a0e8c7847f0b3100860108282861b189c6b24021804e008217ac16909dd0b9e1d489ea84f7189c17340218c4e018c0c4827b05ea0cfc30f8add16b20a847ac89cf1a5e163418689eb080e00841d48b55168626dc8048658867f189c30f8add12fe2cf45ac8dcb104e45ba17ac62700c6209213dc6270bfa018c13d858905ea0c3630f8d2f119e004c4f5900916862d541d4816d02ed0bd6031861f05cf2cf41ce82e189ca27aa13dc0630c3e0d1417082e7146e0a8413d42e78bfa18945698585119d0b86031861f146e273c59e839f075a34e20c4c0630312350a14dc29b0616226a14dca29061a283a142c96101fa2a720c4c063004e454c0c442838c3e018c5fe427b96aa26544e7418980c6187c5fe8063026e009c69589010312189c1508b5502ee07043aa847f0d92089407b8599101d06266358adc818f161406382850631018e031856f03120cec30f80631c5e24da0c4c0630c3e0f4430f806303120dbc3128d9513f607840458b790752356412a874b0ea61d5434e86e10d661b2420f82571bde47fc35c86b524661bbc5fd898304f6179414d42458c4a29720fec6251b2a217415682cc8313009c6c680638312018c8e08bc51c5e29cc14183b7036207f417082450c3e2f5c5ce8b27180a2df45dd83c9074e3b92122c3b70c3e09145c68b8f16be20a45d04245975a11dc12282e7140a27c446189e685cf07840458eb485c32f1456b842d063509164c88955130e267c0b68d5883fb0b846ec418980c606241838d4f238207f417384950c7e0c1c122861f121222f44598911128224ac1e481e101163ada122c245118a137c4644245936e187c5208a4714aa091453283a907921d2c3a985490d3a1b542b389f307d90b9e03191c103fa04a41db900105ce33fc7a7890d12320e9c48242e7876e400430f8129198224244858f4e85c3187c19f41fd8312018c8e082d1190e18fc0fe861f03f60b2645e88b3123e1d6c49941fd8bf2187c6608a51148e239c532418980c64704168818914e60a0c0fe861f08f10a0e8ba81e7080e3f820fec1b1136e187c05f8bad1f9506c618e82f513b62fdc039812c831318fc03191c10312321c16889b70c3e0f5c05f8fca831318fc03182d1063a47040c483b70252187c66081fb1e3a3d0c16481e113b227420c4c06323822132078c0fd03c236ec6ac406381e21a0c03140f181e2018c01381b1031103c603181fd1c5e183441e82310b6211842fc894f138a009c03180f103ce06b430f8869204e26a418589b281e3253c717802700c6187c0788abd06162982078c027138a16bc18382e10dfe0b9c141836d10d20a24813821f13b203c2173c33f06160b9c4d9433f94aa291c5328a5108ee230a173c30b03c229fc556868115610b863a68c4d05c20c2c55641fd804e018c0c4c61f078d018e031819914b62f1417385ad0312151427e81fc83130b9c2c88901178a0cec2fd81890f021b5c360874d0f0a08842c680270c3e24ec170918b0f1643d44678cc10f5629fa173cbc50e9e0cec411858d1cb208c423983f503a60b9c43a822d050a21a44bd88cf035a2ba2173c36f0c5a233c1c486fb0b5e0d2c485863e851f232445c88dd124a134c49341ef895a22a425589690249074602d81d08323009c3ab414b83c215ca031c0270322018c0a581b1929e38bc30787a70a8a316429f414b8296009c0f740bf8e9a02fa0a5c14b004e06c42b7414b80c624042fd87810e9a009c147894f051a04dc0a5836c851f18fc0d8c9010bf61e043a6861f017f09143a280be80c7009c031819196c2187c3128d8d0fa627ec2698bfa817f281419f89d680c702fc1a3802706ee0ca4717860d0c1e1e9c09b89c5107a16c411884610362139429f8365035a217c30f88690512087c03980630d9a326c07b83a30ede0b9c162828f180e27fc0c88b0e851f0a3c69c875514662702031cbbb00c629445798bb113ce05a40f0917c8363240401385fb0f021d340d8814b835a079c30f814b05c231343a289e6836317ec3c286a9138a0ca4013836d0512087c03381b107de079c1d18c9b0a510dde480802703de17ec3c0874d026e187c49d82e10e8a281419fc17713b90b86013824586ee29920f7c1fd190e0f920d8c5fb0f021e1435483ef029627641d583a90e8a290a0a5c61f08ba2eea05fc1b10a4e06c44a7838b0712183c05f853f0a3a0f9205fc21d042604dc48080270bf61e043a681ef18ba02fc19f861f12760a3c3a283a9148d02fe48085fb0f0202d4055814b017e187c49d88bd0e8a11ba0f7c9010bf61e043a680270c3e0cfc49d82e10e8a0dda0a5d1eb029600bc00d8969048906c64a781ef004e04dc0d8843886ef009c523817714810a3e3ec8d53181907be0f784fd004e0e2430685b108e60a3c2948c7f18690a3e0f381ef929e009c0f788ff08762a5c312844a83df0e2401381290d9624041b7860d107a16c4118918708e60edc09b80cd0716084c10e828f044207f42fd837706961e040f786d70c3e0efa29dc61f148d149e1c4860d019216c21edc3db1b2d146e30f8cc089cf182c13544d383c2257a253c5910ec1125e2ef85fd0b122b3a24ac67722e911e64cd8a611776) (q (ReplayFast.packedGroup 6 0x1154161845113b60a4c4fc4213a2ea079c66984fd08aa0b0a108c05b03ed07262fc861f039205b404b86251e66363442e885b0eb627ea107c5930ec1072630f8d8d02da0c1c66981050c4a3ccc42d8bd3161605a424282a107160d1c19986df0d762fea0d0c205076905b60828307139504160139157004e17e404b81051a86334c313861f1a1e265c4e78bf110660784155415f8bc636ca082c80d004e05b44f58627020a187c0af899711862d0a0b6c0271a86025c183816d0342008427e828f18c212cc24788f9039204fe35b813f1bc5068627e8115183e235a0b6c0971a86065c1a2414b8452052c62a415f8c3e05b204ec09d0341025e18380970422057c6a7843682bf1634009802702822fdc8a1820f080e057c010826321c20c445348065002d083e12f89db042a41ca0afc58d0026009c0f8820f043641cc0af825f025908461838d4f1a8505b6532830f16a9025e0b683071396009c8ab816d060e272c04b816d12ea009c14e82110146104c124862d1b3631cc1438c448423086c357409782da479404b410587560ea4595409782da0d0c2c6892104ba350c108820f042a081c102826304d6025c12383430b1a48a480f85c50b8e097c2808213076e1f441838b99159604fc12282ff020a06b401a8543074211841f8861f0c4e27ac59987e116a908461a189210fa20c1c108823e84bf17542e4901e847f187c313823f13d508461a185010b1a084c4dd82ef06a2172418082fd027e084423d80c712f509760b681971a8505b6341802702da455a12cc13f02c105b626c816c848b04fc0ac416d804e05b414e861f0c4e097c599416d89b2163401081eb03e2086c6a1823d0c4e17e431688cf0c3e27ac5ac8b3316862d547f582e702d908f627e858d0bbe0bbc38982590b3212ac08490e500461cda117c08504b907f64198179813e350a05fc1f703961d8a04fc027013e0c1c4e58116813f045c05f809f02f2028c19e8a5b01ae46541174179822e02fc0fe811702f2027a117c21923e5027e08b80bf013e028c283829710ea1bec42342138b96328204fc0bf0b1608bc08b809f0a0e0cf41b7817f071a43341c489c5241216c41168219043a1ddc6228d15070e33ca0c9c1110581027e05f822f022e141c19e82ef06de05fc8f290cd1ae6357c10c8213043a34546998c45007a064c1388c730532027c35c918300d610141de823b87b636a2117c117017e07f653484750b1616c4385800e82e70e8c51640bf817e177c08b833d0a0a0bbc0b9858d11ca37fc0fe806c82e7045c05f817302f3177c19e850505de05e20b9c117017e177c19e850505de003c0b988e503fb08b44e2920882e7045c0078ca306fa069413040bf83fa045c8f283b7017e248409b8ca300ee05cc651847d138a21d20fec1fd017e045c00789cb23ca328c4e28219001e140419e8199142a23ac79141fd822e0cf405f87d123ca0da48f285fd0b1a0cf4280800f035e17145cc81fd16d6025c88b41fd8a02031c69e80cc82f3187c1228e1d03fa285a05fc901022e479430f80bf03f63f2a090c02710c9045e01381170c3e08bc31282ac822f009c0bc8d2f04fe04840bc81130b0e17f4480823b18be004c09b83110b222fc430f862716aa045c5a185490a6108ee0bc861f04f505e6013861f024208ec11e81790b1e0cec09085030bbe189442d861116161eec1448be482f305e4186823d03fa387a186c61f047a0912144c16908da0a1610e8cc6847b04848fb823b845e05e411d885d0c3e0a2411e885a850716443af423d853e17a42a591e7059a1b1435f86a5093618da0fecf590c4a29d20bcc61f024209fc2c781fd0a0608f44d185df163205e4882423d83fa09fc090833b047907f613f861f050a07f41178bfe83fb187c090828316ee07f2144c96509c60b34556428584fe22540908d8d050711d472c85a710ea2cbc534427f845e08ec30f8e1d03c20c3211dc851045f20cc090c027024107ce1d581f2824309fc11d822f00420774141829f06161fbc090428384fe08bc54f414f829e205213fc23b045e00840ee827f06162a8453785e50a9231c4435874b01ee0a0c142427f847608bc01081dd04fe0a7c3f7861f174109fe30f8aa4847714ec117c627045e454c117861f047600840ee8c8f053e1fbc5aa423b904a08be30f823b04fe08bc18583c70fa600840ee830b178a26cc04585af0752157c56887530bf2118437188a722ea2ab2117c8510042077450d83c7178a253c6f889a914420d1c04582a314820ea42af8ad10e961d4c2fc8461221a1b8c8ba833314a208bc0b283f3094909fe30f828904fd0c3631287d3053e0b163f78bfa851f1dbc8f14289804207741448ac31c261b1435285510abd0a263f782a1053e29fa13fc61f04760914532802103ba09fc2f28c710d4a1e142fd8a410752137c1448bc511a90a260108df105120ca40f3917511b2118416582c48513321c147427f8bca00840ee8c710d4a1e142fd8a4109ca294211dce990c3e08ec74c861f004207744b2829f057600840ee86c50d4a157c1d4898684770c2c4b2402180c6008443b41898512176c4da4067847609aa010c063061a187c010818900c60d941a585f70bf2334c173862705b227ac5a18b550a9205dc1e4874b0ea61a7436a85670ac643441f6827f08c2019c4dc8a3a86cb) (ReplayFast.packedGroup 6 0x47656b8162821716341a18197014611d40c984030f1d041e6dd855e820b268407e8bc081f32ef407e899c812f437488f407193ca03f44a94015810200640158083037607dc2b64005812e005400287c6802b0c1c00a8d4f060e001400a80711396009c04b80f918a2042c09d8105057222ec08e810682770c1c1c58014823b250c087c14f1161042e8e5838b06be05b423d917481f30c1c00a8d4f000a009c04b80f911a504168e589cb09fa0d7c01389a7147e068452283a9020903e6183801500e2001404b80f9137e07840858b17139625bc57281071c622bc2083cae5163603b457d8fdf0ed2041c589410b937e2c6c8e5858507162c4c1a3835f0bd605b43ae838d08f608c43c9860f0b221504284861c81f30c1c00a8005012e03e41c5834702161e6436286bf0d4a443410089cb004e043c0b4819113e9043e638899c8217078445d40f9860e005403880d5a3960e2c1af816d071a11ec07c409582d20802038c071002a001404b8307012a272c47f802718a204a45fb817b1e16353c0138c511b1a36546f28ea903c205a40878621163502560388005002a025c18389cb1016009c0948c510a3e0f2c7b0407180e2005404b83071396009c6a7810b1b1a285c6ca8de50c42053c5844071802a001404b8307012a03548e585030bbe461c177833b080a0e2c1af847102da01c4883811d195a29da08ec3cb04fa405c7f390cf1b2a3aa429c811c81ab005418391cb012a177c00a8005012e0c1c09f848d01aa353c00a835f012e009c6c68d95172e37940b69107187e17f400a836f012e0b643fd8547027505b62c280cd05d636140ec41418c1a0e3206ac307012e001400a8095027e06f406a413f84fa353c1e5851f004e36346ca8b971bca0784045903d1be23bca09dc08b03c2156c18187550d66375c8ff86b90da20c5206ac027064d025600a85df0a0a0cf4177407180e2025406a40ed804e03b2085ca0b18222694535814f163503b64e58338817f175c2ed8702802b001404b80270f8a2cda002c005010200a400c802b0106009c04b80bf002a207c5e287f510361f740dd81f70ada0a8407b812d10d60afc0f3886f0b721afc28481691e51005604b82d9017e0dbc18a86cf236600140408019010a00ac0138889104606ec0fb87e706c620fc8a4801502821a4205fc005012e1f5a00ac86710f61fd42a4881b054205c443740058216001404b8307017e2f140ac91e51c5e18348e28a7306be0054419802702ea04ec51f8b6f16fe2d744c280fd090203b209dc13f1aa61d4c3aa86e30d924474529898f01fa04ea00ac02716ce293c4f28af11316053c00a8bc10b2207642d882311195056601389cb0361053e0f0814e827f2f6c7eb88e8802b2ef452789e5002a2eaa09dc4a30b7a12044f740bf817e0c1c0c440bf812e3ebc04b8005132e009c1d582371a1e046405f8549056e135c79740bf823202fc47481328233346c5a0410b812e34bc0028027060e479442e810b067616348f983471b1a365407e8e43075604645fc8b09021e354c0ee874b0276098a08cc3ab0c421384607869f0949042e6c68d951bca03f40f0810f0c422e1c1d5810a821f2fe4584854910d5042e31084e10f9e2c6a05fcb8711d22f7a00ac1e1021d0016183800509fa08fc0028833060e001404b84fd19a602fc2c6810b002a1e7410a8258821711cc5e685b0802b042c08c859909220052085c027043e07740f581f1047a33ac42780f718c20e8c6cc82371a1e2fc46a28549105a21ac3b440bf800a0c1c05f8cd309fa085412c8de2817f334c05f84fd027d02fe05f81190216318208cccd3032e13f40138aeb0a7e151417d81ad1fc1042e013828f043d02fe27e85990966123c1dd807302c5005627e85990966123c00a810b0775001604b830705b20724697836f062a1b4435c80051a9e29cc0ac8503017e05b40d040bf8b1629cc08c8109060a2e6405f8075238a21a434b40bf869a08142c58027043e0e2c0e580bf06be2a1418c847101aa10ac1698e4282b304640138159015a334c1e5851f1bca36346ca8b97142e3aa40f0808b07ee3afc7788a3103ed056608c8585015a009c539836f19a60d241e58de51b1a36545cb81e101163afc76c81f7039647fc7684005812e0b64697836f062a19c432581c9060e05640028d4f0a0629cc0d0835f040e09120d0c58b08e242540d042458fbe1df20d0c58b08e203344b980c4800b353c002860d1c5d0566697809705b20dbc18a86710c961b4435c81c9060e353c5398585000a056403a82eb0b6211c40b6c35f238905662fe858519a606840ee83cb004e0dbc1c58159048a0bdc044805702da02fc23f83f11d5237946c684f50e7a0bb412b91ff0f2d0916539858507160d7c2388b850b6106860d0821e800b009c5398cd306920f2c6f28d8d1b2a2e5c0f0808b000a492c10d8ebe800b0c6c6f880052442377a107cb93181d03d607a8c0e839347946974191960a295c8aa8bee82db177c1528190820b29ac44a8a6314ce083a04bc1c9012e04140b680190056009c0fb881f0fd600820e4ccd9020905b66768105804e17e408281c9012e05b430f82c91099041630f80970392041412288bd11aa078418388ef054217dc4e58339125624cc2428c6d1281091630f89370393009c18381050392339c11fc53f0a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc21241b78446413a07cc0b50eda083c04740bb819e38ac82682ab007e01ac322864f23061a64069905122fe04e425a904308820aac233846b209e14ac0db8fb300f6345c1489057051240fa000c0d320a24154000852d20a5000682a904d00023b0403c80d320a2110c15580bb135e1dd438b82b708ca38ac20984170836413c825805307f102ee05d80d320a2110c155904304de40fc156871b0e3247bc90f921b0396413c1ca8417234e0ff425f80f91f65072e0699051057e024480d81cb07850afe209841b06d60e5c82540bba0ae02ec82142b78556460c90740bb80f2034c82882ab04ea13447f74001a09a4154000904f019e38ac069905120aa0aac15b80bb20950ade221803f1a5102ee82783952086034c8288443055602ec81f829123de0f3412dc4b720a502ee02c80cf01a6414415b80bb04b6081a05dce2b0176406a000c001056f193c34c82b68003034c82884430556000423542b78556034c828844308d500060678e2b01a641441558001208602e413a826f20ae40fc2bc82b7081600cc1e142b7819e38ac0699051085634dc82540018e361c5c8c189af000201aa156c2ab01a611ac82842ab81a60a76828829ba0a60a661ee904c841f083c7934293830e25447ee42898af2347a141ccb91f6508de1f0904c841f05fc0c18199825e3eca0c6c7d51f65034e069815b8b5a415a07cd26b1ee5034e821827501a638ac0688ec1007201e4826844f20a60f8447040f38542078440a82290fe21d2c183910d15be0e1206bc22101e503160d58f84812f333c1b3408d846e02345e2893e811b083c5f580c5133a009c531809715820a7c6018fd710662e7c06b84fd162605a449f808d03ce2f6c284848522620d1c4a740d788262ef407c8519057e36ec363855d0dc6205a046c0c5133a05a404b8ac10a7e303c284835324be055436e8bbd0d0e0232062d1e5127d025e5f68b13133a03145cf802714c60a8404b818d0d7e443436386870526035a04bc99d004e298c062815b000a03dc07c893f063e303c3108bf9092a166404b82ca831b056c5018b13004e298c150800503320aea0adc33b0e3e24fa06bc82b0319031601380c50bfa2674589800514c60a0c19d8beb01ae2ef407c848302b6318c497852f0a1229a45fc42839626298c601899d000a3f5c141822105260752141cbeb162600142e186bf225603142c3899d02d245f4141858307e213e430c8c0e85070014589899d02d245f41a385c30d7e44ac36482a10a8e176449f831f1df2453c5ed8acd090a3f3427b84bd0b7d03160028b131816009c0628a6305060a246018a030452298c7eb8f5f1a0a170a144c0c510e90a0e60582830706280a141cc0f1626001411481990b861afc30b86748333078460140c586be0d8414488890b1611c40cc85b11626302c5018229181e26744448d1f24121f8c22d80c5052613fc5f5918717f214347e14199868e2674589800503320774149917d05050a4e0b48bea8513302c589888904420a1c5318289068e0d841af832f0f1611c436d8e590da616447af8c0285130e2c18f893e850f0c5c8e081cb21aa0e2a0c6c18d011621d45014283804e298a13fc005116d09f64b180fd155509ee5a3862317e5041e07e810684e3001414d8a53155e0c245a0426188aa2b2212fc0271a1d076603e894a81ab03540ec8e1707ba38620ecc3df07c2405206ad00f1c2a0fa4808402981b613cc0b74015863a353c18e80d503b2009c01580190052207c092825f03ee1fac01080150fb9097e19d873083b327e41a38027000a2f140ec802b003207dc40f87eb0042206c0dd87dd10de49143fa41d9978a27e41b0835f063a097c0a08ce70a8a076422b847b0199097e18e8ce70a8a097c4fc835f12f5097e4fc8361063a339c1af854517ba232a038c071134d09760d6886884b30d4c200425796e2187c5b741fb87ae326c0fd425388de26a2127c0e30732245208dc05f0235091e04f8112834306841958bd6848b0e14697423f800a22fa11ec00513bd081e0e5802703ed081623a84ff0b160a0c2d841eb83c20a841148ca71a8e1d2c3aa910d0d66094c19841c9898a131c0e741bd887e10546e440e19b220384124841312d906c68d9917f097e1134701870683430cac60a401b80362c820c9c0b7129105b642784ae82b3368c45d40bf8b9e02fa031c9f900c60d841af831d02820e34307912902b100be017801b03ed03b6826844d20a9018e13e831d07160d840a08349000a244c8554005804e00140768ced0fad00160c9816d178a03b440f80190056001444281f70fd6018a0c9c0ed000a1f02076c02701d9064628d8c50831307946924157969e188c46d8c0881db03b40ab800510ed055e0c9830702ae272c66981b082af05b40c980ed000a0c1c0c4815713960e340a0860f032211ec11885410b22142430f8bbb13362df45eb8a61180a32fc1e486a30e41064e07680050c7d06468e5871f238a183c1af8159819a11cc592854081db001471f830702da06440768307000a056449c40ed831203b20c8c005060e272c4cc8bd514be2dec60181911772120407e84d709421c843968c0920c62f9a0c8c005060e05b40c4893882e305c445d418989fa08fa0b8c90f02523144055851311610476925811c82db00145b0413f8c3e236a09dc24f20dd) (ReplayFast.packedGroup 6 0xc2158af91072314a03bc3dd20a501be0018f27030e00047ee82930cde4724295921b0d1e1db4209908d0a6a4152022c0031e4e060406d90530ece0112025c0011196012c82b81b520a614ac291904b00063c9c06d84530ece14bc333905522fe148425a904d089e34c2025c28d208619cc824403f80063c9c01f8e2b0aee0116291904a807f000c0ae8f731e4e036c049904b0ece199c8d98635209900f657186f50ecd006e00080850fc641540018f2708ae3fbc4758fb3030213cc0da8f7b048500260018f27000201bc1ba804b1d8206e41248009007a1a2a008cd37044e06f2001c0032099001e01381248007004482590530006006c29583d9000e126427e84ab01d200fc7b984bb0dee1ccc8d981b115da063482a403f8036001c27e8011095603a464d849920960e4482983d9000614ac0008acd1fde3ecc1ab90551e1e0544715803f00d6191c32586690cda0c9466d84130185001e001801b0002348c00380451d823ac403b8f7301c605347034077a0a6004482583d90976095c82984bb0262001c0008003008a3b04758858f0022412c00d8d211a46132c28e8013015e43c47d980c520a10116003801b002202243c740078002000c1ea8ec120a6006c29580771ee612ec02280ed1fde001c0808cda80ef414c008904b07b2000c2128e2b241e19148bf8ae320aa467c06740458006414c008904b07b2006c29584bb11161be4880867b15da13b47d9802101ca0322008c01b002213fc2548003004e0712008d0530006006c295904d008a41440e98ec100ee413c06680111c56483c05d864b096e12ec33690551ee606ac7f78cdb03310046066904d00ee413c2238003008a41440e98ec120a6006c29580c11ee63fbc25d801104ae060c265851d033103368268003008a41440e98ec120a6006c29583e11c56086c7f7901b2086010c128804b158e41240c18fb3034a04ba03bc045078a4142022c4610a8a006a001c01b1f0e01148258fef003605fc29580031c5600fc0da868f230601ac1f390528007000c760818f1f66065402a817f003600046908d2320a601dc0a88f73019a03742958d211a46109c219904f21e2415427984b9089205ba066c1af015101160018ec1003634846918045035e1cd205ac413085602d423240039fde000c715801b20a605fc295904d07c21e34907408f8cda06d2001c003008b3e1c00d4011836a12ec008868a80074134022904b01823dcc0bf801b0a563fbc0da868d24361a3c8e48093022a414c25d81350006037c04740bfa0ae09d48214045a0a60e8c00d85011a42348c0228f73019a033c715803902a2326c66280bf0955033e7d9801b0a560f9c907864b0cda336c7f740cd808a3dcc07181a306cd011602284bb2099011600d817f019a1be4022904c819b05fc00d852b0cda06d47f7404587220f64022852b079a469c227904f20ae3fbc0da8ac70d1a486c047904308260934755903e8193009c324404f84da0332008d17f23660f3400881348073038c027815100710316159813881870f54760401b945e006c829904b01230f64826401b8122006c26a9052803712d48269053003638ac0618413018a41447f7844107c22344615871a818b10bc2118ec10176413a061d04d07c2024400083b9072e413c05d91a71d821be457c866d1fde05fc8d290550ef64234828401b80ba000403b805d0122006c013812d20a647948998a4a8037006c048d04d20a6024482883dd145d024600080910186412c062904f0726423482a904d0932414c1ec83571fdd0316048800108a611f2061c0910002413482984a900ba348469180c9032611f484688cb087a115c82a904f20ae12dc3bb87c320863b0413a80bb1c56086c684901a8123413482980912096201c24680c481233fbc8298499085e108c760904f072a02440608e2b07c202ec1ab84b5018503060a8809281770f8406740918846413c223842f01823b047f79053082612640008f730976034c04883e1017502467b98109022a058410d901b2086024432a865123923d4c57682832091034e25d839506ae469c82a86f908aa149488081a715da3eca067c6f3241d031682683d904ae12ec25b8f730187031482a40bb818638aa01cc0270255000601c8ec1019e38ac00090551fde034c82882ab033d00f6827807f1ea500060008e9e800f0fac7d9400181a64144003803d000217442ed84cf00020bc48a6403d9fde4124829904306ea09cc01e8ec101a6414429b8079231902c65668f72807b034c82880cf1c56410c7f7837506f2414a000c0d320a20004003c4412099000682980071c563fbc06990510a6e1d4407c84b50176412c0038e2b0002034c82880b11a42348c01d803d1e4e406c82686fd1ee6131c262824e81f33a7c00040bb80723b0405d8000816b10fc82740399fde001c715803900020aac069905100d6191c90d80b5209606dc07c40b5800e38ac01c82ab00d6191c90d80d320a202d420d87830eda083a003d04d019e3b04829800101a641440e5904b000e06de2098417036d001e069905108823fbc0678ec120a60aac05a88d10e361c648f7921b0eda3c9c1118007079a12d425d8f7302a21de2111c0cf1d8203e47f741cb9fde033c76082ab01a6414420d804511a21c6c38c91ef0de2486c8d883251976023c7b984991e4e)) (q (ReplayFast.packedGroup 6 0x1401b409d86860272057c0bd018d02962ef8ace81270014432403d8bca00f2048c0050241023e002891a80c301440304087800a2a5203bc00506b901be002809f06b901ae15081e10b861b1435f86d3221a200430b90ec80bf187c55e4057800a027c00b404f950e027a026c84d11a5012e231842110e205da014c029002d01260a48942808b35146cc83f717e1010644a859314d500fe13e8a18807b17ac2f88bde8077243c8fe88b08053001404f88cc804b31445d44017804e08fa008c02b010a006404381f70b12160a001c54f0b26000a004c4ff0a020082001c22905460962000cfef0002005c0049051007a14cc7608003209600442098af902fe06d4012868e80230044012c00920a2413403b8025209e0e548f7800920a200a43ac40118012005c8288533004a413c38d84688007002401e8ec1002e41442998025209e11240018f27072610540088e2b0176009c02483a308ca1c6c38e86f10cda0ebc0da80fd02fe08ac51e401b8866163462d40098036009482780092096005c224807f00063c9c82980411c5600fc7d9926b007500fe06d818109e61d9c33e82428053096c00b401ba086005c012904f04e609bc13a9049207e415c00d852f20a500260048f7300063c9c00b80291fba4724347803f008a06d4295800100de3b04217847d08ae02fa022c01700123dcc01480031e4e0364012904f089201fc5884029897e4132004c03f001238ac0148fb30106068c8298025209e005c224807f000214bc060804f0ed500a671580031e4e009482783a5002d002601f8025209e005c22480031e4e414c2978045001200a47d940098106005c829852f007e0094827844900fe000410d901b208600243b5904904ea104482b4045896e413201fc0031e4e05fc0c381d31d81005e012904f002e111c826403b80063c9c829849d004a413c7b9815d01b21d3c02b8ec0802f00ec14e804b20ae414c01d82371c5600fc8249055004a413c03f800300020114825809302ba06ac00b903f04f21c8c35e821b2036195c8214045a0a6024401dc03f20920094827807f00063c9c0228e2b007601344704045807e4124022804d84e6410a022c03f20920094827807f00021c8c8f686bd0d160114760804d00be05fc052824905ca410a02fc025209e01fc8f6805e808b000c79381870089012e01f9049004a413c0018f270502012c76081871602017e34580448097012c825905500023484691805f053601aa02fc04b209600fc824828120a641540008d211a46017c035d05108aa1cd40e9842f06861634878847c80bf0094827807f000214dc332876b0d3205fc05a8af880af10643cf404ba0a60244829803f20920094827807f05020104715839300063c9c24e80490eea2c04378868b075e104c20c8ec1085a05fc022c673208501061f391ad06b500fe82a803f008238ac0d6800108aa21a481f821b2036410c0ad8025193e413a020d053046e000c793803b20aa06b4000803f08aa21a481f806b0c8e486c0208ec1030e1a6c8214041a30606b4000845510d240fc04087e303b2415a01fd05300063c9c8288537007e38ac01d8750807f00f4760905520a20a6c00080810fc6415c012904f00fe410c13a80e0807b000c7938187011d00960208ec1007e0134012905520a6000c7938001209a12dc01e80a70826109c2159051209604e43768cba807b009482a9053209a12dc0018f27008a3ecc06d80411d8205fc01e904b015e148c828829904ad00fe012905507e2017a012c02500823b0401f80a300063c9c829842b20961274213905107c613ac0228fb31302000c79381811fdd00fe0018f2700823b04012842b2096109c82884eb082601147d980db0002012c01f80a48097000c7939053093a01241f1804d00ae38ac80d8d370c8e19a418983b1020607844e8402588b20094058904b00823b0400080a7007f05fc7f780031e4e414c0228fb301b61d9c335857b20a2012c0d5803e8163010476080011a42335c21485a315f201a61a19044808b01a482a81a7008a05fc8c34045808a414482980411d8201a482a84591a3a412c0018f27093a01249358f731fde14dc4d64069808a4144829852d00d23fbc0da86950d320a64388406980823b041f8804520a2017c829852d0886000c793817f085a104c215904b07c6119438d91c9236e02c2022c0411d82011482a842708a6414c0018f271a3a1024825904d071e3fbc24e83d906ad011621381a70a2a00c41b34041a0a6000c79380411fde061c034808f20aa01147d98523209612749358f73135a14ac1bf40459fde01a482a80031e4e061c0479053007e06ac025866b0089012e347804a80d3000c7939053030e14bc04781b50a461a3c82591ef0185017e829904f00063c9c715803b00be414429684430ea1017e8298e2b0002114c02f847d00063c9c01d8413084e108c760904b07ce03144bb405fa0a6000c7938e2b007601a4322917f00be412c061cae3209903060018f270076114c827904d07c212dc379806a80bf38ac02f901b000211d42d6904320ae09d48d1864d0d7a480c14a8ec10492335a02fc05f0006030c1db80230181030e0018f27082610bc76080c3018b061c7f740c380063c9c01d8d7081831dbc67540bb87c6414a047d05320a241347f785371c12023c38e40af8002) (q (ReplayFast.packedGroup 6 0x243c48e83ad01ee243c03e893100921aac8a240b380fa250c49c8de711f6140419e809d121e451c0cd808902ca02cc06c891d1262012406740d99bce23ec19e8501033605948a38089013a01540b9892900fa250c48789310092121420f8bd921b5033e1d68c4b176d02ce6f388fb067a14040cd816500fa250c49c809d121e009c02688bb029602c204ec0a11bce23ec03e8943004e0134059833d0d5e22ec04e8938816702c405988bb116224e403e8943004e053c02640b3819e13fc013858f016604a46f388fb067622c4498816901b2441463d9187034a0e2206cc7bb18f902ce2c78de711f60cec45880a10165033e45880a11bce23ec03e8943004e013462889390162053c45d833b0b1e02ce62f893101ba0bd2057c0a3228d028605081dd1bce23ec013804d015e1d2c3aa910d0d9202c42e1830723e6272c1a388b1024e0802057c93903ba01f440a8942814302c445d893900fa250c6f388fb004e0134050810e814f0ea448340a1867a027607980b080fb36bc41989311bce23ec00a89470b0a17f4013804d11c617bc14f808d121e24e46f388fb004e3c0c0e0847f090624744ab84fd03dd01ee057826080f329144ad808b134d002e03c862700f202cc03c800b01c2028430f88928017038404e807900f601f42fe858501b2027c002861f103a07543fb91c105c60c5c0058c33014e033a070c09d00f203840ee809d00f2187c8e080d90fee027403c861f03c21f2c5e287e8819f033c03c40e1813e03660598078819f189443f40b5802a2252059c61f110d029e03d807d0a022a9c6a782071f79028640a8c231689027603c861f106901e603c882f0c46226203cc079110501fe28481e680f301e44468b450eca1b7c03f80b30fc901fe05380a080f3028403f87e500f201f440c87a10db60bb43cb888280ff027424b885300fe1b74059c819067601ec03e87a1066a0cdc3f983470546201418b838480ff01ec03f86e709f621b2053c07900fa1e42050c0270fe5027644c862110f100d6248848f0022027401a406f804e189403740578c3e013c002809f0121013e053804f03fa015c6a18a8701662cd202bc0a110b5013e0508d950c3e029c124804f060e001402b862b0121013e59a80a70166013c69740b390a207843f7862505422b62053c0270c3e05e4002885103c21d143c08b7701350286312861f02fe045c002802710ae078456c82a10589026e00285fb1afa16cc41b4097813e15ba036c35f0d85019e2c5831080cb326c00984fd0bbe016453482ef03ea019202cc0591ac63a2c6978065800e004c1ac8d3a80c304fc0ab405580aa1414009819b11ca44e4003848d1012172c2fe879b00da45343a484cd0fc608b202ac839021a20c42c6818f000e004c1338c790a0a177c82289ed012e01b2008c0330b121554008402d810a037a008c23901bd001e168800704320194003848d0a0a397c2ef85f300aa334c03081cf0022076c3ed802d11810196669800700aa00442f9848d0bbe0b44032814703b6009c0c440658be60864030c00500c2165a003ccd3000d01663668d2e800f004c02a8007002212342c6826304d61d3c02c80050c02165c258831d11fa01760368903045901662f9848d0bbe1f6c0eb8557003e0e6451588a1014e034484a40078b1a001c2f98cd0800f004c1348055002217cc002848d0bbe050c003805d01ba01941cc83bb006a075c249802700b10196032839721fd01962cb923d00d9001e7b480131426050c003405997ee049202ac0551872019404d806700b1026e02a82af0026123489c89db095602d410d84e680cf00440e88065863a01546b1405980aa0ac4154848d1a5901562ea80130bbe16340598013091a026c02a8505033501560328055055e0ac402c8081006a0ecc24680a70be6441c264406580aa0abc1588059010200d466983b30baa0aa424685df09fa06bc0f740598552123402c80651022101a02cc2af0022004c2c685f3091a099c26790d505d2091202ac2af00220154009848d0b1e028464282a480ab007c00c8013091a22a4305850502360a9c61c864100cd00462fe8589004e033c158801100aa334c4f6812480ab004402a801305e5004600881f10022036402c8c3881bf15fc073858281b31624009826a81ab16242fe89ec802316242fe89ed0021026e15881b320ba0d9a008c0cf055e0ac40098589002209a401a80d919a628ac366802105a23c0c04d85891912035406ec74f04d5036606782af00261624008826902d9004606785d9004e004406782af02da033c15782b10d9a176406c85890be61234451857d099e051492940d9819e036417482f10d9a004c12240d9891a30fa069c2bb10ad033e06785fd0fb6154c2aa85890be6004c2ef8c3901a6050c06c8269006a016417940d98bfa1cc446340d38bfa361c3ed40cf8be6009c2fe87db0aaa154c5fb8013091a177c39888f903da047c2c487310bfa079448a8a130249033609484a9004e0c9c09440c9a0fe42641ba8ffc80a712cc0298916818f108c2be40c5818a137c67d80c10186079c06381ad13f204da063ccfb06820302062c0c5018633ec060834106c227e2062c2471085030e64884df13d5030630f82d4817f0234002809f047902f61008181044902ee40a8894816b02041da842c816323b430f88ee806f) (ReplayFast.packedGroup 6 0x33c1c680d9019e031402785e10c12021c1c680750bbe09fc0318025000a181c2e085c7004601cc05681510a8a14fc3f180c301a6133c0ce8271003e135c145892305b5034e2ef894c815b021c06780c500e6181c304819b0a7e057407581b280e7033c304838d00e620cc0434073809e177c0318025076e10b46348ce91aae013c06285e100e6177c1bd8e0f12fa322c0c188731995008e30485df0c0a02b467780230bfd030e0028d5719d232ac6bd837b01a5021e06785df0bc2030c2b580868187033c00285e1018605e42b580608187033c00285e101ce15ac03080e901c6030c68a81e1109503a602780c500e6018c2ef85e1004a365c1db83bd014610bc6d48167192a1ed41e4808c81cf013c304860518e6039c10d826a81cf357c067800501c63454128856b0185038e10d804e819f16b46b780c99ae635ac04cc3dd00c5013e064804f00c602641f083e9019e11d46d240c9809e018c04c83e10b82177c2e384d5099e03b42ef88ff0bc232340738153010e35aa04cc04f0bbe178406480e318360264074847501da305c0738153010e30c2074c04f00c6177c1db8db081c7013c03181311b62032402785c10bbe171c1db8475099e1352064c04f00c631041ee8c3a809f311403185df009e0322067c0630bbe03261db80e8809f36a403183df009e17042e38dbd08ea147c87784ce80ef1584046404f8b82177c2e380ef00ee0324183806301c6132407483a3076e108c217841308ea13546d48db518e611341ca80cf03420f2c02780070cc61e04328874d0dd61f641ff40e984760f9c1f08d8a81c703a46e240c980c6032403b8d7307c235aa064c56b0bbe03e406483b70c0e177c2f0853f010e365a064c0ef0bbe178423a80871abe177c2f080ef08ea021c03b80c901f204040718d9719e610bc702837b18e605fc1e9410182c6031207cc56b004a018a064c5c10b8e133406440258bbe178401240c98192371406480e980ee36b41f080628193032465281610189032606484b9097e36a2064c07701de177c06484d50bc235cc2b58270819318241c680c90bc209c46b940c98bbe11d41db80630c1217841f3838d04e235a203bc6070b82177c2e38077188a133429f84d480ef01dc6228099985a18242ef86050bc2032425a8099182e038c7988c9d182609ac2d58c248193177c800407780ee181c2ef8153188a14fc0748c1680ef312430385e11862031462280c9096a026460b80e7184214fc2978076819330c40628c490c0e03e460b80e70a7e032207ccc3112b20312077c0ef188a30dc03140ef8c0e14f42e085df0b8e132426a40ed8bbe03a604c84b509a9039e0a9856a81cb0fa403140e180c6177c059862881bb35a42178c6481b3187c04840c98bc2032403b40d385ba2a42067c3cb02f20682064c5e104e2143c04940c58bc200a6014801c818717844d380c19362273205cc74f22e62bd2031c97100c602e404f89ea8173018c05c861f13d6275c19d871f1e0502e60038781004e00144b887451c01018e2d78b8700c602e44ea406395ca009c51f80630b5e25c45c38a2f026601ac00a8b8281730b4409940b389ca2172056c4ff069d029e58681e1143d028631280d281372a341cd4051859e03241b883731fed001e30f86270c4a01445a68051000a001c313815f018617ea003c0510c4e187c04d800705c22cf2003cb51000a001c3668c9b139e03dc1d18d39004e28da04dc0050c3e014431380a10bf5014616880050c3e029c05680b300a20c744e58833004237c476e80270042077430f8253013624ea059c31d106601444e58021004e0a3c0fd4051863e20cc4ed89cb00420834028823520e607340fb40ad8c4a187c05689fb00ae2d82056c0a70c4a001430f80ad0bf617945fd40ad800e2dda053c625000a187c0538bd30bce03042fd40a78c3e029c19d871f015a031424b8ae6815b00144db85fa814f0014053861f015a17ec2f389f10166009c52a40b383c2026a056c0150189029e30f8bd70bce17ec26f8970814317945aa400b8016117a04ec00b0c6501fe53487e300cd01f655b8aaf09b62a62031c0050b5d01565e2801c809303bc427404396ea2fcc5f8802714b20154499804300910156002830b156901260ff87810d82009c52c80490b862c1a024c02714b22fa40f08bc513ed010e5f4893300862fcc27284df1762334c5e5404397e6010c04f8b4880870dbc5f8403b849a09448114033800e018a018c04307f5009603083ab04fd007e22a8264803b36bc03e80270142027402a8049006222ec01d801f18a204a40b88025016e02e4056840d003a3cf478f824104963cda00fc02700fa027402a84fd003e00c401d8049121e02844a1893902b2152c6fc8eb915ae05ca018c09d1262015445880a11bce23ec03f858d014d007e20780330062007c24787b2814f02943dd80b102d211b42168d6680ff24e4498891d090601540138c51013a243c03e85171285015604e890f1272029c059807d128624e42a58de711f6140419e809d121e009c498804900fe06740448df9083e05643868055225624a426e90d280ff01f405989391286059403f8d550e7501fe03e809d009224c403f84f8816702cc07b89391bce23ec280809d121e01f44a1891d075a033c044829702ca24c48a2912d176d033e059809d1272)))) (q (q (ReplayFast.packedGroup 6 0x7742ad85bb0d82009c02e408f804e00b400387810e9a002c01a802103ba156c2dd86c1008e000404784970141023e01680070f021d34005803500420774047405d857602ea01ac0010b1a000401985d313da011a016c0470066123c2eb800b0002091c08b8589005a00d2019c0470016000404f8021001200cc023800b013e00842828001068602442c688e51bfe017204fc1dd013e000402380d503ba011c08b80070f021d342af83a318c2045c00387810e9a156c2dd86c1004e028204fc027048e001c3c0874d011f1b0405c4033845e479401940478002011c123817900af007c08b4047808e001c3c0859b00c6023c001404785a20002005c8331a86000416881fc8003187c00580bf013e001c3c08005004e000402b87450169000601380bf013e0c7400580070f0a1ac43c086d70d821dfc00289a9138222f411285c323ca28144aa85e50a9245bc000806313ce07e46698567079227c2005c61f0016015c70e400b817e027c18e80070f021d3440a81dd040a272c0104001808e001416c800103862f1c3c580db001615348c7848b000502fe1e78027017e002400287451a5502fe3c08007001102e63a080ba815b009c530408f83e6265a043c07109d2432c07e8b39020900e6168800f229a003c16889cb00724794047833d0172021c2c68dff1122196c00181ad0e09009618389cb004900a626b8062804b0ad400d8029000a0d0c28080870096042c2c68dff06b1006e15a8029000a014c00d833d012600940f080ad15b62a4415085ef018202fa061c49f21d903060cb833d04fe02be6368483000502b615a80618c46024a012c0050181006e0308307000a0ad401489cb0a02151429f81a712ce06742b888a500360d640124061856a0c1c0028029139614042a28061004a2d5c4b388a506b1018618380290a022d5c4b380d108660444054405380a6200c0614053815e2c34604899900a62ee407e800302d2120c03080ad0c3224ba030cc090006014c5dc899916c22c344018b4f000a031455d860f06a635340aa4053803a2c344cc800302d2031c4fe8b6110062d3c0f388d9110a20cc5cd849500a60e8c64d806080a7022c8ba846109fa1a1475080f70ede014c90340c790062f145a740c59c5e24e2061cb4f23ca24e2059c33d009502be0138a5e815b03f458a40a5958a2c5c1a98c108147341c5a0401f803e40ba034c01f00d1025e00f81c88123007c822408f803e4072043c01f035d01ae00f82f88097007c1774043803e1dda012c01f0c2100263138063004a00240018043132e13940f986e30f0e187c0488a930bd217ea021c025022e002402181151041010e0128179022e065c013801f00c600240128179022e044c81781790d9a3c4400b88f30bf61e04360874d03fa010c0bb8cb280872a045128f4d1385009643b8009813e002431f402383ce06ac5da4009801220cc04b4009a3ca00240118063012e010c26f861f06460024010817d03ba008c04f8063004a2c745eb4043804237c404f832900860c2c30f899b13fe35d45ce4043813e017a004c09f16c2187c0044039867602bc4e9924907110026004809f003e4074603881f035e353c43a80031946271403f840d173a0fdc10e86128013008c04f80630012187c55e8c0706161634001803900422e746ff81dd07ee00940528d6d042e184a01cc01f0676000c4cd82f9161e1eec0b4828509dd002600f833b0046027c0318497208a13fc00481dd0c3e009655e899b17762e7418584e5038d008e191809f1bb1000e0118039004e000c04791e50039000e021806317e2007c01c8025068607745f3858d04c60884135808900062e441d4808d00962f8c80e81af001e2fbc253822c8087007c012802714ae000c5c88be70072018c1d4827b160a0a846a38bef203a3aa2012cea913ea2c1400f8043007214040138a5717ce021c5f8806b067a0092043c02700720c1c4e5808e809f0ea4031400397ce2fc400f8043160a013c55983530072141c19e82ef17de021c4fa80030119021e00f858b0a0e0cf430880a314b6465410d8444809f007c2c580390a0e2fc419e8611009e27d405191950705013e00f80390a0e2fc419e82ef17de162c3088005160a08a40798a57050e0c5c69f403997e2008c01c804f06761c7c00e404f93ea009c52b8039000a010c5828ea917ce00540358bee807300e4027802317ce264c5d7805513ea078403bc10700eb0eac0314073875a325c19f404f804600e45f380551d5227d40f08ab3053e010c2f7804e80c313f47dd9174809f0234582854910d624f46364039804e008c52b402585de2fba011c61f0085007e011801f0c0a16c401c8063004a01cc0304025809e086c06985df076e009400f86090c0a09ac03a806701c101d60318025003e013c2ef8d191a1608540338cf9016601da030c039003e013c30485e11b160e3410a8d27047a15846cf403980c6009400f804f0bbe35dc6a88275019235bc6b583d91ad2086c1db8d01082604f406e4025803e181402785b100c601d410e85df0072086c2e285e11abe35cc68a8c95000a0ae4679856b06f600940308a351b2e091c06383b680eb018c00f8dc71abe09d465a804f0c0a16c410d8d15043a08546b98d330e5248cc35c920318e6034c6cb80738ad6009200fc01f00470874027401f8c12) (q (ReplayFast.packedGroup 6 0x1b246358d2f00a645bc11285c31b7e03dc0ee81e1018a29b406b8276805700740138997009a20ec9498067018212042f6805300521c848c78549011900a603380c10052446a00ec99700ea014a009c3090069003e013802c8017014c00980d100a6004c0178053003a00e4005802f000e0ca40be8ce7001d002e0298013005e002c230805322ea00dc00383290056001c89c80d12496002c2309175005e014c01f8d8d176638846ca804f01163af412a8099044200ea015c00b08c2001c8ba80d1227200bc00e821f0c6200fc08e802b1c4100fe029801d0073190c01c8708805f00bc029400b80a600bc01f80072272014c009801d00b201043668c9b163a3a2c1d1800300161d0c02b8431001202342c9882c80170004029800b01c207846f4868502d2029a005c55f0ea61d5437086c900862b446c98079174a002a021c091174a38b2020ce21176600dc6ca804f058d00fe2818053002600743218c3500730e8c07b80d1106638846c680371ab201946e040379b1a07840688e20805f0c8c009402ba04e2a24072832c803b009c00e805300260c746734019810600ac00c808103ee01543f680ad01621f3431d401d803a44e4003401d986a272466980cc803700841848036801f123445487a4801b001c8f2800d000e0ca4091400d835a00340038329028202dc017836c801b00340d68341004e003c0158210801f001c27e89c9086a0ca401387e323c613c404b82d6801b009c02d80070652086c04d4001801e01cc006802703222f1400d801d010a00e4004800100a6253c2a583470022142401f8f5f08021b4c2db87950c3900fe0138041011900e600680271bd201cc00a803f06a600442848155000500760068027001e006c0398191178a01c407e801d0542014c4a7807503c20d1c0618009002a00fc04685ef015d006e01680fd0035003e0138073001a06441948141129e003c8a6802f8462005468f400f801a009c0398191178a01c4440805303c2253c7178861014a03dc03f80c901560edc05f82091d6a06940179190801b03dc280833d033600341c6800f0072010c7c34039834e196a006c5010a8203dc8a380390166003419e90fd008501ce07b80070047079c366917500464a9202cc0d100b101b606780a080d70ca400340499d46011c2858048802301ac2a1806d08c200446f4847500a638b403c804f1b261c54344818b000605a4042406d8a86014c0358a6900f238b405c883b005a00446f480a908c211cc33b847b009e364c387870d0e021c9488686a103ce22041db8edf1dd601b430a808500de200492f889d03023b4c3a3807281730dbc68740638792018a044d1e5000d01ae0688d0e808b065c00b403b808a00ec765824b1da900ee01d813a80cf004c029406585420a7c01a4045a0463adc1269028804b0234029806315fa1f82009c0131a5e01940128009194e1d4c370800309b202ec022841d08c2019c8ba899680cf01940098ca70ea61b8420e84610a9637e4371874b225634bc4de914501b214240c28ce2804b0094032cd2f00c60e8c1d581be804b00944cb8d2f106634bc03284fd193606a42188b1c804b000c0098d2f004e343c00f80fd1b7e00942af87550d92170c6359292803f36ec8a2855d0e5616ec6e740139a5e018c03385fd01be03140098065003e01ac4cb8dbf000602e412f80fd228a1c9c349808c80cf00240ee8d2f00c6037c062858d0026000c131826b0442022406a80bb00d6019c954890281c338b40f0874281bf078412f40dd87ee000a06dc46300c5036624180fe81ab152c1fb87fd07520f02069c621014103465e28006810f0134310809e801300246a240018002021a012c0010049014e0008052819f000461e40a78002029a03cc00100f10116000804481930004119403f800200fa03ec00100f90106000804080e30004038408d80020232063c00101e903160008fb48183000408c40bf800205d205dc0011b3102e600081e8816b000471140b1800206ea056c001108902a600087f4814b000442a40a180022f4204fc001169502460008aa2811f000459840858002287a037c0011431017e00089e480bb00044e640578002282a02ac0010fcd01360008b5a809300045ef40478002300201ac00114f900ce0008af0805b00045354021800225f200ec00112dd006e00089a4802300044d3400b8002258a004c00100aa000458b8a07004e225402981e10012170c36286a518e20232004c001162e281c013889500a6002450b89a11822223c1838005158a0e2c8a6806300fe2e8c1d4800302d2497c36c87011ab1002650b800100120cf40138895140e014c0f08b17111e140400d917d02ca06742b889cb001e002c054831d2299002e007912300fd0026000833d068e2a3c0524007803a0006019802d000245d423a8009063a272c00387810d82009c01081dd006a002418e8213000300045fa800900162fb4019400b808e0044000800b059a22b2023c4e500c500d600580b10b860132019c00110ed00b60008b608017002c18580118002187c056400b800a017c000c001001600140378057048d002e000800b008e00cc2eb85db091e00b400387810e9a1b0401a802103ba157c2ad83a30b76023c02e85890022037c0428049109e016c15d8a2d1095017601680070f021d3400580350042) (ReplayFast.packedGroup 5 0x443437486c9013a02f43c586ad19060e0200dc58d00a6004400680bb1b7e000400580c10012152c00d859101ba009200dc20b000500566358005804e0014006883b000e003400a8021009a4a4c15080010016028c310809f0036166407b8003090a1444497401b801a00540109293009a000400580a30032000c248851102d205ec33c8fcd064202d2002c015004e001200ac001002a006c2d08006803700340434015801a34bc00a800d0022023c0298001008a009c41d804f00350056013801100a60034047801500ba20ec00084fd0042022c027816b03c2006475b828f1dc9004600684d8800b0044002401b801a4a4c02e81e10d4d004e0068d0e800b0014006808500264a4a008c0010016003401382710126001405a80030022144400d80650cf1006600680010016007400c80a2803b00040058623018d003e02b805303c2003a00cc063011900560068d2e8023121401680851bd201bc28880fa801b0224013808d001a0074000801500a6002c01e8009006e00642c980530022023200cc01d008e006400e8bb300a6034401380db00810076000800703ce002c4a781ad068100362c2800d003320cc000800b011a000c024851f0032001418e801d214900660138d8d0002000c00a8485011a018c005851f0092014c2a4803d00ca001c19490a50cba1dcc358872f0ace130426182df00f90056000800b00d900360038001001a00548ba81e70046253c6ad847b060a01ea006c053000217f44ab8019001a16c200cc0d1003d003600085fd12ae0344194811d1646009c00682eb0032000a006c329023a0004005894f14e6080c10d800c803f009c2308040801b000c01380530002002c024851f006e003475f401d818e018c069401180c61cfa006ce211b2a022c5d94001800201ac00e4001803a0344000800700220e344a7860f001a14fa008c05300020774008801f10ba01dc6ca401f93960072008c0270002007406880071b1a47944a78347001a0042000c01d000e479401380d100a600ac03a8029005e0004717894f1066183430784350a8a14fc08e83b708f61424001825d228a1c8489589bd07e2007c05880e10fc60fdc2c08008803f3ad400f8078805f014c03a8027003a034442482bd01e23652015c01d01a2479401380531102017c430803303c22174000894f0f320d1c35f8003221a0252014c01d000e479402980d106de01d401480011c5e129430788330a7e1c840b583b70a12000c895900b206a3ba47d58483006213da014c01d000e014c03a91e5004e29e4013801d1b1a00dc6ca8dbb06a90076015801d004e343c4cb86230052024c390872b221a))) (q (ReplayFast.packedGroup 2 0x427e80190b1a01a44728009000635fc1fb80cb24120092005c027000a004c6358027000a0034030800d004e000427e80050022014c05d8623009e002c1a28057009607ac004400b800a003402980110176013c6df800100160304150801b0ad202342ca85490d4e354c50681df03c61d2c3aa8489090e) (q (ReplayFast.packedGroup 1 0x3405a8347000a0064003832100a1000600680271a1e002c00a800d0002065c00b80050022014c05d8623009e000c00786a68007002c008800d0176) (ReplayFast.packedGroup 0 0x68d2f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37436 : (runProg 6 (evenMask 217) (s37436,get4 s37436 0) p37436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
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
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h3 h8 h12 h15 h64 h80 h84 h88 h93 h99 h108 h109 h116 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37436 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4340 u109 109),(R Z7453 u80 80),(R u1 Z4 1)⟩,⟨(R (R Z942 u3 3) u20 20),(R Z5303 u115 115),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1897,(R (R Z5852 u124 124) u127 127),Z1897,Z1897⟩,⟨(R u126 Z3198 126),Z6765,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4672 u127 127),(R (R Z7693 u88 88) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),Z5432,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),Z6116,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3451,Z6895,Z3451,Z3451⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4840 u12 12) u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1391,(R (R (R Z5561 u93 93) u109 109) u115 115),Z1391,Z1391⟩,⟨(R u126 Z2390 126),Z6362,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3656,(R Z7057 u88 88),Z3656,Z3656⟩⟩,⟨⟨Z653,(R Z4992 u100 100),Z653,Z653⟩,⟨(R Z1627 u30 30),(R (R (R Z5701 u100 100) u115 115) u127 127),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2769,Z6580,Z2769,Z2769⟩,⟨Z3859,(R (R Z7241 u88 88) u99 99),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4428,Z7502,(R u65 Z24 65)⟩,⟨Z1023,(R (R Z5339 u93 93) u127 127),Z1023,Z1023⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5970 u80 80),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6799 u99 99),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z292,(R Z4736 u12 12),(R Z7749 u99 99),Z292⟩,⟨(R u57 Z1242 57),(R Z5459 u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6188,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3501,Z6924,Z3501,Z3501⟩⟩,⟨⟨Z485,(R (R Z4868 u12 12) u109 109),Z485,Z485⟩,⟨(R u84 Z1428 84),(R Z5589 u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2449 u109 109),Z6410,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3707,(R Z7091 u108 108),Z3707,Z3707⟩⟩,⟨⟨(R Z704 u80 80),(R Z5052 u124 124),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1706 u99 99),(R (R Z5746 u115 115) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2850 u56 56),Z6628,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R Z3974 u12 12),(R Z7297 u80 80),(R Z3974 u12 12),(R Z3974 u12 12)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4510 u100 100) u127 127),(R Z7574 u108 108),(R u1 Z40 1)⟩,⟨Z1072,(R (R Z5362 u100 100) u127 127),Z1072,Z1072⟩,⟨(R u7 Z1984 7),Z6010,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3333,(R Z6841 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4785 u12 12) u93 93),(R (R Z7799 u99 99) u108 108),(R u71 Z327 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5501 u115 115) u124 124),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2210,Z6244,Z2210,Z2210⟩,⟨Z3564,Z6961,Z3564,Z3564⟩⟩,⟨⟨Z529,(R (R (R Z4897 u12 12) u115 115) u127 127),Z529,Z529⟩,⟨(R u126 Z1545 126),(R Z5623 u124 124),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6460,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3741,(R Z7127 u88 88),Z3741,Z3741⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5234 u93 93) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5784 u124 124),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u121 Z2949 121),Z6680,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4028 u12 12) u114 114),(R Z7339 u108 108),(R (R Z4028 u12 12) u114 114),(R (R Z4028 u12 12) u114 114)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4602 u115 115),(R Z7612 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1123 u88 88),(R (R Z5407 u114 114) u127 127),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2030,Z6056,Z2030,Z2030⟩,⟨Z3386,(R Z6870 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z405 1),(R Z4809 u12 12),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1355,(R (R (R Z5524 u93 93) u100 100) u109 109),Z1355,Z1355⟩,⟨Z2253,(R Z6304 u80 80),Z2253,Z2253⟩,⟨Z3609,(R Z7002 u99 99),Z3609,Z3609⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4955,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1585,(R Z5663 u100 100),Z1585,Z1585⟩,⟨Z2632,(R (R Z6520 u88 88) u108 108),Z2632,Z2632⟩,⟨Z3805,(R Z7167 u108 108),Z3805,Z3805⟩⟩,⟨⟨Z882,(R Z5271 u114 114),Z882,Z882⟩,⟨Z1827,(R (R Z5817 u109 109) u114 114),Z1827,Z1827⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6731,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨Z4238,(R Z7378 u99 99),Z4238,Z4238⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4368 u127 127),(R Z7463 u80 80),(R u1 Z12 1)⟩,⟨(R Z969 u115 115),(R Z5309 u127 127),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z1919 u109 109),(R (R (R Z5862 u114 114) u124 124) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z3206 126),Z6769,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z247,(R (R Z4704 u115 115) u124 124),(R (R Z7705 u88 88) u99 99),Z247⟩,⟨(R u71 Z1172 71),Z5436,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2099 57),Z6136,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3458,Z6900,Z3458,Z3458⟩⟩,⟨⟨Z470,(R (R (R Z4848 u12 12) u100 100) u127 127),Z470,Z470⟩,⟨Z1395,(R (R Z5570 u93 93) u124 124),Z1395,Z1395⟩,⟨Z2401,Z6372,Z2401,Z2401⟩,⟨Z3668,Z7062,Z3668,Z3668⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5006 u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5710,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u126 Z2807 126),Z6600,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3864,(R Z7253 u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4448 u114 114),(R (R Z7515 u88 88) u99 99),(R u65 Z28 65)⟩,⟨Z1032,Z5343,Z1032,Z1032⟩,⟨Z1955,Z5980,Z1955,Z1955⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6807 u88 88),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z296,(R Z4742 u12 12),(R Z7759 u108 108),Z296⟩,⟨(R u121 Z1265 121),(R Z5468 u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2180,Z6200,Z2180,Z2180⟩,⟨Z3517,(R Z6934 u80 80),Z3517,Z3517⟩⟩,⟨⟨Z489,(R (R Z4874 u12 12) u124 124),Z489,Z489⟩,⟨(R u84 Z1437 84),(R (R Z5597 u100 100) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6420,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3713,Z7099,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z748 71),(R Z5207 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1724,(R Z5755 u114 114),Z1724,Z1724⟩,⟨(R (R Z2877 u115 115) u127 127),(R (R Z6638 u99 99) u108 108),(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,⟨(R Z3986 u12 12),(R (R Z7303 u80 80) u108 108),(R Z3986 u12 12),(R Z3986 u12 12)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4554,Z7588,(R u1 Z44 1)⟩,⟨Z1076,Z5373,Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z6018,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3353,(R Z6849 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z331 71),(R Z4790 u12 12),(R (R Z7823 u99 99) u108 108),(R u71 Z331 71)⟩,⟨Z1326,(R (R Z5508 u124 124) u127 127),Z1326,Z1326⟩,⟨(R (R Z2236 u99 99) u108 108),Z6260,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3570,Z6972,Z3570,Z3570⟩⟩,⟨⟨Z541,(R Z4923 u93 93),Z541,Z541⟩,⟨Z1554,(R (R Z5631 u109 109) u127 127),Z1554,Z1554⟩,⟨(R u57 Z2509 57),Z6476,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3763,(R Z7141 u108 108),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z840 65),(R Z5239 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,(R (R Z5794 u109 109) u124 124),Z1773,Z1773⟩,⟨(R u121 Z2953 121),(R Z6700 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4046 u12 12) u127 127),Z7353,(R (R Z4046 u12 12) u127 127),(R (R Z4046 u12 12) u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R Z4619 u127 127),(R Z7623 u108 108),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1127,(R Z5414 u127 127),Z1127,Z1127⟩,⟨(R (R Z2054 u8 8) u56 56),Z6070,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z3413,(R Z6880 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4816 u12 12) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1370,(R Z5532 u93 93),Z1370,Z1370⟩,⟨(R Z2264 u12 12),(R Z6318 u80 80),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3619,(R Z7012 u108 108),Z3619,Z3619⟩⟩,⟨⟨Z609,(R (R Z4967 u93 93) u100 100),Z609,Z609⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5671 u100 100) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2719,Z6538,Z2719,Z2719⟩,⟨Z3821,(R (R Z7195 u80 80) u99 99),Z3821,Z3821⟩⟩,⟨⟨(R Z888 u20 20),(R Z5277 u109 109),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1836,(R (R (R Z5827 u109 109) u114 114) u127 127),Z1836,Z1836⟩,⟨(R u57 Z3022 57),Z6743,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4251 u127 127),(R Z7394 u108 108),(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4386 u93 93),(R (R (R Z7470 u80 80) u99 99) u108 108),(R u1 Z16 1)⟩,⟨(R u84 Z1004 84),(R Z5319 u109 109),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1923 u109 109),(R (R Z5871 u124 124) u127 127),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6775 u108 108),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4718 u127 127),(R (R Z7719 u88 88) u108 108),(R Z270 u8 8)⟩,⟨(R (R Z1203 u8 8) u20 20),(R Z5441 u124 124),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R u121 Z2119 121),Z6148,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3472,(R Z6906 u88 88),Z3472,Z3472⟩⟩,⟨⟨Z477,(R (R Z4858 u12 12) u127 127),Z477,Z477⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R Z5577 u93 93) u115 115),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2413,Z6382,Z2413,Z2413⟩,⟨Z3675,(R Z7070 u80 80),Z3675,Z3675⟩⟩,⟨⟨Z686,(R Z5028 u127 127),Z686,Z686⟩,⟨(R u1 Z1663 1),(R (R Z5730 u109 109) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2825,Z6608,Z2825,Z2825⟩,⟨Z3881,(R Z7273 u99 99),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4464 u124 124),Z7531,(R u65 Z32 65)⟩,⟨Z1046,(R Z5347 u115 115),Z1046,Z1046⟩,⟨Z1965,Z5990,Z1965,Z1965⟩,⟨Z3320,(R Z6814 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4749 u12 12) u124 124),Z7771,(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R Z5480 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,Z6212,Z2187,Z2187⟩,⟨Z3531,(R (R Z6939 u80 80) u99 99),Z3531,Z3531⟩⟩,⟨⟨Z493,(R (R (R Z4881 u12 12) u109 109) u124 124),Z493,Z493⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5606 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u64 Z2462 64),Z6432,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3722,(R Z7107 u88 88),Z3722,Z3722⟩⟩,⟨⟨Z774,(R Z5220 u124 124),Z774,Z774⟩,⟨Z1738,(R (R Z5767 u109 109) u127 127),Z1738,Z1738⟩,⟨(R (R u120 (R Z2928 u88 88) 120) u128 128),(R Z6652 u99 99),(R (R u120 (R Z2928 u88 88) 120) u128 128),(R (R u120 (R Z2928 u88 88) 120) u128 128)⟩,⟨(R Z4000 u12 12),(R Z7316 u108 108),(R Z4000 u12 12),(R Z4000 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4582 u124 124),Z7592,(R u65 Z64 65)⟩,⟨Z1088,(R Z5381 u127 127),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z6032,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3372,Z6858,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z364 71),(R Z4795 u12 12),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1337,(R (R Z5513 u93 93) u109 109),Z1337,Z1337⟩,⟨(R (R Z2240 u99 99) u108 108),Z6272,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3583,Z6979,Z3583,Z3583⟩⟩,⟨⟨Z574,(R Z4932 u115 115),Z574,Z574⟩,⟨Z1564,(R (R Z5642 u114 114) u127 127),Z1564,Z1564⟩,⟨(R u57 Z2522 57),(R Z6494 u88 88),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3780,Z7151,Z3780,Z3780⟩⟩,⟨⟨(R u65 Z849 65),(R Z5248 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1789 u3 3),(R Z5800 u124 124),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u121 Z2957 121),Z6717,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4072,(R Z7358 u108 108),Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4648 u109 109) u127 127),(R (R Z7639 u88 88) u108 108),(R u84 Z179 84)⟩,⟨(R u7 Z1135 7),(R Z5421 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2059 120),Z6084,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3425,Z6887,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4826 u12 12) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,(R (R Z5549 u93 93) u124 124),Z1379,Z1379⟩,⟨Z2308,(R Z6332 u80 80),Z2308,Z2308⟩,⟨Z3635,Z7024,Z3635,Z3635⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z4978 u93 93) u127 127),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1611,(R (R Z5679 u100 100) u127 127),Z1611,Z1611⟩,⟨(R (R Z2741 u54 54) u61 61),Z6552,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3833,(R Z7211 u108 108),Z3833,Z3833⟩⟩,⟨⟨(R u84 Z902 84),(R Z5284 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1871,(R (R Z5834 u109 109) u127 127),Z1871,Z1871⟩,⟨(R u57 Z3032 57),Z6750,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4288,(R (R Z7416 u80 80) u99 99),Z4288,Z4288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4415 u93 93) u124 124),(R (R Z7485 u80 80) u108 108),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5325 u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1931,Z5960,Z1931,Z1931⟩,⟨(R u64 Z3221 64),(R (R Z6789 u80 80) u108 108),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z288,(R (R Z4731 u124 124) u127 127),(R Z7734 u99 99),Z288⟩,⟨(R (R (R Z1207 u8 8) u20 20) u56 56),(R (R Z5452 u100 100) u124 124),(R (R (R Z1207 u8 8) u20 20) u56 56),(R (R (R Z1207 u8 8) u20 20) u56 56)⟩,⟨Z2136,Z6172,Z2136,Z2136⟩,⟨Z3489,Z6919,Z3489,Z3489⟩⟩,⟨⟨Z481,(R (R Z4862 u12 12) u114 114),Z481,Z481⟩,⟨(R u84 Z1422 84),(R (R Z5583 u93 93) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2427 u15 15),Z6398,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3690,(R (R Z7075 u80 80) u99 99),Z3690,Z3690⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z5045 u114 114) u124 124),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1694 65),(R Z5737 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2840,(R Z6616 u108 108),Z2840,Z2840⟩,⟨(R Z3927 u100 100),(R Z7287 u108 108),(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4478 u100 100),(R (R Z7548 u99 99) u108 108),(R u1 Z36 1)⟩,⟨Z1056,(R Z5353 u100 100),Z1056,Z1056⟩,⟨Z1975,Z6000,Z1975,Z1975⟩,⟨Z3324,(R (R Z6832 u88 88) u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z322 71),(R Z4775 u12 12),(R (R Z7778 u99 99) u108 108),(R u71 Z322 71)⟩,⟨Z1302,(R Z5493 u127 127),Z1302,Z1302⟩,⟨Z2196,Z6232,Z2196,Z2196⟩,⟨Z3547,Z6953,Z3547,Z3547⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R (R Z4892 u12 12) u114 114) u124 124),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u126 Z1539 126),(R Z5611 u114 114),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u64 Z2474 64),Z6448,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3733,(R Z7114 u108 108),Z3733,Z3733⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R (R Z5227 u93 93) u109 109),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨(R Z1760 u100 100),(R (R Z5777 u114 114) u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2945 57),Z6664,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4014 u12 12),(R Z7328 u108 108),(R Z4014 u12 12),(R Z4014 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4588 u127 127),Z7597,(R u65 Z68 65)⟩,⟨Z1107,(R (R Z5396 u109 109) u127 127),Z1107,Z1107⟩,⟨(R u71 Z2018 71),(R Z6042 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3378,(R Z6863 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z389 1),(R Z4800 u12 12),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R Z5517 u93 93),Z1341,Z1341⟩,⟨Z2245,Z6292,Z2245,Z2245⟩,⟨Z3593,(R Z6989 u88 88),Z3593,Z3593⟩⟩,⟨⟨(R Z593 u80 80),Z4943,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R Z1577 u15 15),(R Z5649 u127 127),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6508 u88 88) u99 99),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3786,(R Z7155 u99 99),Z3786,Z3786⟩⟩,⟨⟨(R u65 Z856 65),Z5258,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R Z5807 u115 115),Z1820,Z1820⟩,⟨(R u121 Z2962 121),Z6723,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4096,(R Z7366 u108 108),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4667 u124 124),(R Z7656 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5426 u93 93) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2072 120),Z6104,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3441,Z6891,Z3441,Z3441⟩⟩,⟨⟨Z446,(R (R Z4833 u12 12) u115 115),Z446,Z446⟩,⟨Z1387,(R Z5555 u93 93),Z1387,Z1387⟩,⟨(R (R Z2319 u46 46) u61 61),Z6350,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3647,(R Z7053 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4985 u114 114),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u64 Z1616 64),(R (R Z5692 u100 100) u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2761,Z6568,Z2761,Z2761⟩,⟨Z3840,(R Z7227 u88 88),Z3840,Z3840⟩⟩,⟨⟨Z917,(R Z5296 u124 124),Z917,Z917⟩,⟨Z1885,(R (R Z5845 u115 115) u124 124),Z1885,Z1885⟩,⟨(R u64 Z3090 64),(R Z6757 u99 99),(R u64 Z3090 64),(R u64 Z3090 64)⟩,⟨(R Z4316 u93 93),(R (R (R Z7440 u80 80) u88 88) u108 108),(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4344,(R (R Z7454 u80 80) u99 99),(R u1 Z5 1)⟩,⟨(R Z943 u3 3),(R (R Z5305 u115 115) u124 124),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1898,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1898,Z1898⟩,⟨(R u126 Z3199 126),Z6766,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4687 u114 114) u124 124),(R Z7697 u88 88),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),Z5433,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z6120,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3454,Z6896,Z3454,Z3454⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4842 u12 12) u100 100),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1392,(R (R Z5562 u93 93) u109 109),Z1392,Z1392⟩,⟨(R u126 Z2391 126),Z6364,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3658,Z7059,Z3658,Z3658⟩⟩,⟨⟨Z654,(R (R Z4994 u100 100) u109 109),Z654,Z654⟩,⟨Z1633,(R (R Z5703 u100 100) u124 124),Z1633,Z1633⟩,⟨Z2770,Z6584,Z2770,Z2770⟩,⟨Z3861,(R (R Z7244 u88 88) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4432,(R Z7505 u99 99),(R u65 Z25 65)⟩,⟨Z1024,(R Z5340 u100 100),Z1024,Z1024⟩,⟨Z1951,(R Z5972 u80 80),Z1951,Z1951⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6800,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z293,(R (R Z4737 u12 12) u93 93),(R (R Z7750 u99 99) u108 108),Z293⟩,⟨(R u57 Z1248 57),(R Z5462 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6192 u88 88),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3503,(R Z6925 u99 99),Z3503,Z3503⟩⟩,⟨⟨Z486,(R Z4869 u12 12),Z486,Z486⟩,⟨(R u84 Z1431 84),(R Z5591 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6412,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3708,Z7095,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z742 71),(R Z5053 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,(R Z5748 u124 124),Z1712,Z1712⟩,⟨Z2851,(R Z6632 u99 99),Z2851,Z2851⟩,⟨(R Z3976 u12 12),(R Z7298 u80 80),(R Z3976 u12 12),(R Z3976 u12 12)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4512 u100 100) u127 127),(R Z7578 u88 88),(R u1 Z41 1)⟩,⟨(R Z1073 u93 93),Z5363,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1986 7),Z6012,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3341,Z6843,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z328 71),(R Z4786 u12 12),(R Z7800 u99 99),(R u71 Z328 71)⟩,⟨Z1319,(R (R Z5502 u115 115) u127 127),Z1319,Z1319⟩,⟨Z2215,Z6248,Z2215,Z2215⟩,⟨Z3566,(R Z6964 u99 99),Z3566,Z3566⟩⟩,⟨⟨Z535,(R (R Z4899 u12 12) u124 124),Z535,Z535⟩,⟨(R u126 Z1546 126),(R Z5624 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z6464,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,⟨Z3752,Z7129,Z3752,Z3752⟩⟩,⟨⟨(R u1 Z823 1),Z5236,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1767,(R (R Z5788 u124 124) u127 127),Z1767,Z1767⟩,⟨(R u121 Z2950 121),Z6688,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4030 u12 12) u115 115),Z7340,(R (R Z4030 u12 12) u115 115),(R (R Z4030 u12 12) u115 115)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4603 u115 115),(R Z7613 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u88 88),(R (R Z5410 u115 115) u124 124),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2041,(R Z6060 u88 88),Z2041,Z2041⟩,⟨Z3388,(R Z6874 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4811 u12 12) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R (R (R Z5527 u93 93) u100 100) u115 115),Z1358,Z1358⟩,⟨Z2254,(R (R Z6308 u80 80) u88 88),Z2254,Z2254⟩,⟨Z3610,(R Z7005 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4964 u124 124),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R Z1600 u93 93),(R Z5665 u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2634 u52 52),(R Z6524 u88 88),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3806,(R Z7169 u108 108),Z3806,Z3806⟩⟩,⟨⟨Z884,(R Z5272 u115 115),Z884,Z884⟩,⟨Z1829,(R (R Z5821 u109 109) u124 124),Z1829,Z1829⟩,⟨(R u57 Z3019 57),Z6732,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4240,(R (R Z7379 u99 99) u108 108),Z4240,Z4240⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4371 u93 93),(R (R Z7464 u80 80) u108 108),(R u1 Z13 1)⟩,⟨(R u84 Z998 84),(R (R Z5312 u124 124) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1920,(R (R Z5864 u115 115) u124 124),Z1920,Z1920⟩,⟨(R u126 Z3207 126),Z6770,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z267,(R (R Z4707 u115 115) u127 127),(R (R Z7708 u88 88) u108 108),Z267⟩,⟨(R u71 Z1174 71),(R Z5437 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2100 57),Z6138,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3469,Z6901,Z3469,Z3469⟩⟩,⟨⟨Z472,(R Z4849 u12 12),Z472,Z472⟩,⟨Z1398,(R (R Z5571 u93 93) u127 127),Z1398,Z1398⟩,⟨Z2402,(R Z6374 u99 99),Z2402,Z2402⟩,⟨Z3670,(R Z7064 u108 108),Z3670,Z3670⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5019 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5715 u124 124),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6602 u99 99),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3866,(R Z7261 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4455,(R Z7517 u88 88),(R u65 Z29 65)⟩,⟨Z1038,(R Z5344 u109 109),Z1038,Z1038⟩,⟨Z1957,Z5984,Z1957,Z1957⟩,⟨Z3317,Z6808,Z3317,Z3317⟩⟩,⟨⟨Z297,(R (R Z4743 u12 12) u109 109),(R Z7763 u108 108),Z297⟩,⟨(R u121 Z1270 121),(R Z5471 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2183 u108 108),Z6202,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3519,(R Z6936 u80 80),Z3519,Z3519⟩⟩,⟨⟨Z490,(R (R Z4875 u12 12) u127 127),Z490,Z490⟩,⟨(R Z1443 u124 124),Z5598,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2454,(R Z6422 u99 99),Z2454,Z2454⟩,⟨Z3715,Z7101,Z3715,Z3715⟩⟩,⟨⟨(R u71 Z749 71),(R Z5208 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,(R Z5759 u124 124),Z1726,Z1726⟩,⟨(R u120 (R u116 Z2905 116) 120),(R (R Z6640 u99 99) u108 108),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨(R Z3988 u12 12),Z7308,(R Z3988 u12 12),(R Z3988 u12 12)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4558 u109 109),Z7589,(R u1 Z45 1)⟩,⟨Z1077,Z5375,Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z6020,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3355,Z6851,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4791 u12 12) u109 109),(R Z7824 u99 99),(R u71 Z332 71)⟩,⟨Z1328,(R (R Z5509 u93 93) u100 100),Z1328,Z1328⟩,⟨(R (R Z2237 u99 99) u108 108),Z6262,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3572,(R Z6975 u99 99),Z3572,Z3572⟩⟩,⟨⟨Z543,Z4924,Z543,Z543⟩,⟨Z1555,(R Z5636 u124 124),Z1555,Z1555⟩,⟨(R u57 Z2512 57),(R Z6480 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3775,(R Z7145 u99 99),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z843 65),Z5243,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,(R (R Z5795 u109 109) u127 127),Z1782,Z1782⟩,⟨(R u121 Z2954 121),Z6708,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4047 u12 12) u127 127),Z7354,(R (R Z4047 u12 12) u127 127),(R (R Z4047 u12 12) u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R (R Z4631 u109 109) u115 115),(R Z7629 u108 108),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R Z1128 u88 88),(R (R Z5417 u124 124) u127 127),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z6074 u99 99),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3415,Z6884,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4822 u12 12) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,(R (R Z5534 u93 93) u109 109),Z1372,Z1372⟩,⟨(R Z2265 u12 12),(R Z6320 u80 80),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3620,Z7013,Z3620,Z3620⟩⟩,⟨⟨Z618,(R Z4968 u93 93),Z618,Z618⟩,⟨(R Z1604 u127 127),(R Z5673 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2735,(R Z6542 u99 99),Z2735,Z2735⟩,⟨Z3823,(R (R Z7198 u80 80) u108 108),Z3823,Z3823⟩⟩,⟨⟨(R u84 Z891 84),Z5278,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1839 u52 52),(R (R (R Z5830 u109 109) u115 115) u124 124),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z3029 57),(R Z6744 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4252 u127 127),(R (R Z7404 u80 80) u99 99),(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4392 u93 93) u109 109),(R (R Z7475 u80 80) u108 108),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5320,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1924,Z5954,Z1924,Z1924⟩,⟨(R u64 Z3217 64),(R Z6783 u80 80),(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R Z271 u8 8),(R Z4719 u127 127),(R (R Z7723 u88 88) u108 108),(R Z271 u8 8)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5442 u127 127),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u121 Z2123 121),Z6152,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3473,(R Z6910 u99 99),Z3473,Z3473⟩⟩,⟨⟨Z478,(R Z4859 u12 12),Z478,Z478⟩,⟨(R Z1416 u20 20),(R (R (R Z5579 u93 93) u115 115) u124 124),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2415,Z6384,Z2415,Z2415⟩,⟨Z3677,(R (R Z7071 u80 80) u88 88),Z3677,Z3677⟩⟩,⟨⟨Z687,(R (R Z5034 u109 109) u124 124),Z687,Z687⟩,⟨(R u1 Z1666 1),(R Z5732 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2836,Z6610,Z2836,Z2836⟩,⟨Z3882,(R (R Z7274 u99 99) u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4466 u127 127),(R Z7535 u108 108),(R u65 Z33 65)⟩,⟨Z1047,Z5348,Z1047,Z1047⟩,⟨Z1966,Z5992,Z1966,Z1966⟩,⟨Z3321,(R Z6818 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4750 u12 12) u127 127),(R Z7772 u108 108),(R u71 Z319 71)⟩,⟨(R Z1282 u93 93),(R (R Z5486 u109 109) u124 124),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2188 u108 108),Z6216,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3534,(R (R Z6942 u80 80) u108 108),Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z4882 u12 12) u109 109) u127 127),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5607 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2463,(R Z6434 u108 108),Z2463,Z2463⟩,⟨Z3725,Z7110,Z3725,Z3725⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R Z5221 u127 127),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1743,(R Z5768 u114 114),Z1743,Z1743⟩,⟨(R u57 Z2939 57),Z6656,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4002 u12 12) u100 100),Z7322,(R (R Z4002 u12 12) u100 100),(R (R Z4002 u12 12) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4583 u124 124),(R Z7593 u108 108),(R u65 Z65 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5388 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),Z6036,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3373,(R Z6859 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4797 u12 12) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1338,(R Z5514 u93 93),Z1338,Z1338⟩,⟨(R Z2241 u99 99),Z6276,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3585,(R Z6984 u88 88),Z3585,Z3585⟩⟩,⟨⟨Z575,(R Z4935 u124 124),Z575,Z575⟩,⟨Z1566,(R (R Z5645 u115 115) u124 124),Z1566,Z1566⟩,⟨(R u121 Z2550 121),(R Z6496 u88 88),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3782,(R Z7152 u99 99),Z3782,Z3782⟩⟩,⟨⟨(R u65 Z851 65),(R Z5251 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1790 u3 3),(R Z5801 u127 127),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u121 Z2959 121),Z6719,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4082,Z7361,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4650 u114 114),Z7643,(R u84 Z181 84)⟩,⟨(R u7 Z1137 7),(R (R Z5423 u93 93) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2064 120),(R Z6086 u108 108),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3427,Z6888,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z431 65),(R Z4829 u12 12),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,(R (R Z5550 u93 93) u127 127),Z1384,Z1384⟩,⟨Z2310,(R (R Z6334 u80 80) u108 108),Z2310,Z2310⟩,⟨Z3642,(R Z7031 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R Z625 u15 15),(R Z4979 u100 100),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1612,(R (R (R Z5685 u100 100) u109 109) u124 124),Z1612,Z1612⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6554 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3835,Z7217,Z3835,Z3835⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z5287 u109 109) u115 115),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1873,(R (R (R Z5837 u109 109) u124 124) u127 127),Z1873,Z1873⟩,⟨(R u121 Z3060 121),(R Z6753 u88 88),(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨(R Z4307 u124 124),(R (R Z7419 u80 80) u108 108),(R Z4307 u124 124),(R Z4307 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4416 u93 93) u124 124),Z7491,(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5326 u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1937,Z5962,Z1937,Z1937⟩,⟨Z3231,Z6793,Z3231,Z3231⟩⟩,⟨⟨Z289,(R (R Z4732 u124 124) u127 127),(R Z7737 u108 108),Z289⟩,⟨(R (R (R Z1208 u8 8) u20 20) u56 56),(R (R Z5453 u100 100) u127 127),(R (R (R Z1208 u8 8) u20 20) u56 56),(R (R (R Z1208 u8 8) u20 20) u56 56)⟩,⟨Z2138,(R Z6176 u80 80),Z2138,Z2138⟩,⟨Z3491,Z6920,Z3491,Z3491⟩⟩,⟨⟨Z482,(R (R Z4863 u12 12) u115 115),Z482,Z482⟩,⟨Z1423,(R (R (R Z5586 u93 93) u124 124) u127 127),Z1423,Z1423⟩,⟨Z2432,Z6400,Z2432,Z2432⟩,⟨Z3691,(R (R Z7078 u80 80) u108 108),Z3691,Z3691⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5046 u114 114) u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1695 65),(R (R Z5741 u114 114) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2842,Z6618,Z2842,Z2842⟩,⟨Z3931,(R Z7293 u80 80),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4486 u100 100),(R Z7557 u108 108),(R u1 Z37 1)⟩,⟨Z1062,(R Z5354 u100 100),Z1062,Z1062⟩,⟨Z1976,(R Z6002 u99 99),Z1976,Z1976⟩,⟨Z3325,(R Z6833 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4782 u12 12) u124 124),(R Z7783 u108 108),(R u71 Z324 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5497 u114 114) u124 124),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2198,(R Z6234 u80 80),Z2198,Z2198⟩,⟨Z3548,Z6954,Z3548,Z3548⟩⟩,⟨⟨Z522,(R (R (R Z4893 u12 12) u114 114) u127 127),Z522,Z522⟩,⟨(R u126 Z1541 126),(R Z5615 u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2482,(R Z6452 u88 88),Z2482,Z2482⟩,⟨Z3737,(R Z7120 u88 88),Z3737,Z3737⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R (R Z5230 u93 93) u115 115),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5778 u114 114) u127 127),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u57 Z2946 57),Z6672,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4018 u12 12) u109 109),Z7331,(R (R Z4018 u12 12) u109 109),(R (R Z4018 u12 12) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4590 u109 109),(R Z7601 u108 108),(R u65 Z69 65)⟩,⟨Z1108,(R Z5401 u124 124),Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R Z6044 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3382,(R Z6864 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4801 u12 12) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1346,(R (R Z5519 u93 93) u124 124),Z1346,Z1346⟩,⟨Z2247,(R Z6294 u80 80),Z2247,Z2247⟩,⟨Z3594,Z6992,Z3594,Z3594⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4950 u124 124),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R Z1578 u15 15),(R (R Z5652 u124 124) u127 127),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6512 u88 88),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3789,(R Z7159 u108 108),Z3789,Z3789⟩⟩,⟨⟨Z859,(R Z5266 u124 124),Z859,Z859⟩,⟨Z1822,(R (R Z5809 u115 115) u124 124),Z1822,Z1822⟩,⟨(R u121 Z2963 121),(R Z6724 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4098 u114 114),(R Z7370 u99 99),(R Z4098 u114 114),(R Z4098 u114 114)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4668 u124 124),Z7659,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5427 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2076 120),Z6106,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3443,Z6892,Z3443,Z3443⟩⟩,⟨⟨Z447,(R (R Z4836 u12 12) u124 124),Z447,Z447⟩,⟨Z1388,(R (R Z5557 u93 93) u124 124),Z1388,Z1388⟩,⟨(R (R Z2320 u46 46) u61 61),Z6352,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3649,Z7054,Z3649,Z3649⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4987,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1623,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1623,Z1623⟩,⟨Z2764,Z6570,Z2764,Z2764⟩,⟨Z3841,Z7228,Z3841,Z3841⟩⟩,⟨⟨Z928,(R Z5297 u127 127),Z928,Z928⟩,⟨Z1888,(R (R Z5846 u115 115) u127 127),Z1888,Z1888⟩,⟨(R (R Z3095 u52 52) u58 58),Z6759,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩,⟨Z4319,(R Z7444 u80 80),Z4319,Z4319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4363 u124 124),(R (R Z7457 u80 80) u108 108),(R u1 Z6 1)⟩,⟨(R u84 Z945 84),(R (R Z5306 u115 115) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1903,(R (R (R Z5856 u114 114) u115 115) u127 127),Z1903,Z1903⟩,⟨(R u126 Z3204 126),Z6767,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4688 u114 114) u124 124),(R (R Z7698 u88 88) u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),Z5434,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),Z6124,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3455,(R Z6897 u108 108),Z3455,Z3455⟩⟩,⟨⟨Z467,(R (R (R Z4843 u12 12) u100 100) u114 114),Z467,Z467⟩,⟨Z1393,(R (R (R Z5564 u93 93) u109 109) u124 124),Z1393,Z1393⟩,⟨(R u126 Z2393 126),Z6368,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3661,Z7060,Z3661,Z3661⟩⟩,⟨⟨Z657,(R (R Z5000 u100 100) u124 124),Z657,Z657⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5704 u100 100) u127 127),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6588 u108 108),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3862,(R Z7250 u99 99),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4440 u109 109),Z7507,(R u65 Z26 65)⟩,⟨Z1025,Z5341,Z1025,Z1025⟩,⟨Z1952,Z5974,Z1952,Z1952⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6802 u108 108),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z294,(R Z4738 u12 12),(R Z7751 u99 99),Z294⟩,⟨(R u57 Z1253 57),(R Z5463 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6194,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3505,(R Z6928 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z487,(R (R Z4870 u12 12) u114 114),Z487,Z487⟩,⟨Z1432,(R (R Z5592 u100 100) u114 114),Z1432,Z1432⟩,⟨(R (R Z2451 u109 109) u127 127),Z6416,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3710,(R Z7096 u88 88),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5056 u124 124) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1714,(R (R Z5752 u124 124) u127 127),Z1714,Z1714⟩,⟨(R u120 Z2854 120),(R Z6634 u99 99),(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨(R Z3982 u12 12),(R Z7299 u80 80),(R Z3982 u12 12),(R Z3982 u12 12)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4548 u124 124),(R (R Z7581 u88 88) u99 99),(R u1 Z42 1)⟩,⟨(R Z1074 u93 93),(R Z5371 u124 124),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1987 7),(R Z6014 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3351,(R Z6844 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4787 u12 12) u100 100),(R Z7808 u108 108),(R u71 Z329 71)⟩,⟨Z1320,(R Z5504 u124 124),Z1320,Z1320⟩,⟨Z2228,(R Z6252 u88 88),Z2228,Z2228⟩,⟨Z3568,Z6965,Z3568,Z3568⟩⟩,⟨⟨Z538,(R (R Z4900 u12 12) u127 127),Z538,Z538⟩,⟨(R Z1547 u93 93),(R Z5625 u109 109),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),(R Z6468 u99 99),(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩,⟨Z3754,(R Z7133 u108 108),Z3754,Z3754⟩⟩,⟨⟨(R u1 Z825 1),Z5237,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1770,(R (R Z5790 u109 109) u114 114),Z1770,Z1770⟩,⟨(R u121 Z2951 121),(R Z6690 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4042 u12 12) u124 124),(R (R Z7346 u88 88) u99 99),(R (R Z4042 u12 12) u124 124),(R (R Z4042 u12 12) u124 124)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4614 u124 124),(R (R Z7614 u99 99) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1125 u88 88),(R (R Z5411 u115 115) u127 127),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2052 u8 8),Z6062,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3390,Z6875,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4812 u12 12) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1363,(R (R (R Z5530 u93 93) u100 100) u124 124),Z1363,Z1363⟩,⟨Z2256,(R Z6312 u80 80),Z2256,Z2256⟩,⟨Z3611,(R Z7009 u99 99),Z3611,Z3611⟩⟩,⟨⟨Z599,(R Z4965 u127 127),Z599,Z599⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5666 u100 100) u114 114),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2635 u52 52),(R Z6532 u88 88),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3809,(R Z7181 u99 99),Z3809,Z3809⟩⟩,⟨⟨(R Z885 u20 20),(R Z5275 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1831,(R (R Z5822 u109 109) u127 127),Z1831,Z1831⟩,⟨(R u57 Z3020 57),Z6740,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4247 u124 124),(R Z7384 u108 108),(R Z4247 u124 124),(R Z4247 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4372 u93 93),(R (R Z7468 u80 80) u99 99),(R u1 Z14 1)⟩,⟨(R u84 Z999 84),Z5317,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1921 u109 109),(R (R Z5865 u115 115) u127 127),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u126 Z3208 126),(R Z6772 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4715 u124 124),(R (R Z7712 u88 88) u99 99),(R Z268 u8 8)⟩,⟨(R u71 Z1175 71),(R Z5438 u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),(R Z6142 u99 99),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3470,Z6903,Z3470,Z3470⟩⟩,⟨⟨Z473,(R (R Z4853 u12 12) u114 114),Z473,Z473⟩,⟨Z1401,(R (R (R Z5575 u93 93) u114 114) u124 124),Z1401,Z1401⟩,⟨Z2404,(R Z6376 u99 99),Z2404,Z2404⟩,⟨Z3671,Z7067,Z3671,Z3671⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5020 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5716 u127 127),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6604 u99 99),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3868,(R Z7265 u99 99),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4462 u124 124),(R (R Z7518 u88 88) u108 108),(R u65 Z30 65)⟩,⟨Z1041,Z5345,Z1041,Z1041⟩,⟨Z1961,(R Z5986 u88 88),Z1961,Z1961⟩,⟨Z3318,Z6810,Z3318,Z3318⟩⟩,⟨⟨Z298,(R (R Z4745 u12 12) u114 114),(R Z7769 u99 99),Z298⟩,⟨(R u121 Z1271 121),(R Z5472 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2185 u108 108),(R Z6206 u99 99),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3521,(R Z6937 u80 80),Z3521,Z3521⟩⟩,⟨⟨Z491,(R (R Z4876 u12 12) u109 109),Z491,Z491⟩,⟨Z1461,Z5601,Z1461,Z1461⟩,⟨Z2459,(R Z6424 u99 99),Z2459,Z2459⟩,⟨Z3716,(R Z7103 u108 108),Z3716,Z3716⟩⟩,⟨⟨(R u71 Z751 71),Z5209,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,(R Z5760 u127 127),Z1729,Z1729⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6642 u99 99),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨(R Z3992 u12 12),(R Z7309 u88 88),(R Z3992 u12 12),(R Z3992 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4562,(R Z7590 u99 99),(R u65 Z62 65)⟩,⟨Z1079,(R Z5377 u115 115),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z6028,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3357,(R Z6852 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4793 u12 12) u114 114),(R (R Z7827 u99 99) u108 108),(R u71 Z333 71)⟩,⟨Z1331,(R Z5510 u93 93),Z1331,Z1331⟩,⟨(R Z2238 u108 108),Z6264,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3575,Z6976,Z3575,Z3575⟩⟩,⟨⟨Z544,(R Z4925 u100 100),Z544,Z544⟩,⟨Z1557,(R Z5637 u127 127),Z1557,Z1557⟩,⟨(R u57 Z2515 57),Z6484,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3776,Z7146,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z845 65),(R Z5245 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u3 3),(R Z5796 u114 114),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u121 Z2955 121),Z6713,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4064,(R Z7355 u99 99),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R (R Z4643 u109 109) u124 124),(R Z7633 u88 88),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1129,(R Z5418 u93 93),Z1129,Z1129⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6076 u99 99),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3422,Z6885,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4824 u12 12) u93 93) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,(R (R Z5541 u93 93) u127 127),Z1373,Z1373⟩,⟨(R Z2267 u12 12),(R (R Z6324 u80 80) u99 99),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3632,(R (R Z7018 u99 99) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4971 u93 93) u109 109),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5674 u100 100) u114 114),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2738,Z6548,Z2738,Z2738⟩,⟨Z3824,Z7203,Z3824,Z3824⟩⟩,⟨⟨(R u84 Z892 84),Z5281,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1842 u52 52),(R (R (R Z5831 u109 109) u115 115) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z3030 57),Z6748,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4256,(R (R Z7407 u80 80) u108 108),Z4256,Z4256⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4396 u93 93),(R (R Z7479 u80 80) u108 108),(R (R u1 Z18 1) u3 3)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5322 u115 115),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1925,Z5956,Z1925,Z1925⟩,⟨(R u64 Z3219 64),(R (R Z6786 u80 80) u99 99),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z286,(R Z4720 u127 127),(R (R Z7729 u88 88) u108 108),Z286⟩,⟨(R (R (R Z1205 u8 8) u20 20) u56 56),(R Z5444 u100 100),(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R (R Z1205 u8 8) u20 20) u56 56)⟩,⟨(R u121 Z2125 121),(R Z6154 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3475,(R Z6913 u108 108),Z3475,Z3475⟩⟩,⟨⟨Z479,(R (R Z4860 u12 12) u109 109),Z479,Z479⟩,⟨(R (R Z1419 u12 12) u20 20),(R (R (R Z5580 u93 93) u115 115) u127 127),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R Z2423 u15 15),(R Z6386 u108 108),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3679,(R Z7073 u80 80),Z3679,Z3679⟩⟩,⟨⟨Z695,(R Z5040 u124 124),Z695,Z695⟩,⟨(R u1 Z1672 1),(R Z5733 u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2837,Z6612,Z2837,Z2837⟩,⟨Z3884,(R Z7279 u108 108),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4467 u127 127),(R Z7542 u108 108),(R u65 Z34 65)⟩,⟨Z1049,(R Z5350 u124 124),Z1049,Z1049⟩,⟨Z1971,Z5996,Z1971,Z1971⟩,⟨Z3322,(R Z6825 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4772 u12 12) u100 100),Z7775,(R u71 Z320 71)⟩,⟨Z1288,(R (R Z5487 u109 109) u127 127),Z1288,Z1288⟩,⟨Z2189,(R Z6218 u108 108),Z2189,Z2189⟩,⟨Z3545,Z6951,Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R Z4887 u12 12) u124 124),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5608,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u64 Z2464 64),(R Z6436 u108 108),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3727,(R Z7111 u99 99),Z3727,Z3727⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R Z5222 u93 93),(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1756,(R Z5772 u124 124),Z1756,Z1756⟩,⟨(R u57 Z2940 57),(R Z6658 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4010 u12 12),(R Z7325 u99 99),(R Z4010 u12 12),(R Z4010 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4584 u124 124),Z7594,(R u65 Z66 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5389 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z6038,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3375,Z6860,Z3375,Z3375⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R (R Z4798 u12 12) u127 127),(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,⟨Z1339,(R (R Z5515 u93 93) u114 114),Z1339,Z1339⟩,⟨Z2243,(R Z6280 u108 108),Z2243,Z2243⟩,⟨Z3589,(R (R Z6985 u88 88) u99 99),Z3589,Z3589⟩⟩,⟨⟨Z580,(R Z4936 u127 127),Z580,Z580⟩,⟨Z1568,(R (R Z5646 u115 115) u127 127),Z1568,Z1568⟩,⟨(R u121 Z2551 121),(R Z6500 u88 88),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3783,(R Z7153 u99 99),Z3783,Z3783⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5256 u100 100) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1791 u3 3),(R (R Z5805 u114 114) u124 124),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u121 Z2960 121),(R Z6720 u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4086,Z7362,Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4654 u115 115),Z7652,(R u84 Z184 84)⟩,⟨(R u7 Z1139 7),(R Z5424 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2070 120),Z6092,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3428,Z6889,Z3428,Z3428⟩⟩,⟨⟨Z436,(R (R Z4830 u12 12) u109 109),Z436,Z436⟩,⟨Z1385,(R (R Z5551 u93 93) u109 109),Z1385,Z1385⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6340 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3644,(R Z7046 u99 99),Z3644,Z3644⟩⟩,⟨⟨(R Z646 u93 93),Z4982,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1614,(R (R (R Z5686 u100 100) u109 109) u127 127),Z1614,Z1614⟩,⟨Z2757,Z6560,Z2757,Z2757⟩,⟨Z3837,(R Z7220 u99 99),Z3837,Z3837⟩⟩,⟨⟨Z907,(R (R Z5290 u109 109) u124 124),Z907,Z907⟩,⟨Z1876,(R (R Z5841 u114 114) u124 124),Z1876,Z1876⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),Z6754,(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩,⟨(R Z4308 u124 124),(R (R Z7430 u80 80) u108 108),(R Z4308 u124 124),(R Z4308 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4419 u93 93) u127 127),(R Z7494 u99 99),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5327 u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5964,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z3237 u61 61),Z6794,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z290,(R Z4734 u12 12),(R Z7741 u99 99),Z290⟩,⟨Z1235,Z5454,Z1235,Z1235⟩,⟨Z2151,Z6180,Z2151,Z2151⟩,⟨Z3498,Z6922,Z3498,Z3498⟩⟩,⟨⟨Z483,(R (R Z4866 u12 12) u124 124),Z483,Z483⟩,⟨(R u84 Z1425 84),(R Z5587 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2434,Z6404,Z2434,Z2434⟩,⟨Z3692,Z7085,Z3692,Z3692⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z5049 u115 115) u124 124),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1703 65),(R (R Z5742 u114 114) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2848 u56 56),Z6620,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3939,(R Z7295 u80 80),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4506 u100 100) u124 124),(R Z7561 u108 108),(R u1 Z38 1)⟩,⟨(R Z1070 u93 93),(R Z5356 u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1977,(R Z6004 u99 99),Z1977,Z1977⟩,⟨Z3326,(R (R Z6835 u88 88) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4783 u12 12) u127 127),(R Z7787 u108 108),(R u71 Z325 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5498 u114 114) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2206,(R Z6236 u80 80),Z2206,Z2206⟩,⟨Z3550,(R Z6955 u108 108),Z3550,Z3550⟩⟩,⟨⟨Z523,(R (R Z4894 u12 12) u115 115),Z523,Z523⟩,⟨(R u126 Z1542 126),(R Z5616 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6454,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3738,(R Z7122 u88 88),Z3738,Z3738⟩⟩,⟨⟨Z811,(R Z5231 u93 93),Z811,Z811⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5781 u115 115) u124 124),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u57 Z2947 57),(R Z6674 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4020 u12 12) u109 109),Z7333,(R (R Z4020 u12 12) u109 109),(R (R Z4020 u12 12) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4594,(R Z7605 u99 99),(R u65 Z70 65)⟩,⟨Z1110,(R Z5402 u127 127),Z1110,Z1110⟩,⟨(R u71 Z2023 71),Z6048,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3384,(R (R Z6865 u99 99) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z398 1),(R Z4804 u12 12),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1347,(R (R Z5520 u93 93) u127 127),Z1347,Z1347⟩,⟨Z2248,(R Z6296 u80 80),Z2248,Z2248⟩,⟨Z3595,(R Z6997 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4951 u127 127),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R Z1579 u15 15),(R (R Z5661 u100 100) u124 124),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6516 u88 88),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3801,Z7162,Z3801,Z3801⟩⟩,⟨⟨Z864,(R Z5267 u127 127),Z864,Z864⟩,⟨Z1823,(R (R Z5810 u115 115) u127 127),Z1823,Z1823⟩,⟨(R u121 Z2964 121),(R Z6727 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4116 u124 124),(R Z7373 u108 108),(R Z4116 u124 124),(R Z4116 u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4670 u127 127),Z7661,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5429 u93 93) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2078 u100 100),Z6108,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3445,Z6893,Z3445,Z3445⟩⟩,⟨⟨Z459,(R (R Z4837 u12 12) u127 127),Z459,Z459⟩,⟨Z1389,(R (R Z5558 u93 93) u127 127),Z1389,Z1389⟩,⟨(R u126 Z2386 126),Z6356,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3651,Z7055,Z3651,Z3651⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4989 u124 124),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u64 Z1624 64),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2766,Z6572,Z2766,Z2766⟩,⟨Z3854,(R Z7234 u108 108),Z3854,Z3854⟩⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R (R Z5301 u114 114) u124 124),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1893,(R Z5848 u124 124),Z1893,Z1893⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6760 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,⟨Z4320,(R (R Z7446 u80 80) u99 99),Z4320,Z4320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4364 u124 124),(R (R Z7461 u80 80) u99 99),(R u1 Z7 1)⟩,⟨(R u84 Z948 84),(R Z5308 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1909,(R (R Z5859 u114 114) u127 127),Z1909,Z1909⟩,⟨(R u126 Z3205 126),(R Z6768 u88 88),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4691 u114 114) u127 127),(R (R Z7701 u88 88) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5435 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2097 57),(R Z6128 u88 88),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3456,Z6898,Z3456,Z3456⟩⟩,⟨⟨Z469,(R (R (R Z4847 u12 12) u100 100) u124 124),Z469,Z469⟩,⟨Z1394,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1394,Z1394⟩,⟨(R u126 Z2394 126),Z6370,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3663,(R Z7061 u99 99),Z3663,Z3663⟩⟩,⟨⟨Z663,(R (R Z5001 u100 100) u127 127),Z663,Z663⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R (R Z5707 u100 100) u124 124) u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u126 Z2806 126),Z6592,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3863,Z7252,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4444,(R Z7508 u108 108),(R u65 Z27 65)⟩,⟨Z1027,Z5342,Z1027,Z1027⟩,⟨Z1954,Z5976,Z1954,Z1954⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6805,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z295,(R (R Z4739 u12 12) u100 100),(R Z7755 u108 108),Z295⟩,⟨(R u57 Z1254 57),Z5466,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2171,Z6196,Z2171,Z2171⟩,⟨Z3506,(R Z6932 u80 80),Z3506,Z3506⟩⟩,⟨⟨Z488,(R (R Z4871 u12 12) u115 115),Z488,Z488⟩,⟨(R u84 Z1434 84),(R (R Z5596 u100 100) u124 124),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2452 u127 127),Z6418,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3712,Z7097,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z746 71),(R Z5206 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1723,Z5754,Z1723,Z1723⟩,⟨(R u120 Z2855 120),(R Z6636 u99 99),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨(R Z3984 u12 12),(R (R Z7300 u80 80) u99 99),(R Z3984 u12 12),(R Z3984 u12 12)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4552 u127 127),(R (R Z7584 u88 88) u108 108),(R u1 Z43 1)⟩,⟨(R Z1075 u93 93),(R Z5372 u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1990 7),(R Z6016 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3352,Z6848,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z330 71),(R Z4789 u12 12),(R Z7812 u108 108),(R u71 Z330 71)⟩,⟨Z1322,(R Z5505 u127 127),Z1322,Z1322⟩,⟨Z2234,Z6256,Z2234,Z2234⟩,⟨Z3569,(R Z6967 u108 108),Z3569,Z3569⟩⟩,⟨⟨Z540,(R (R (R Z4903 u12 12) u124 124) u127 127),Z540,Z540⟩,⟨Z1553,(R (R Z5630 u109 109) u124 124),Z1553,Z1553⟩,⟨Z2507,Z6472,Z2507,Z2507⟩,⟨Z3756,Z7137,Z3756,Z3756⟩⟩,⟨⟨(R u1 Z827 1),Z5238,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1771,(R Z5792 u109 109),Z1771,Z1771⟩,⟨(R u121 Z2952 121),(R Z6698 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4044 u12 12) u124 124),(R (R Z7349 u88 88) u108 108),(R (R Z4044 u12 12) u124 124),(R (R Z4044 u12 12) u124 124)⟩⟩⟩,⟨⟨⟨Z141,(R Z4616 u124 124),(R Z7617 u99 99),Z141⟩,⟨(R Z1126 u88 88),(R Z5413 u124 124),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),Z6068,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3412,(R Z6878 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4813 u12 12) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1364,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1364,Z1364⟩,⟨Z2259,(R Z6316 u80 80),Z2259,Z2259⟩,⟨Z3613,Z7010,Z3613,Z3613⟩⟩,⟨⟨Z605,(R Z4966 u93 93),Z605,Z605⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5670 u100 100) u124 124),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2637 u52 52),Z6536,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3818,(R Z7184 u108 108),Z3818,Z3818⟩⟩,⟨⟨(R Z887 u20 20),(R Z5276 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1833,(R (R (R Z5826 u109 109) u114 114) u124 124),Z1833,Z1833⟩,⟨(R u57 Z3021 57),(R Z6741 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4248 u124 124),(R Z7392 u108 108),(R Z4248 u124 124),(R Z4248 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4382 u93 93),(R (R Z7469 u80 80) u99 99),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5318,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1922 u109 109),(R (R (R Z5868 u115 115) u124 124) u127 127),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u126 Z3209 126),Z6773,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4716 u124 124),(R (R (R Z7714 u88 88) u99 99) u108 108),(R Z269 u8 8)⟩,⟨(R Z1177 u88 88),Z5439,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u121 Z2117 121),(R Z6144 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3471,Z6905,Z3471,Z3471⟩⟩,⟨⟨Z476,(R (R Z4857 u12 12) u124 124),Z476,Z476⟩,⟨Z1407,(R (R (R Z5576 u93 93) u114 114) u127 127),Z1407,Z1407⟩,⟨Z2407,Z6380,Z2407,Z2407⟩,⟨Z3674,(R Z7068 u80 80),Z3674,Z3674⟩⟩,⟨⟨Z683,(R Z5027 u124 124),Z683,Z683⟩,⟨Z1659,(R Z5724 u127 127),Z1659,Z1659⟩,⟨(R u126 Z2818 126),Z6606,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3875,(R Z7268 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4463 u124 124),Z7522,(R u65 Z31 65)⟩,⟨Z1044,(R Z5346 u114 114),Z1044,Z1044⟩,⟨Z1963,(R Z5988 u88 88),Z1963,Z1963⟩,⟨Z3319,(R Z6811 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15),(R (R Z4746 u12 12) u115 115),Z7770,(R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15)⟩,⟨(R u121 Z1276 121),(R Z5479 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2186 u108 108),(R Z6208 u99 99),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3524,(R Z6938 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z492,(R (R Z4879 u12 12) u109 109),Z492,Z492⟩,⟨Z1464,(R Z5602 u114 114),Z1464,Z1464⟩,⟨Z2461,Z6428,Z2461,Z2461⟩,⟨Z3718,Z7106,Z3718,Z3718⟩⟩,⟨⟨(R Z754 u80 80),Z5218,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1734,(R (R Z5766 u109 109) u124 124),Z1734,Z1734⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6644 u99 99),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨(R (R Z3996 u12 12) u93 93),(R Z7313 u99 99),(R (R Z3996 u12 12) u93 93),(R (R Z3996 u12 12) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4564,Z7591,(R u65 Z63 65)⟩,⟨Z1082,(R Z5380 u124 124),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z6030,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3359,(R Z6856 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4794 u12 12) u115 115),(R Z7843 u108 108),(R u71 Z361 71)⟩,⟨Z1336,(R Z5511 u93 93),Z1336,Z1336⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6268 u99 99),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3581,(R Z6978 u108 108),Z3581,Z3581⟩⟩,⟨⟨Z545,Z4928,Z545,Z545⟩,⟨Z1560,(R (R Z5641 u114 114) u124 124),Z1560,Z1560⟩,⟨(R u57 Z2518 57),Z6492,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3778,(R Z7148 u108 108),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z847 65),(R Z5246 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1788 u3 3),Z5798,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u121 Z2956 121),Z6714,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4068 u93 93),Z7356,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R Z4644 u109 109) u124 124),(R (R Z7636 u88 88) u99 99),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u7 Z1132 7),(R Z5420 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,Z6080,Z2058,Z2058⟩,⟨Z3424,(R Z6886 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4825 u12 12) u93 93) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,(R (R Z5545 u93 93) u114 114),Z1375,Z1375⟩,⟨(R Z2268 u12 12),(R Z6328 u80 80),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3633,(R Z7023 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4977 u93 93) u124 124),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1606,(R (R Z5678 u100 100) u124 124),Z1606,Z1606⟩,⟨(R (R Z2740 u54 54) u61 61),Z6550,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3830,(R Z7204 u88 88),Z3830,Z3830⟩⟩,⟨⟨(R u84 Z901 84),(R Z5283 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1844 u52 52),(R (R Z5833 u109 109) u124 124),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z3031 57),(R Z6749 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4264,(R Z7413 u80 80),Z4264,Z4264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4408 u93 93),(R (R Z7483 u80 80) u108 108),(R u65 Z19 65)⟩,⟨(R u84 Z1010 84),Z5323,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1928,Z5958,Z1928,Z1928⟩,⟨(R u64 Z3220 64),(R Z6788 u80 80),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z287,(R (R Z4730 u124 124) u127 127),Z7733,Z287⟩,⟨(R (R Z1206 u8 8) u56 56),(R Z5447 u100 100),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨(R Z2131 u109 109),Z6168,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3488,Z6918,Z3488,Z3488⟩⟩,⟨⟨Z480,(R Z4861 u12 12),Z480,Z480⟩,⟨Z1421,(R (R Z5582 u93 93) u124 124),Z1421,Z1421⟩,⟨(R Z2425 u15 15),Z6392,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3689,(R Z7074 u80 80),Z3689,Z3689⟩⟩,⟨⟨(R Z699 u80 80),(R Z5041 u127 127),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1692 65),(R Z5736 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2839,(R Z6614 u108 108),Z2839,Z2839⟩,⟨(R Z3895 u12 12),(R Z7283 u108 108),(R Z3895 u12 12),(R Z3895 u12 12)⟩⟩⟩,⟨⟨⟨Z35,(R Z4468 u127 127),(R Z7547 u99 99),Z35⟩,⟨Z1053,(R Z5351 u127 127),Z1053,Z1053⟩,⟨Z1974,Z5998,Z1974,Z1974⟩,⟨Z3323,(R Z6831 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z321 71),(R Z4774 u12 12),(R Z7777 u99 99),(R u71 Z321 71)⟩,⟨Z1290,(R Z5492 u124 124),Z1290,Z1290⟩,⟨Z2194,Z6224,Z2194,Z2194⟩,⟨Z3546,(R Z6952 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R Z4888 u12 12) u127 127),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5610,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2472,Z6440,Z2472,Z2472⟩,⟨Z3729,Z7112,Z3729,Z3729⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R Z5226 u93 93),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5773 u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u57 Z2941 57),(R Z6660 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4012 u12 12),Z7326,(R Z4012 u12 12),(R Z4012 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4586 u127 127),Z7596,(R u65 Z67 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5395 u109 109) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z6040,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3376,Z6862,Z3376,Z3376⟩⟩,⟨⟨Z387,(R (R Z4799 u12 12) u93 93),Z387,Z387⟩,⟨Z1340,(R (R Z5516 u93 93) u115 115),Z1340,Z1340⟩,⟨Z2244,Z6284,Z2244,Z2244⟩,⟨Z3591,(R (R Z6988 u88 88) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z586,Z4937,Z586,Z586⟩,⟨(R Z1574 u15 15),(R Z5648 u124 124),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R (R Z2556 u114 114) u115 115),(R Z6502 u88 88),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,⟨Z3784,(R (R Z7154 u99 99) u108 108),Z3784,Z3784⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5257 u100 100) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,(R (R Z5806 u114 114) u127 127),Z1819,Z1819⟩,⟨(R u121 Z2961 121),Z6721,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4092 u109 109),Z7364,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4666 u124 124),(R Z7653 u99 99),(R Z189 u100 100)⟩,⟨(R u7 Z1141 7),(R (R Z5425 u93 93) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,Z6100,Z2071,Z2071⟩,⟨Z3430,(R Z6890 u88 88),Z3430,Z3430⟩⟩,⟨⟨Z440,(R (R Z4832 u12 12) u114 114),Z440,Z440⟩,⟨Z1386,(R Z5552 u93 93),Z1386,Z1386⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6348 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3645,(R Z7049 u108 108),Z3645,Z3645⟩⟩,⟨⟨(R Z647 u109 109),(R Z4983 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u64 Z1615 64),(R (R Z5691 u100 100) u124 124),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2758,Z6566,Z2758,Z2758⟩,⟨Z3839,(R Z7223 u108 108),Z3839,Z3839⟩⟩,⟨⟨(R Z915 u114 114),(R (R Z5291 u109 109) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1879,(R (R Z5842 u114 114) u127 127),Z1879,Z1879⟩,⟨(R u64 Z3078 64),Z6756,(R u64 Z3078 64),(R u64 Z3078 64)⟩,⟨(R Z4311 u127 127),(R (R (R Z7437 u80 80) u88 88) u99 99),(R Z4311 u127 127),(R Z4311 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4420 u93 93) u127 127),(R Z7497 u108 108),(R u65 Z23 65)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z5338 u93 93) u124 124),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5968,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6795 u88 88),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z291,(R Z4735 u12 12),(R Z7744 u108 108),Z291⟩,⟨(R u57 Z1239 57),Z5457,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6184,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3500,Z6923,Z3500,Z3500⟩⟩,⟨⟨Z484,(R (R Z4867 u12 12) u127 127),Z484,Z484⟩,⟨Z1426,(R Z5588 u100 100),Z1426,Z1426⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6408 u88 88),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3696,Z7089,Z3696,Z3696⟩⟩,⟨⟨Z703,(R (R Z5050 u115 115) u127 127),Z703,Z703⟩,⟨(R u65 Z1704 65),(R (R Z5745 u115 115) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2849 u56 56),Z6626,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3947,(R (R Z7296 u80 80) u88 88),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4508 u100 100) u124 124),Z7568,(R u1 Z39 1)⟩,⟨(R Z1071 u93 93),(R (R Z5361 u100 100) u124 124),(R Z1071 u93 93),(R Z1071 u93 93)⟩,⟨(R u7 Z1981 7),Z6008,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3328,Z6840,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z326 71),(R Z4784 u12 12),(R Z7798 u99 99),(R u71 Z326 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5499 u115 115),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2207,Z6240,Z2207,Z2207⟩,⟨Z3563,Z6956,Z3563,Z3563⟩⟩,⟨⟨Z525,(R (R (R Z4896 u12 12) u115 115) u124 124),Z525,Z525⟩,⟨(R u126 Z1544 126),(R Z5619 u114 114),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6456,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3739,(R (R Z7124 u88 88) u108 108),Z3739,Z3739⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5233 u93 93) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u114 114),(R (R Z5782 u115 115) u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6676 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4022 u12 12),(R Z7336 u99 99),(R Z4022 u12 12),(R Z4022 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4595,(R Z7608 u108 108),(R u65 Z71 65)⟩,⟨Z1119,(R (R Z5406 u114 114) u124 124),Z1119,Z1119⟩,⟨(R Z2024 u99 99),Z6052,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3385,(R Z6866 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4807 u12 12) u114 114),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1349,(R (R Z5521 u93 93) u100 100),Z1349,Z1349⟩,⟨Z2250,(R Z6300 u80 80),Z2250,Z2250⟩,⟨Z3596,Z7001,Z3596,Z3596⟩⟩,⟨⟨(R Z596 u108 108),Z4953,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1584,(R (R Z5662 u100 100) u127 127),Z1584,Z1584⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6518 u88 88) u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3803,(R Z7163 u108 108),Z3803,Z3803⟩⟩,⟨⟨Z873,Z5270,Z873,Z873⟩,⟨Z1825,(R (R Z5816 u124 124) u127 127),Z1825,Z1825⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6728,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4120 u127 127),(R Z7377 u99 99),(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4671 u127 127),(R (R Z7690 u88 88) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5430 u93 93) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z6112 u80 80),Z2083,Z2083⟩,⟨Z3446,(R Z6894 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4839 u12 12) u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1390,(R (R Z5559 u93 93) u109 109),Z1390,Z1390⟩,⟨(R u126 Z2388 126),(R Z6360 u88 88),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3653,Z7056,Z3653,Z3653⟩⟩,⟨⟨Z652,(R Z4990 u127 127),Z652,Z652⟩,⟨(R u64 Z1626 64),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2767,(R Z6576 u99 99),Z2767,Z2767⟩,⟨Z3858,(R Z7238 u88 88),Z3858,Z3858⟩⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R (R Z5302 u114 114) u127 127),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1894,(R Z5849 u127 127),Z1894,Z1894⟩,⟨(R u126 Z3197 126),Z6761,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨Z4332,(R (R Z7449 u80 80) u108 108),Z4332,Z4332⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37436 ok37436)
