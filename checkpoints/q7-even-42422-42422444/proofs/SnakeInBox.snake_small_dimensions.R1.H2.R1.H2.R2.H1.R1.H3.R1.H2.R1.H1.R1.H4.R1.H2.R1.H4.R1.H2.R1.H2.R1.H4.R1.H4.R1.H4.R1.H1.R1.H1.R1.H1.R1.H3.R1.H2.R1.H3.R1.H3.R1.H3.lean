import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s39884 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424567) (lf 7010501426313609642016) (lf 90117)) (node (lf 53328528777233) (lf 1080990363466727526) (lf 53328528777233) (lf 53328528777233)) (node (lf 15638077577) (lf 1008908577555300406) (lf 15638077577) (lf 15638077577)) (node (lf 1859683) (lf 7969669054559328321544) (lf 1859683) (lf 1859683))) (node (node (lf 106507) (lf 3457381) (lf 8560172046994641551398) (lf 106507)) (node (lf 1333122667058085924) (lf 1080958476085461032) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 14966972615) (lf 7822338327135587500096) (lf 14966972615) (lf 14966972615)) (node (lf 15906463915) (lf 7305577262904345001996) (lf 15906463915) (lf 15906463915))) (node (node (lf 1712273) (lf 9328574504) (lf 1712273) (lf 1712273)) (node (lf 12550824083) (lf 1080987063388209192) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 8855419057754612645974) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023669) (lf 7969687075554907602964) (lf 2023669) (lf 2023669))) (node (node (lf 102814874558611) (lf 117653515976715) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575585) (lf 119859250413626) (lf 12953575585) (lf 12953575585)) (node (lf 14832853149) (lf 134702523744288) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 8191075027137100775446) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204359) (lf 3162439) (lf 909828290536620064) (lf 1204359)) (node (lf 1008911880453079184) (lf 7822194192156302082076) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13758980291) (lf 1035940071326974006) (lf 13758980291) (lf 13758980291)) (node (lf 1892455) (lf 8560009900915381501960) (lf 1892455) (lf 1892455))) (node (node (lf 112711552868493) (lf 3375473) (lf 891817192172601406) (lf 112711552868493)) (node (lf 6862972516324592599178) (lf 102258474139688) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15101206735) (lf 8855446067257749012544) (lf 15101206735) (lf 15101206735)) (node (lf 1957999) (lf 6125012663782550487052) (lf 1957999) (lf 1957999))) (node (node (lf 5704425491) (lf 11543085067) (lf 5704425491) (lf 5704425491)) (node (lf 1531963) (lf 117659287601196) (lf 1531963) (lf 1531963)) (node (lf 8191327264458147414166) (lf 8855446081551400173658) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 7305649324896429572116) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946378261) (lf 981886982408585274) (lf 1946378261) (lf 1946378261)) (node (lf 8338874188302428700867) (lf 139650862661696) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 105785658228184424664121374) (lf 134703731900490) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326217) (lf 8191102048734865047574) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 7969741127546529169444) (lf 4630618117)) (node (lf 1351717) (lf 1035913683047727132) (lf 1351717) (lf 1351717)) (node (lf 121509793849541) (lf 1080987063388209206) (lf 121509793849541) (lf 121509793849541)) (node (lf 128108608413863) (lf 8781415865796572561416) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370723245044590002182) (lf 3473785) (lf 1071965575314260038) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 1080966172666970152) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 8486466156383682871372) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735759) (lf 7969714092754625363980) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5838725143) (lf 14228185172) (lf 5838725143) (lf 5838725143)) (node (lf 532509) (lf 7822338316140471222316) (lf 532509) (lf 532509)) (node (lf 123709622509781) (lf 9372026976508780085344) (lf 123709622509781) (lf 123709622509781)) (node (lf 1693419988264484952) (lf 882806691967041556) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 121506572181645) (lf 1144019867529101376) (lf 121506572181645) (lf 121506572181645)) (node (lf 954875284410613892) (lf 136353669906516) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 140202699612319) (lf 5682227753418909384712) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293463) (lf 7453367393773962166294) (lf 3293463) (lf 3293463)))) (node (node (node (lf 73735) (lf 3473755) (lf 8781623046772594769956) (lf 73735)) (node (lf 56628540137507) (lf 963856088875843612) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436465223) (lf 9150449853951027707962) (lf 5436465223) (lf 5436465223)) (node (lf 62129454243881) (lf 7969903241739952013320) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1187857) (lf 774704906874748956) (lf 8560226106682844512324) (lf 1187857)) (node (lf 16174669997) (lf 116554944118824) (lf 16174669997) (lf 16174669997)) (node (lf 1531272257522516036) (lf 8855401042256591503444) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 132507192107241) (lf 5903633724897170210836) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5972959253) (lf 15435874315) (lf 5972959253) (lf 5972959253)) (node (lf 106115691405487) (lf 12482723894) (lf 106115691405487) (lf 106115691405487)) (node (lf 1558295504352788506) (lf 1103509461182251016) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2089087) (lf 7969930269934786052116) (lf 2089087) (lf 2089087))) (node (node (lf 6375858207) (lf 1008923970718318603) (lf 6375858207) (lf 6375858207)) (node (lf 15637995717) (lf 126458870415456) (lf 15637995717) (lf 15637995717)) (node (lf 1585320401457250336) (lf 828743704423596040) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309863) (lf 6272613645666841002010) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286731) (lf 3277117) (lf 7969732118148251156512) (lf 286731)) (node (lf 87046201075363972919820304) (lf 1117024658312331376) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1044949476048404616) (lf 1116994970222805046) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 6913024035) (lf 6051225685288554807304) (lf 6913024035) (lf 6913024035))) (node (node (lf 1155211) (lf 3408231) (lf 7969930279830390702118) (lf 1155211)) (node (lf 1400875) (lf 12482723880) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 8855355995265201438784) (lf 1712209) (lf 1712209)) (node (lf 15235375275) (lf 8191020978444014092300) (lf 15235375275) (lf 15235375275))) (node (node (lf 1812127763) (lf 117656804573224) (lf 1812127763) (lf 1812127763)) (node (lf 65424633159703) (lf 136347495727144) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 8855446079352376918102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023651) (lf 7010483405318030360596) (lf 2023651) (lf 2023651))) (node (node (lf 120407194820755) (lf 9060515894) (lf 120407194820755) (lf 120407194820755)) (node (lf 5033730115) (lf 131953878499386) (lf 5033730115) (lf 5033730115)) (node (lf 14832804045) (lf 1103490771363348516) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 828752501456273430) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 3293511) (lf 1044936279357980704) (lf 1335435)) (node (lf 2885984291) (lf 105563585773596) (lf 2885984291) (lf 2885984291)) (node (lf 14698504387) (lf 981902372551442486) (lf 14698504387) (lf 14698504387)) (node (lf 61029808136231) (lf 7453223270889304653832) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552966797) (lf 3482023) (lf 999903583229689918) (lf 112711552966797)) (node (lf 3020201997) (lf 117653515976744) (lf 3020201997) (lf 3020201997)) (node (lf 16174948557) (lf 1144019866924908608) (lf 16174948557) (lf 16174948557)) (node (lf 69826572574767) (lf 7305604284502109274124) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108525670547) (lf 1116987274916986924) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911276715) (lf 126455380754476) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076798001593970114710) (lf 1144034160576069722) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800631) (lf 8191093040436098662420) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214830093) (lf 1080966172666970123) (lf 2214830093) (lf 2214830093)) (node (lf 46734412128261) (lf 123158993305676) (lf 46734412128261) (lf 46734412128261)) (node (lf 123710025195727) (lf 134705745166440) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260685) (lf 855785094336987158) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9463472261) (lf 3424597) (lf 882806693040783396) (lf 9463472261)) (node (lf 10773348921001831055364) (lf 7896071240443822080028) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 121510062301325) (lf 131948912345142) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407143297191) (lf 936849886690279432) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433745) (lf 3219847) (lf 999913478834339920) (lf 1433745)) (node (lf 7449600047) (lf 1008911876090232872) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 1035940071327170636) (lf 14430150867) (lf 14430150867)) (node (lf 16040911023) (lf 8560027917512914272268) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171532435) (lf 14362001419) (lf 118208171532435) (lf 118208171532435)) (node (lf 35738356244535) (lf 9371864818334892130348) (lf 35738356244535) (lf 35738356244535)) (node (lf 136904298930391) (lf 1144040757645852772) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775456441) (lf 999900282278887444) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 990878240020267148) (lf 1008918473160097803) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736546106338197510) (lf 14362116182) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8265145767599913156766) (lf 828739306377019400) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195163) (lf 8191246163922941165590) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122439) (lf 3277151) (lf 855785095410728998) (lf 1122439)) (node (lf 88859811120682653817520134) (lf 9150593952646429409308) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6375989323) (lf 8265096210403906191418) (lf 6375989323) (lf 6375989323)) (node (lf 66527500738601) (lf 8781623031379431981064) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214731785) (lf 10469212171) (lf 8191327255104513048646) (lf 2214731785)) (node (lf 16174653585) (lf 1144030862041055272) (lf 16174653585) (lf 16174653585)) (node (lf 1531272257522401300) (lf 8486511196778003169364) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16175194321) (lf 7305586274501646270484) (lf 16175194321) (lf 16175194321))) (node (node (lf 1261056276323024904) (lf 16644104312) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 140200686117023) (lf 14362001462) (lf 140200686117023) (lf 140200686117023)) (node (lf 122610245066955) (lf 1103509461450686476) (lf 122610245066955) (lf 122610245066955)) (node (lf 1720444884563509310) (lf 8781695095570539806740) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14966595743) (lf 1008926169741606923) (lf 14966595743) (lf 14966595743)) (node (lf 14027382921) (lf 15435874404) (lf 14027382921) (lf 14027382921)) (node (lf 123710025212065) (lf 8191020976244990836744) (lf 123710025212065) (lf 123710025212065)) (node (lf 3457321) (lf 7674566195271317061658) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548899) (lf 3408193) (lf 7453232291282698944544) (lf 548899)) (node (lf 106113677893777) (lf 10469310492) (lf 106113677893777) (lf 106113677893777)) (node (lf 1663051) (lf 1008911876090232886) (lf 1663051) (lf 1663051)) (node (lf 1859779) (lf 828750301493461000) (lf 1859779) (lf 1859779))) (node (node (lf 1155085) (lf 3342697) (lf 8560262118987189125158) (lf 1155085)) (node (lf 10994520702000933650442) (lf 14362001448) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 62128917192721) (lf 9371900858127027437632) (lf 62128917192721) (lf 62128917192721)) (node (lf 129757540335786) (lf 828744804203675660) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 14161191059) (lf 126452897726504) (lf 14161191059) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 1144040757645852712) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610110881943) (lf 1117010363385938006) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 7969714097152671875092) (lf 1859763) (lf 1859763))) (node (node (lf 8043492070650799079562) (lf 131948911968267) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624713411) (lf 116561118134336) (lf 13624713411) (lf 13624713411)) (node (lf 53332690034775) (lf 134702523793446) (lf 53332690034775) (lf 53332690034775)) (node (lf 3482023) (lf 8191093041535610290198) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597603) (lf 3244363) (lf 7969885240535582031904) (lf 1597603)) (node (lf 12013838499) (lf 119857237147676) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 1144031961552699446) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407277777123) (lf 828753600028393480) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7527046286980976582794) (lf 3424627) (lf 936856486981271620) (lf 7527046286980976582794)) (node (lf 15906218155) (lf 131948911968296) (lf 15906218155) (lf 15906218155)) (node (lf 132505178579089) (lf 7896161338824648720460) (lf 132505178579089) (lf 132505178579089)) (node (lf 110621361578709332299202606) (lf 6051252709085342334988) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 116558702747794) (lf 12482723851) (lf 116558702747794) (lf 116558702747794)) (node (lf 104466155454618) (lf 864785690750533676) (lf 104466155454618) (lf 104466155454618)) (node (lf 5973401685) (lf 9372063002007264231514) (lf 5973401685) (lf 5973401685)) (node (lf 17114800375) (lf 7010510426915794632724) (lf 17114800375) (lf 17114800375))) (node (node (lf 88521223397517) (lf 954868683179196480) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953940561512599404548) (lf 136353133035596) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 140202833862871) (lf 1103509465343000646) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211535) (lf 936849887629803542) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 999900283352629284) (lf 10000375941)) (node (lf 94569074278532) (lf 9371810766343270563868) (lf 94569074278532) (lf 94569074278532)) (node (lf 8707854109071898132676) (lf 1117024657037197366) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9076843046387410583718) (lf 1071957875511640072) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695883) (lf 3408255) (lf 1044953873154637912) (lf 1695883)) (node (lf 1958063) (lf 963882476215304232) (lf 1958063) (lf 1958063)) (node (lf 14698602707) (lf 8855473095452583051340) (lf 14698602707) (lf 14698602707)) (node (lf 140203773452463) (lf 7453250294686092181516) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117658348609670) (lf 14630871130) (lf 117658348609670) (lf 117658348609670)) (node (lf 34638576148527) (lf 9150539918246993887276) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711885013) (lf 9150666050922397696102) (lf 16711885013) (lf 16711885013)) (node (lf 1121531563521933496) (lf 7453367392674450538516) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214846487) (lf 116557293060180) (lf 2214846487) (lf 2214846487)) (node (lf 13893165251) (lf 139652339056726) (lf 13893165251) (lf 13893165251)) (node (lf 9371950412022486253726) (lf 7969624018563054534664) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3277089) (lf 8560226081394077073430) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122313) (lf 3408225) (lf 936849888703545382) (lf 1122313)) (node (lf 1035923583015338118) (lf 1116978477548732444) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 9371909862027747311674) (lf 7449862223) (lf 7449862223)) (node (lf 13282196226605860044840) (lf 5682263784414951669772) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 10805715085) (lf 963856091224653852) (lf 8560289168072744091736) (lf 10805715085)) (node (lf 131953073684624) (lf 1117010363385823272) (lf 131953073684624) (lf 131953073684624)) (node (lf 121510330671253) (lf 1117009263874310228) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919587536) (lf 8559964871516177481748) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 50029725442067) (lf 17046683659) (lf 50029725442067) (lf 50029725442067)) (node (lf 1144019871287689390) (lf 15435874358) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 999920078253867210) (lf 134702523645972) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 140204310257855) (lf 6051252714582900473878) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12819095703) (lf 1144034161180262490) (lf 12819095703) (lf 12819095703)) (node (lf 14564335813) (lf 131956831289446) (lf 14564335813) (lf 14564335813)) (node (lf 123709890961569) (lf 6051207670890045292552) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244331) (lf 7969741122048971030554) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 8781397864592202580000) (lf 1204357)) (node (lf 864779649745649808) (lf 1080949679992406044) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12175256455500754599946) (lf 1116998268757737526) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1603338648727339076) (lf 7453205256490795139080) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 81000834017446539126980612) (lf 3260783) (lf 8781695105466144456742) (lf 81000834017446539126980612)) (node (lf 12550774955) (lf 15435874344) (lf 12550774955) (lf 12550774955)) (node (lf 12396716473473078771728) (lf 8486484164185122619456) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1941677) (lf 7969669056758351577100) (lf 1941677) (lf 1941677))) (node (node (lf 12013756563) (lf 136348770959400) (lf 12013756563) (lf 12013756563)) (node (lf 16644571321) (lf 102266124582956) (lf 16644571321) (lf 16644571321)) (node (lf 122609976533143) (lf 9372026971011221946454) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007253) (lf 6272631656766815633428) (lf 2007253) (lf 2007253))) (node (node (lf 18143888236565) (lf 918836583665713163) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 12885721152) (lf 14161600707) (lf 14161600707)) (node (lf 69825498701903) (lf 1103496269324222506) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178761) (lf 7231871356900223533078) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 8560226086891635212320) (lf 2483101701)) (node (lf 15235080355) (lf 131951865233436) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920104460) (lf 1117012562409111606) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407277777095) (lf 8191102041038283653128) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647179) (lf 3375481) (lf 936857586492899398) (lf 647179)) (node (lf 15906218125) (lf 918836583665713192) (lf 15906218125) (lf 15906218125)) (node (lf 132506252353681) (lf 8855392030659290234956) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194319) (lf 7231844329804901122060) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237015) (lf 13690830855) (lf 1237015) (lf 1237015)) (node (lf 532539) (lf 7527109346167288709164) (lf 532539) (lf 532539)) (node (lf 66526963769429) (lf 1144037459110953056) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114783959) (lf 7969741118750436147220) (lf 17114783959) (lf 17114783959))) (node (node (lf 121506572230797) (lf 1008911876090232843) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295802051) (lf 123159530176596) (lf 14295802051) (lf 14295802051)) (node (lf 122610245099727) (lf 1103509466953613406) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326223) (lf 1071957876451164182) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221666949) (lf 3539287) (lf 7969930278730879074340) (lf 13221666949)) (node (lf 56627600613411) (lf 7896161312436369653788) (lf 56627600613411) (lf 56627600613411)) (node (lf 8707854107422429315212) (lf 8043645209526441345082) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454243941) (lf 8560172030501967134728) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1433759) (lf 9060024331) (lf 1071984267011932264) (lf 1433759)) (node (lf 12819226791) (lf 1144026463994478632) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 9372062994310682837068) (lf 14698569875) (lf 14698569875)) (node (lf 1657386792662138960) (lf 972878683977744396) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 2214780937) (lf 1106020) (lf 2214780937) (lf 2214780937)) (node (lf 69823216672799) (lf 9150548925446248644652) (lf 69823216672799) (lf 69823216672799)) (node (lf 52232909840411) (lf 1103463281693196296) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007277) (lf 8191246162823429537812) (lf 2007277) (lf 2007277))) (node (node (lf 4228112411) (lf 1117009265149542484) (lf 4228112411) (lf 4228112411)) (node (lf 15503909063) (lf 131956025983066) (lf 15503909063) (lf 15503909063)) (node (lf 53332689952801) (lf 5903624711100845686792) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162407) (lf 8560289131788860375062) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061023700435124228) (lf 3514795) (lf 1071957877524906022) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 954857684640038952) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040730831) (lf 1116994970223149114) (lf 16040730831) (lf 16040730831)) (node (lf 16712081641) (lf 6272559594774731063308) (lf 16712081641) (lf 16712081641))) (node (node (lf 1187977) (lf 327691) (lf 1187977) (lf 1187977)) (node (lf 1466419) (lf 1080983764853276712) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 9150666041026793046100) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 811091) (lf 7010456383720266088468) (lf 811091) (lf 811091))) (node (node (lf 85232590831888008332066826) (lf 112155286749195) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 105565599039546) (lf 1581121) (lf 1581121)) (node (lf 999919527894007962) (lf 1103509462121775126) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140204243140798) (lf 7231844335302459260950) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 4362346527) (lf 126452897726564) (lf 4362346527) (lf 4362346527)) (node (lf 14564237449) (lf 139654083887216) (lf 14564237449) (lf 14564237449)) (node (lf 1013431976714764448) (lf 7010438362724686807048) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391789) (lf 936849887898239002) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 286725) (lf 3473719) (lf 7231862355198526914592) (lf 286725)) (node (lf 53330676293661) (lf 1117019160485757030) (lf 53330676293661) (lf 53330676293661)) (node (lf 15638143113) (lf 102261292744758) (lf 15638143113) (lf 15638143113)) (node (lf 6913040483) (lf 8191029983444245594120) (lf 6913040483) (lf 6913040483))) (node (node (lf 221195) (lf 3506533) (lf 7969885243834116915238) (lf 221195)) (node (lf 10920940888539839889416) (lf 1116987273641295912) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 16040714439) (lf 8043699256020504772672) (lf 16040714439) (lf 16040714439)) (node (lf 16040878283) (lf 7453151215494289850380) (lf 16040878283) (lf 16040878283))) (node (node (lf 1204243) (lf 105562176487464) (lf 1204243) (lf 1204243)) (node (lf 102266595197074) (lf 1117015860944044072) (lf 102266595197074) (lf 102266595197074)) (node (lf 48934106488855) (lf 9150566962934502342742) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007267) (lf 6051252713483388846100) (lf 2007267) (lf 2007267))) (node (node (lf 120407060603027) (lf 119855827861558) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526433) (lf 123157785346106) (lf 12953526433) (lf 12953526433)) (node (lf 15101305045) (lf 1103509462792863776) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 8560009908611962896406) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335431) (lf 3211591) (lf 936849888300892192) (lf 1335431)) (node (lf 1008911880453062800) (lf 774704904525938716) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14698520779) (lf 1117004865827602486) (lf 14698520779) (lf 14698520779)) (node (lf 61029942616135) (lf 828752500516749320) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 95118293049477) (lf 3408241) (lf 909831590682116158) (lf 95118293049477)) (node (lf 1417261) (lf 105557411676200) (lf 1417261) (lf 1417261)) (node (lf 16174948559) (lf 9150593972437638709312) (lf 16174948559) (lf 16174948559)) (node (lf 69826572574823) (lf 6272586616372495335436) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5704491029) (lf 11543863340) (lf 5704491029) (lf 5704491029)) (node (lf 4228341787) (lf 119858310889516) (lf 4228341787) (lf 4228341787)) (node (lf 9076798002144061571222) (lf 9150593986731289870426) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 7453223277486374420500) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946378253) (lf 981886979388424203) (lf 1946378253) (lf 1946378253)) (node (lf 1613893) (lf 116561923440716) (lf 1613893) (lf 1613893)) (node (lf 105785658228184424395685918) (lf 134704134553680) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178765) (lf 8560036930209727168534) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3342673) (lf 8560036937906308562980) (lf 2483200005)) (node (lf 55528357404707) (lf 7822257242551085383708) (lf 55528357404707) (lf 55528357404707)) (node (lf 130305886871749) (lf 1117015860944044086) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407143526599) (lf 855785093397463048) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187979) (lf 3506553) (lf 936859785516154954) (lf 1187979)) (node (lf 7449468971) (lf 1144016568389681192) (lf 7449468971) (lf 7449468971)) (node (lf 5704933443) (lf 9150566957436944203852) (lf 5704933443) (lf 5704933443)) (node (lf 140203907735727) (lf 6125057699778824273932) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5838921751) (lf 14227767307) (lf 5838921751) (lf 5838921751)) (node (lf 368669) (lf 8043699245025388494892) (lf 368669) (lf 368669)) (node (lf 14564384981) (lf 9372063005305799114848) (lf 14564384981) (lf 14564384981)) (node (lf 206716307161192) (lf 891813891221798932) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 720662262378037388) (lf 954875280248963148) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630279) (lf 139652204838996) (lf 1630279) (lf 1630279)) (node (lf 140202699579599) (lf 5903588682303826657288) (lf 140202699579599) (lf 140202699579599)) (node (lf 3490073) (lf 7674728322658879438870) (lf 3490073) (lf 3490073)))) (node (node (node (lf 188423) (lf 3490139) (lf 8560289139485441769508) (lf 188423)) (node (lf 56628540203047) (lf 8486484144393913319452) (lf 56628540203047) (lf 56628540203047)) (node (lf 6376005711) (lf 7822338323837052616762) (lf 6376005711) (lf 6376005711)) (node (lf 66527500754985) (lf 7969930263337716285448) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1140957193) (lf 774704907143184412) (lf 8191264204709729747014) (lf 1140957193)) (node (lf 16174817455) (lf 1035944469373550632) (lf 16174817455) (lf 16174817455)) (node (lf 1531272257522515988) (lf 9150548947436481200212) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16175194349) (lf 6051207677487115059220) (lf 16175194349) (lf 16175194349))) (node (node (lf 5972860937) (lf 15436177510) (lf 5972860937) (lf 5972860937)) (node (lf 106115691405471) (lf 12885426230) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610379350219) (lf 1103463281961631756) (lf 122610379350219) (lf 122610379350219)) (node (lf 69826438225983) (lf 8191327227616722354196) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805829787) (lf 1035945571099918422) (lf 10805829787) (lf 10805829787)) (node (lf 13356277897) (lf 131956428636256) (lf 13356277897) (lf 13356277897)) (node (lf 1585320401054597152) (lf 7010429355525432049672) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326247) (lf 7010483408616565243930) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548875) (lf 3244351) (lf 8560027928508030550048) (lf 548875)) (node (lf 106113677910173) (lf 1144046255808168048) (lf 106113677910173) (lf 106113677910173)) (node (lf 1044953874094915720) (lf 918839882200645686) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1892579) (lf 7969687068957837836296) (lf 1892579) (lf 1892579))) (node (node (lf 1269899) (lf 3424615) (lf 8191291208715307974694) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 12885426216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192783) (lf 9371864829330008408128) (lf 62128917192783) (lf 62128917192783)) (node (lf 130857723248842) (lf 8559955859918876213260) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 10134659219) (lf 123154362794024) (lf 10134659219) (lf 10134659219)) (node (lf 11437260579116744491030) (lf 139646433263656) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103367511405016791359471638) (lf 9150593984532266614870) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023635) (lf 7231844334202947633172) (lf 2023635) (lf 2023635))) (node (node (lf 120409073901723) (lf 126452897726518) (lf 120409073901723) (lf 120409073901723)) (node (lf 6644342851) (lf 136351925076026) (lf 6644342851) (lf 6644342851)) (node (lf 14832803997) (lf 1103496268921569316) (lf 14832803997) (lf 14832803997)) (node (lf 3326211) (lf 7231862349700968775702) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3342663) (lf 7969849211738563002400) (lf 1597579)) (node (lf 2886000675) (lf 112160655638556) (lf 2886000675) (lf 2886000675)) (node (lf 8043708269824413548682) (lf 117654455762998) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 108203214782563847118798918) (lf 7674584199774221926408) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 6346382602072256233604) (lf 3506545) (lf 1044939579503476798) (lf 6346382602072256233604)) (node (lf 1351104630041640972) (lf 123151745204264) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027432081) (lf 9371981922920320254016) (lf 14027432081) (lf 14027432081)) (node (lf 69826438291535) (lf 7453178237092054122508) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108525670533) (lf 1105974) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911276699) (lf 131952938975276) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777753) (lf 9150621008329054142554) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 8560027921910960783380) (lf 7986798679) (lf 7986798679))) (node (node (lf 1946329101) (lf 1116994971229945914) (lf 1946329101) (lf 1946329101)) (node (lf 55530505150469) (lf 13691027532) (lf 55530505150469) (lf 55530505150469)) (node (lf 140202833862875) (lf 134706147819630) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293453) (lf 882806692101259286) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3473749) (lf 891813892295540772) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 864776897073512476) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130306155323533) (lf 139646433263670) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076870068535266394310) (lf 972878683709308936) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695889) (lf 3416479) (lf 1044949475108126800) (lf 1695889)) (node (lf 1433771) (lf 105559827677224) (lf 1433771) (lf 1433771)) (node (lf 14698586323) (lf 1080976068271964236) (lf 14698586323) (lf 14698586323)) (node (lf 17114718415) (lf 828753600296828940) (lf 17114718415) (lf 17114718415))) (node (node (lf 86871553228934) (lf 14362435670) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823350956091) (lf 7896161321232462676012) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711885015) (lf 1117024657037197412) (lf 16711885015) (lf 16711885015)) (node (lf 136905775325369) (lf 1044936278552674324) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 990879889489035404) (lf 1117004866834595916) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12027736550504384708614) (lf 126458199326806) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9371954918371161194654) (lf 7231754255613330292744) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3277083) (lf 7674755344256643710998) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1237127) (lf 3318163) (lf 882806693175001126) (lf 1237127)) (node (lf 88859811120685952419553286) (lf 9371954881531346681884) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731147) (lf 954865382295502906) (lf 7449731147) (lf 7449731147)) (node (lf 66528037642281) (lf 8560289124092278980616) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5435957257) (lf 10470121500) (lf 8560289158177139441734) (lf 5435957257)) (node (lf 16174817425) (lf 1008923970718318632) (lf 16174817425) (lf 16174817425)) (node (lf 119311307530437) (lf 9150593983432754987092) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175177961) (lf 7674521155976508391444) (lf 16175177961) (lf 16175177961))) (node (node (lf 1261056276323008520) (lf 16643981323) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 140200551866543) (lf 14630469686) (lf 140200551866543) (lf 140200551866543)) (node (lf 122610245066907) (lf 1103464382010146836) (lf 122610245066907) (lf 122610245066907)) (node (lf 1720444884026638398) (lf 828747003898052630) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10671579287) (lf 1035947770123173978) (lf 10671579287) (lf 10671579287)) (node (lf 15638143175) (lf 16107044964) (lf 15638143175) (lf 15638143175)) (node (lf 123710025179345) (lf 8559955857719852957704) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522857) (lf 7969714100451206758426) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 7969741125347505913888) (lf 77978150488493595035746308)) (node (lf 123705863938193) (lf 864776894657396764) (lf 123705863938193) (lf 123705863938193)) (node (lf 99739700883462732043010058) (lf 105559827677238) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859747) (lf 7010483398720960593928) (lf 1859747) (lf 1859747))) (node (node (lf 42334217805837) (lf 3162479) (lf 8781623047872106397734) (lf 42334217805837)) (node (lf 102816082665643) (lf 14630469672) (lf 102816082665643) (lf 102816082665643)) (node (lf 12396716473473078771788) (lf 9371909865326282195008) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 130857051963562) (lf 7231799293808627335180) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10403111059) (lf 126453166161960) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503480342) (lf 1117024657037197352) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 119311441649815) (lf 1144031961552814166) (lf 119311441649815) (lf 119311441649815)) (node (lf 1728691) (lf 8191075026037589147668) (lf 1728691) (lf 1728691))) (node (node (lf 8043618172539944263818) (lf 136348502523958) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161584323) (lf 117660629778496) (lf 14161584323) (lf 14161584323)) (node (lf 53332690034767) (lf 1103496269055787046) (lf 53332690034767) (lf 53332690034767)) (node (lf 3514795) (lf 8560027923010472411158) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 8191246169420499304480) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 123155772080156) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 1008926169741606966) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608643271) (lf 7010510420318724866056) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 253969) (lf 3473779) (lf 999906881764573252) (lf 253969)) (node (lf 95119232770189) (lf 136347495350312) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079633) (lf 8043735291414593568844) (lf 16175079633) (lf 16175079633)) (node (lf 13503584176538181550126) (lf 6125039685380314759180) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 116558232961156) (lf 12483387450) (lf 116558232961156) (lf 116558232961156)) (node (lf 104466155389082) (lf 918828887084285996) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526963769431) (lf 1035951066443448416) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 7231871355800711905300) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506840682651) (lf 954868679756480523) (lf 121506840682651) (lf 121506840682651)) (node (lf 11953940565910645915652) (lf 139651667968076) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 123710025162911) (lf 1103509465611436106) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244303) (lf 972878684648833046) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3408215) (lf 1044936279626416164) (lf 11074117765)) (node (lf 11074289796) (lf 8265060165114212745244) (lf 11074289796) (lf 11074289796)) (node (lf 8117504253868195217548) (lf 1144050653250650166) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076870068535266164902) (lf 7969849198544423469064) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1302663) (lf 3441023) (lf 1071975470918910040) (lf 1302663)) (node (lf 11745452199) (lf 1008918473160097832) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 9150621000632472748108) (lf 14430134467) (lf 14430134467)) (node (lf 9372026984762097385646) (lf 882806691430170636) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2214780949) (lf 15033171975) (lf 2214780949) (lf 2214780949)) (node (lf 69823216705591) (lf 9371900847131911159852) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711950553) (lf 9372026979807314968678) (lf 16711950553) (lf 16711950553)) (node (lf 1121531563521802424) (lf 7674728321559367811092) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4228128799) (lf 116557561495636) (lf 4228128799) (lf 4228128799)) (node (lf 14430036163) (lf 123159932829786) (lf 14430036163) (lf 14430036163)) (node (lf 1843297) (lf 8559919828922833928200) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 8191327228716233981974) (lf 3326241) (lf 3326241)))) (node (node (node (lf 22541129293829) (lf 3440993) (lf 972878685722574886) (lf 22541129293829)) (node (lf 126455045701766) (lf 1144000075715608604) (lf 126455045701766) (lf 126455045701766)) (node (lf 14027448523) (lf 1008908577824047162) (lf 14027448523) (lf 14027448523)) (node (lf 136905372803303) (lf 5903624713299868942348) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1187981) (lf 1116978478555529244) (lf 8781695132953935151192) (lf 1187981)) (node (lf 1080969475363537040) (lf 1008926169741606952) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 9003002018649834406084) (lf 1144030862041186388) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974947) (lf 5903651739295679725588) (lf 974947) (lf 974947))) (node (node (lf 50031738724379) (lf 17046790270) (lf 50031738724379) (lf 50031738724379)) (node (lf 1144019871287689374) (lf 16107044918) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 999920078253867162) (lf 1103509461987557396) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 140203773386943) (lf 6125039690877872898070) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14966579351) (lf 1035951068658057312) (lf 14966579351) (lf 14966579351)) (node (lf 15638077637) (lf 136354877866086) (lf 15638077637) (lf 15638077637)) (node (lf 123709890896033) (lf 6124994647185017716744) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260715) (lf 7674611231267590848538) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 855785095008075808) (lf 1335429)) (node (lf 1008894837821505680) (lf 1116978477548240924) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 120410416455883) (lf 954875276826345526) (lf 120410416455883) (lf 120410416455883)) (node (lf 1603338648727339044) (lf 7674566185375712411656) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 112709673787525) (lf 3285391) (lf 936849888971980842) (lf 112709673787525)) (node (lf 11745452195) (lf 16107044904) (lf 11745452195) (lf 11745452195)) (node (lf 14027448525) (lf 8855419045659984740416) (lf 14027448525) (lf 14027448525)) (node (lf 16175177933) (lf 8191029985643268849676) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161240211) (lf 139647037456424) (lf 14161240211) (lf 14161240211)) (node (lf 2031801) (lf 105564659515436) (lf 2031801) (lf 2031801)) (node (lf 135804653068439) (lf 9372062999808240975958) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023543) (lf 828752501322055700) (lf 2023543) (lf 2023543))) (node (node (lf 18143888236557) (lf 918836587893719098) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 126456722931776) (lf 15235342531) (lf 15235342531)) (node (lf 69825498701855) (lf 134702926594110) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211529) (lf 7305658333195195957270) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 8191327234213792120864) (lf 4630585349)) (node (lf 12013887651) (lf 136349911810076) (lf 12013887651) (lf 12013887651)) (node (lf 1495237412451287052) (lf 1144034160575987766) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407277777063) (lf 8560036922513145774088) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385055) (lf 3408249) (lf 972886383511928902) (lf 385055)) (node (lf 1062944631225090188) (lf 954865381221548072) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8855446076609906966672) (lf 9150539935839179931724) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175194287) (lf 7305631306099873546252) (lf 16175194287) (lf 16175194287))) (node (node (lf 3691175955) (lf 13691314252) (lf 3691175955) (lf 3691175955)) (node (lf 483373) (lf 7527136367765052981292) (lf 483373) (lf 483373)) (node (lf 6510288981) (lf 8855473106447699329120) (lf 6510288981) (lf 6510288981)) (node (lf 16577781975) (lf 8191102047635353419796) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521223348365) (lf 1035933476472012864) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295867589) (lf 14227898452) (lf 14295867589) (lf 14295867589)) (node (lf 140202699612375) (lf 1103512766159634536) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227925) (lf 7305766419586253045782) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 8560226089090658467876) (lf 13221798021)) (node (lf 30239724216359) (lf 8043735265026314502172) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854109071898083468) (lf 8265006138411358617658) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66527500755045) (lf 7969885227341442498568) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695903) (lf 1105931) (lf 7969885257028256448574) (lf 1695903)) (node (lf 16040452263) (lf 963886874261880872) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 8265105231896812109908) (lf 1744981) (lf 1744981)) (node (lf 202317723713640) (lf 1044936278015803404) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 5972959255) (lf 819211) (lf 5972959255) (lf 5972959255)) (node (lf 96111964126363120197550110) (lf 8486511174787770613804) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1558297154224275530) (lf 1103469878763061256) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2007261) (lf 8560181044298291658772) (lf 2007261) (lf 2007261))) (node (node (lf 6375596059) (lf 1144030862645379156) (lf 6375596059) (lf 6375596059)) (node (lf 8486466157489704943750) (lf 136354072559706) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332287299617) (lf 6051198663690790535176) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211559) (lf 8781695096670051434518) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9731907717) (lf 3375461) (lf 7969849215037097885734) (lf 9731907717)) (node (lf 57727112241189) (lf 963864884028997672) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893198023) (lf 1144016568390025274) (lf 13893198023) (lf 13893198023)) (node (lf 136355549880550) (lf 828743704692031500) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 14026940553) (lf 1138728) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 1117012562409111592) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834291348) (lf 9372062998708729348180) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 811059) (lf 7231817312605183361044) (lf 811059) (lf 811059))) (node (node (lf 85232590957989897410068490) (lf 116557292929078) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028256) (lf 112162668904506) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101305051) (lf 134702523695130) (lf 15101305051) (lf 15101305051)) (node (lf 140203706269886) (lf 7305631311597431685142) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 2214830097) (lf 136348770959460) (lf 2214830097) (lf 2214830097)) (node (lf 15637979273) (lf 139654620758136) (lf 15637979273) (lf 15637979273)) (node (lf 1013431976714698912) (lf 7231799291609604079624) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440941) (lf 1044936278955327514) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 548869) (lf 3522871) (lf 7453223284083444187168) (lf 548869)) (node (lf 6510092321) (lf 1117019160754192486) (lf 6510092321) (lf 6510092321)) (node (lf 1044953874766020804) (lf 1035930175722176566) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 6778806339) (lf 8559964864919107715080) (lf 6778806339) (lf 6778806339))) (node (node (lf 352267) (lf 3539301) (lf 8191246172719034187814) (lf 352267)) (node (lf 1333122667058085896) (lf 1144008871808172072) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 16040845519) (lf 8265060184905422045248) (lf 16040845519) (lf 16040845519)) (node (lf 16040878251) (lf 7674512144379207122956) (lf 16040878251) (lf 16040878251))) (node (node (lf 1543675923) (lf 116557292929064) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680295) (lf 126450683117608) (lf 34638307680295) (lf 34638307680295)) (node (lf 47834326425623) (lf 1008923970986836054) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007251) (lf 6125039689778361270292) (lf 2007251) (lf 2007251))) (node (node (lf 120409073885339) (lf 123154362794038) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115624272032) (lf 12483067962) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101305037) (lf 134702523777060) (lf 15101305037) (lf 15101305037)) (node (lf 3227907) (lf 8781370837496880168982) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597575) (lf 3227975) (lf 972878685319921696) (lf 1597575)) (node (lf 1335331) (lf 10469425180) (lf 1335331) (lf 1335331)) (node (lf 13893198019) (lf 116554944118838) (lf 13893198019) (lf 13893198019)) (node (lf 61029942616103) (lf 7231862342004387381256) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112710479093893) (lf 3441009) (lf 936853188446388286) (lf 112710479093893)) (node (lf 24741897609229) (lf 112155286749224) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353743) (lf 9371954901322555981888) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856897103) (lf 7010456379322219577356) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5704425477) (lf 954857684640038923) (lf 5704425477) (lf 5704425477)) (node (lf 3959775259) (lf 123156845821996) (lf 3959775259) (lf 3959775259)) (node (lf 9076770979996205891734) (lf 1035947767908565082) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800679) (lf 7674584206371291693076) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888187405) (lf 1008908580172857402) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021443) (lf 117661435084876) (lf 55531042021443) (lf 55531042021443)) (node (lf 105785658223678075989245982) (lf 134704671424600) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195149) (lf 828755799991205910) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3375445) (lf 8781397866791225835556) (lf 4630683653)) (node (lf 55528357437477) (lf 7896044218846057807900) (lf 55528357437477) (lf 55528357437477)) (node (lf 121509793849485) (lf 1144037459110920246) (lf 121509793849485) (lf 121509793849485)) (node (lf 135805726941383) (lf 882806691161735176) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187975) (lf 3539321) (lf 1044946176573243466) (lf 1187975)) (node (lf 4228243495) (lf 918839882200645672) (lf 4228243495) (lf 4228243495)) (node (lf 5704933395) (lf 8486511192379956658252) (lf 5704933395) (lf 5704933395)) (node (lf 17114718439) (lf 828752500785184780) (lf 17114718439) (lf 17114718439))) (node (node (lf 47832446984211) (lf 14228217940) (lf 47832446984211) (lf 47832446984211)) (node (lf 1423172670513840156) (lf 8265060173910305767468) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 136903762043093) (lf 1080990361923141732) (lf 136903762043093) (lf 136903762043093)) (node (lf 206716307161176) (lf 936849887495585812) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 990879889489084564) (lf 963882479503720524) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 56630687883331) (lf 119861129461846) (lf 56630687883331) (lf 56630687883331)) (node (lf 140202699579551) (lf 6051162634893771505672) (lf 140202699579551) (lf 140202699579551)) (node (lf 3522841) (lf 7969876227838769135638) (lf 3522841) (lf 3522841)))) (node (node (node (lf 319495) (lf 3162463) (lf 8781695104366632828964) (lf 319495)) (node (lf 88858040197222780681601030) (lf 1008892085149630492) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449747535) (lf 8043699252721969889338) (lf 7449747535) (lf 7449747535)) (node (lf 66528037642341) (lf 8560226073697495678984) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2214731789) (lf 10469212167) (lf 8781560015069509140550) (lf 2214731789)) (node (lf 12953428113) (lf 1080980466318344232) (lf 12953428113) (lf 12953428113)) (node (lf 12544182333624451366932) (lf 9150566961834990714964) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 132507192074449) (lf 6124994653782087483412) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5972959241) (lf 16107044875) (lf 5972959241) (lf 5972959241)) (node (lf 140200686117051) (lf 13690830902) (lf 140200686117051) (lf 140200686117051)) (node (lf 122610379350171) (lf 1103472078054785036) (lf 122610379350171) (lf 122610379350171)) (node (lf 1720444884563640414) (lf 8781623037976501747732) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805829783) (lf 1117010364392734806) (lf 10805829783) (lf 10805829783)) (node (lf 14564335815) (lf 136354475212896) (lf 14564335815) (lf 14564335815)) (node (lf 123710025212121) (lf 7674512142180183867400) (lf 123710025212121) (lf 123710025212121)) (node (lf 3375401) (lf 7231844337501482516506) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 286739) (lf 3277119) (lf 828753601639006240) (lf 286739)) (node (lf 123705863954589) (lf 1144046255204073483) (lf 123705863954589) (lf 123705863954589)) (node (lf 1044953874766020744) (lf 963875879145439286) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 15504007363) (lf 6051252706886319079432) (lf 15504007363) (lf 15504007363))) (node (node (lf 1400971) (lf 3457383) (lf 8560226090190170095654) (lf 1400971)) (node (lf 10994466657705893576714) (lf 13690830888) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 62128917192781) (lf 8486457142587358347328) (lf 62128917192781) (lf 62128917192781)) (node (lf 130857723248810) (lf 8781316788803793485836) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 10403094675) (lf 9060515880) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 1080990361923141672) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441748119) (lf 1035945568885309526) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023603) (lf 7305631310497920057364) (lf 2023603) (lf 2023603))) (node (node (lf 120409073868947) (lf 126453166161974) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033746499) (lf 139650460008506) (lf 5033746499) (lf 5033746499)) (node (lf 14832738461) (lf 1103500666968145956) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 7674584207470803320854) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3162443) (lf 8560145022098342395936) (lf 1335443)) (node (lf 11208532131) (lf 116558702215196) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 1035945568885194806) (lf 1679437) (lf 1679437)) (node (lf 108203214782563847118798886) (lf 7969732104954111623176) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7526974222789667537028) (lf 3359091) (lf 1071961177267748926) (lf 7526974222789667537028)) (node (lf 11611234469) (lf 6711328808) (lf 11611234469) (lf 11611234469)) (node (lf 132506252353741) (lf 9372026958916594040896) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438291503) (lf 7674539165976971395084) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 85771907383428) (lf 442379) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911211163) (lf 136350985551916) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287348821) (lf 9371981937213971415130) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798647) (lf 8781388850795878055956) (lf 7986798647) (lf 7986798647))) (node (node (lf 10477894764999764770828) (lf 1144016568994218042) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 55531042021381) (lf 126457528238156) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025195679) (lf 1103509464806129726) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326221) (lf 891813891356016662) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074084997) (lf 3490133) (lf 936849888569327652) (lf 11074084997)) (node (lf 94569074278532) (lf 8486367050803601473564) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793800333) (lf 1080990361923141686) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076870068535266394278) (lf 999900281473581064) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1302667) (lf 3359103) (lf 1071971072872398928) (lf 1302667)) (node (lf 1433767) (lf 1035933474257109032) (lf 1433767) (lf 1433767)) (node (lf 14295916739) (lf 1117004865827799116) (lf 14295916739) (lf 14295916739)) (node (lf 17114718383) (lf 7969741114352389636108) (lf 17114718383) (lf 17114718383))) (node (node (lf 963857191810515078) (lf 14630838362) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35738356211743) (lf 8265096202707324796972) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272277) (lf 1144046255204073572) (lf 15101272277) (lf 15101272277)) (node (lf 136904835801273) (lf 1071957876316946452) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1302559) (lf 963886877550231636) (lf 1302559) (lf 1302559)) (node (lf 12027736550504854511622) (lf 131955757547606) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9371954918371161129118) (lf 7453115184498247565320) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326235) (lf 7969903249436533407766) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1368199) (lf 3342687) (lf 891813892429758502) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 1035913683048103964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 8486457139288823463994) (lf 6375989319) (lf 6375989319)) (node (lf 13282196226605860044900) (lf 8781695088973470040072) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5436088337) (lf 918820094950866972) (lf 8781650087062056714310) (lf 5436088337)) (node (lf 105564794618000) (lf 1035945568885194792) (lf 105564794618000) (lf 105564794618000)) (node (lf 121510599237781) (lf 1035944469373681748) (lf 121510599237781) (lf 121510599237781)) (node (lf 16175177937) (lf 7969669061156398088212) (lf 16175177937) (lf 16175177937))) (node (node (lf 1269787) (lf 16644137080) (lf 1269787) (lf 1269787)) (node (lf 140200551866527) (lf 15033172022) (lf 140200551866527) (lf 140200551866527)) (node (lf 122610245001371) (lf 1103469879568367636) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204310388959) (lf 7969687076654419230742) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12819095707) (lf 1080983764853276683) (lf 12819095707) (lf 12819095707)) (node (lf 14564253833) (lf 16643981412) (lf 14564253833) (lf 14564253833)) (node (lf 123710025179297) (lf 5682272789415183171592) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162411) (lf 7969732114849716273178) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 8191102054232423186464) (lf 1106053)) (node (lf 123708011454621) (lf 1008892084880736284) (lf 123708011454621) (lf 123708011454621)) (node (lf 12175202411205714526218) (lf 1035933474257109046) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 57731139264581) (lf 7231844327605877866504) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 80999653353768227677749252) (lf 3211631) (lf 8560289140584953397286) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 15033172008) (lf 11745468587) (lf 11745468587)) (node (lf 12396644407632502292496) (lf 8265123235300205346880) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1974509) (lf 7453160222693544607756) (lf 1974509) (lf 1974509))) (node (node (lf 12013723795) (lf 131950455947304) (lf 12013723795) (lf 12013723795)) (node (lf 1573049) (lf 1144050653250650152) (lf 1573049) (lf 1573049)) (node (lf 135804250415255) (lf 8855473100950141190230) (lf 135804250415255) (lf 135804250415255)) (node (lf 1108019663920054450) (lf 8560009907512451268628) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 8043618172539877081226) (lf 139647037456438) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235326147) (lf 119859653066816) (lf 15235326147) (lf 15235326147)) (node (lf 69825498701915) (lf 1103509463195516966) (lf 69825498701915) (lf 69825498701915)) (node (lf 3547567) (lf 828753600967917590) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3375437) (lf 7969903254934091546656) (lf 1089541)) (node (lf 11476983971) (lf 10469802012) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 119853479051318) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608643239) (lf 7674593206973476683784) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647185) (lf 3506547) (lf 1044942878038360132) (lf 647185)) (node (lf 11611185293) (lf 139646432886824) (lf 11611185293) (lf 11611185293)) (node (lf 15101206673) (lf 8265096220299510841420) (lf 15101206673) (lf 15101206673)) (node (lf 16175194343) (lf 828750301761896460) (lf 16175194343) (lf 16175194343))) (node (node (lf 954848892909928580) (lf 12886007872) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816283967642) (lf 954857684640120876) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510288983) (lf 1080987063388242016) (lf 6510288983) (lf 6510288983)) (node (lf 16712130775) (lf 7305658332095684329492) (lf 16712130775) (lf 16712130775))) (node (node (lf 86322065875085) (lf 963875882433953856) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565911115702276) (lf 117661971955796) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 140202833862863) (lf 1103509466014089296) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260687) (lf 999900282413105174) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 1071957877390688292) (lf 13221601413)) (node (lf 11544076420) (lf 918820092602056732) (lf 11544076420) (lf 11544076420)) (node (lf 8707800064226900869260) (lf 7527136375461634375738) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9076870067985174806694) (lf 7453367386077380771848) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433735) (lf 3473791) (lf 1044957171689521246) (lf 1433735)) (node (lf 12819226795) (lf 112156897542184) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 9371981929517390020684) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 909828289194442764) (lf 1974385) (lf 1974385))) (node (node (lf 1543675913) (lf 15033491552) (lf 1543675913) (lf 1543675913)) (node (lf 69823216705567) (lf 8265105209906579554348) (lf 69823216705567) (lf 69823216705567)) (node (lf 1117015867454570708) (lf 9372063008604333998182) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 9187586568371679461560) (lf 7969876226739257507860) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6375612447) (lf 1035944471588290644) (lf 6375612447) (lf 6375612447)) (node (lf 14430101703) (lf 14630551642) (lf 14430101703) (lf 14430101703)) (node (lf 53332690018385) (lf 5534689829625983565832) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227941) (lf 8560262110191096102934) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2751537157) (lf 3473761) (lf 999900283486847014) (lf 2751537157)) (node (lf 126455515504774) (lf 11543085096) (lf 126455515504774) (lf 126455515504774)) (node (lf 14027448519) (lf 9371954898024021098554) (lf 14027448519) (lf 14027448519)) (node (lf 16175145191) (lf 6051198665889813790732) (lf 16175145191) (lf 16175145191))) (node (node (lf 14026940557) (lf 94567060045864) (lf 8781695136252470034526) (lf 14026940557)) (node (lf 131954281660560) (lf 119853479051304) (lf 131954281660560) (lf 131954281660560)) (node (lf 9003002018649834406036) (lf 9150621005030519259220) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974931) (lf 6051225691885624573972) (lf 974931) (lf 974931))) (node (node (lf 50031738740763) (lf 105562176487478) (lf 50031738740763) (lf 50031738740763)) (node (lf 1144019871287591070) (lf 16643981366) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 999920078253801626) (lf 1103472078725873686) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 140204243271902) (lf 828750302432985110) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14966841503) (lf 1080987063388209163) (lf 14966841503) (lf 14966841503)) (node (lf 14027366537) (lf 139653412798566) (lf 14027366537) (lf 14027366537)) (node (lf 123709622460577) (lf 6272568599774962565128) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309867) (lf 8191120065332397817882) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 882806692772347936) (lf 1597573)) (node (lf 1008911880453079196) (lf 94568469331996) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13893214411) (lf 981896874993221686) (lf 13893214411) (lf 13893214411)) (node (lf 1603336999258325028) (lf 7969714090555602108424) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 95118293082253) (lf 3309935) (lf 1044936280029069354) (lf 95118293082253)) (node (lf 12550791339) (lf 16643981352) (lf 12550791339) (lf 12550791339)) (node (lf 123709085573325) (lf 1008911876358930496) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175177901) (lf 8559964867118130970636) (lf 16175177901) (lf 16175177901))) (node (node (lf 7748434236364146507923) (lf 139646432772107) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 112161729380396) (lf 16644571321) (lf 16644571321)) (node (lf 135804116066455) (lf 1008926170010091610) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523817079) (lf 7010501419716539875348) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214830107) (lf 954865381221548043) (lf 2214830107) (lf 2214830107)) (node (lf 14161633475) (lf 131954281152576) (lf 14161633475) (lf 14161633475)) (node (lf 69825364451415) (lf 134703329247300) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227913) (lf 7674593214670058078230) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 828753601907441700) (lf 1409392645)) (node (lf 15235113123) (lf 139648446742556) (lf 15235113123) (lf 15235113123)) (node (lf 121510062301387) (lf 123152013983798) (lf 121510062301387) (lf 121510062301387)) (node (lf 135805324288199) (lf 8781397851398063046664) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647199) (lf 3424633) (lf 999907981276201030) (lf 647199)) (node (lf 1433647) (lf 963872580610506792) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 8043744298613848326220) (lf 1728595) (lf 1728595)) (node (lf 140203907735783) (lf 7453205258689818394636) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5838659603) (lf 13690830859) (lf 5838659603) (lf 5838659603)) (node (lf 483357) (lf 8043645201829859950636) (lf 483357) (lf 483357)) (node (lf 8120901717) (lf 9150621011627589025888) (lf 8120901717) (lf 8120901717)) (node (lf 1144050661371723990) (lf 8560036929110215540756) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 121506840682645) (lf 1080969471201902603) (lf 121506840682645) (lf 121506840682645)) (node (lf 13758931077) (lf 126458065109076) (lf 13758931077) (lf 13758931077)) (node (lf 122610245099679) (lf 5460866824533992112136) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227927) (lf 7969849206241004863510) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7231862348606289805445) (lf 3391835) (lf 8191327236412815376420) (lf 7231862348606289805445)) (node (lf 56628003282983) (lf 8265096193911231774748) (lf 56628003282983) (lf 56628003282983)) (node (lf 1695823) (lf 864793389747929146) (lf 1695823) (lf 1695823)) (node (lf 57731273498665) (lf 8191246156226359771144) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695919) (lf 9060139019) (lf 8560262132181328658494) (lf 1695919)) (node (lf 16040583343) (lf 981901273039798312) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 963886875201421396) (lf 46734814781461) (lf 46734814781461)) (node (lf 1657386792662138960) (lf 1071957875780075532) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5972877321) (lf 1138788) (lf 5972877321) (lf 5972877321)) (node (lf 96114251527134608588390430) (lf 9150593961442522431532) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1558297154224275482) (lf 1103472077786349576) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1941725) (lf 7674755343157132083220) (lf 1941725) (lf 1941725))) (node (node (lf 4228112407) (lf 981902375571374166) (lf 4228112407) (lf 4228112407)) (node (lf 14027382981) (lf 139652607492186) (lf 14027382981) (lf 14027382981)) (node (lf 1585320401457315920) (lf 6124985639985762959368) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227943) (lf 6051252716781923729434) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79174032212100) (lf 3391845) (lf 8560145025396877279270) (lf 79174032212100)) (node (lf 57727112241161) (lf 94564711235624) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 9371981919621785370682) (lf 14966972619) (lf 14966972619)) (node (lf 16040960203) (lf 7010429357724455305228) (lf 16040960203) (lf 16040960203))) (node (node (lf 1319057) (lf 9060139048) (lf 1319057) (lf 1319057)) (node (lf 3691405331) (lf 123152013983784) (lf 3691405331) (lf 3691405331)) (node (lf 1761367) (lf 981902373222563926) (lf 1761367) (lf 1761367)) (node (lf 679987) (lf 7305604288900155785236) (lf 679987) (lf 679987))) (node (node (lf 102815008792731) (lf 116553870131211) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575609) (lf 116560715481146) (lf 12953575609) (lf 12953575609)) (node (lf 14832853205) (lf 1103509462390210586) (lf 14832853205) (lf 14832853205)) (node (lf 1148553160883421374) (lf 7674566193072293806102) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 4362346525) (lf 139647037456484) (lf 4362346525) (lf 4362346525)) (node (lf 15638143185) (lf 918836583665713206) (lf 15638143185) (lf 15638143185)) (node (lf 1013431976446263456) (lf 7305586267904576503816) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3359031) (lf 6125057710773940551712) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155659) (lf 3244349) (lf 7674584212968361459744) (lf 155659)) (node (lf 53330676293649) (lf 1144040758250029158) (lf 53330676293649) (lf 53330676293649)) (node (lf 972891882010476680) (lf 1080966172666970166) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 6778806307) (lf 5903651732698609958920) (lf 6778806307) (lf 6778806307))) (node (node (lf 614411) (lf 3359079) (lf 7969903258232626429990) (lf 614411)) (node (lf 1333122667058069512) (lf 442408) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 8781650092566125297862) (lf 8486421113790339317824) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040681643) (lf 7969660049559096819724) (lf 16040681643) (lf 16040681643))) (node (node (lf 1812111379) (lf 116557561364520) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 131948912345128) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 8486511197877514797142) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 828750302298767380) (lf 2007219) (lf 2007219))) (node (node (lf 102815008776339) (lf 123151745204235) (lf 102815008776339) (lf 102815008776339)) (node (lf 4765294659) (lf 126456320278586) (lf 4765294659) (lf 4765294659)) (node (lf 15101304989) (lf 1103489671851704356) (lf 15101304989) (lf 15101304989)) (node (lf 3293443) (lf 6125057705276382412822) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3260743) (lf 999900283084193824) (lf 1204363)) (node (lf 2617548835) (lf 102265050841116) (lf 2617548835) (lf 2617548835)) (node (lf 14698537163) (lf 1035944469373550646) (lf 14698537163) (lf 14698537163)) (node (lf 57731273252903) (lf 7305649318299359805448) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552835717) (lf 3457393) (lf 972881985465417790) (lf 112711552835717)) (node (lf 3020251149) (lf 116553870131240) (lf 3020251149) (lf 3020251149)) (node (lf 15101206733) (lf 1035933474257403968) (lf 15101206733) (lf 15101206733)) (node (lf 62129856897071) (lf 7231817308207136849932) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10182981046450943836164) (lf 94564711235595) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638576050203) (lf 11543543852) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061472918) (lf 1080983764853358682) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800663) (lf 7969732111551181389844) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214830101) (lf 1035930177937129530) (lf 2214830101) (lf 2214830101)) (node (lf 55531042086981) (lf 119860458373196) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025195735) (lf 134705074077790) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244301) (lf 7969759134248457289750) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 855785095276511268) (lf 4630814725)) (node (lf 10773096719422698307588) (lf 8486340029205837201436) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 114912724033677) (lf 126450683117622) (lf 114912724033677) (lf 114912724033677)) (node (lf 135805726941351) (lf 891813890416492552) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302673) (lf 3187075) (lf 972891881070067792) (lf 1302673)) (node (lf 7449468967) (lf 954868679756480552) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 9150593979034708475980) (lf 6107619411) (lf 6107619411)) (node (lf 16040911055) (lf 7969732107153134878732) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517546408279781031942) (lf 14362402902) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 8486421102795223040044) (lf 1564735) (lf 1564735)) (node (lf 15101272279) (lf 1117019159478976612) (lf 15101272279) (lf 15101272279)) (node (lf 206716307046488) (lf 972878684514615316) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 990879889489084556) (lf 981896874993221643) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027664488512300269574) (lf 123159664394326) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9371954918371161194702) (lf 6124949611188743929864) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3162395) (lf 8560172038198548529174) (lf 3162395) (lf 3162395)))) (node (node (node (lf 581639) (lf 3244383) (lf 828755801064947750) (lf 581639)) (node (lf 88859811084653856798556166) (lf 8486511165991677591580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 918836585276473402) (lf 5302214727) (lf 5302214727)) (node (lf 62129454227497) (lf 8191327221019652587528) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5435957261) (lf 10470088732) (lf 8191291226307494019142) (lf 5435957261)) (node (lf 16174817453) (lf 1117009263874179112) (lf 16174817453) (lf 16174817453)) (node (lf 1531270608053633044) (lf 1008922871475208276) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16175194345) (lf 828744804740546580) (lf 16175194345) (lf 16175194345))) (node (node (lf 1261056276323024916) (lf 16107266160) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 140200686117039) (lf 14227767350) (lf 140200686117039) (lf 140200686117039)) (node (lf 121510733373595) (lf 134702523580428) (lf 121510733373595) (lf 121510733373595)) (node (lf 1720444884563640382) (lf 8560289130689348747284) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12819112095) (lf 1144031962157006934) (lf 12819112095) (lf 12819112095)) (node (lf 15638077639) (lf 139653010145376) (lf 15638077639) (lf 15638077639)) (node (lf 123710025212113) (lf 7969660047360073564168) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408169) (lf 7305631313796454940698) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 548883) (lf 3350935) (lf 7231871362397781671968) (lf 548883)) (node (lf 123708011454623) (lf 1144050653854679160) (lf 123708011454623) (lf 123708011454623)) (node (lf 1044953874766004360) (lf 981890277923356726) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 15504007331) (lf 6125039683181291503624) (lf 15504007331) (lf 15504007331))) (node (node (lf 1663115) (lf 3309929) (lf 8191327237512327004198) (lf 1663115)) (node (lf 10994520702001000833034) (lf 14227767336) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 53331750395921) (lf 8855392024062220468288) (lf 53331750395921) (lf 53331750395921)) (node (lf 130857723052202) (lf 6124994649384040972300) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 12013707411) (lf 6711214091) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 1117019159478976552) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804653084887) (lf 1080981565830103126) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859795) (lf 7674566191972782178324) (lf 1859795) (lf 1859795))) (node (node (lf 6862900449933387776138) (lf 131950455947318) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13356277955) (lf 112163071557696) (lf 13356277955) (lf 13356277955)) (node (lf 1826911) (lf 1103509463061299236) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 7969732112650693017622) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3195211) (lf 7969876233336327274528) (lf 1597587)) (node (lf 11476967587) (lf 117658213859356) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 1117010363385823286) (lf 44535388921925) (lf 44535388921925)) (node (lf 108203214782563847118569510) (lf 8781388844198808289288) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 7527046280383705464964) (lf 3391859) (lf 909834889216999492) (lf 7527046280383705464964)) (node (lf 11611234445) (lf 126450682740776) (lf 11611234445) (lf 11611234445)) (node (lf 123709085556881) (lf 9372062987713613070400) (lf 123709085556881) (lf 123709085556881)) (node (lf 13503521126143398363182) (lf 7969687071156861091852) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 954848892909928580) (lf 12483354682) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104466155454634) (lf 139649520484396) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526426882133) (lf 9372026973210245202010) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 828753600833699860) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521223397525) (lf 918839882200645643) (lf 88521223397525) (lf 88521223397525)) (node (lf 11953868503918561476612) (lf 131955086458956) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025162959) (lf 1103509465208782916) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162383) (lf 909828289865531414) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221568645) (lf 3539285) (lf 972878685588357156) (lf 13221568645)) (node (lf 11544076450) (lf 9150449837458353291292) (lf 11544076450) (lf 11544076450)) (node (lf 130305886822541) (lf 1144040757645852726) (lf 130305886822541) (lf 130305886822541)) (node (lf 8781695141208057757862) (lf 1044936277747367944) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433739) (lf 3383707) (lf 999917876880851032) (lf 1433739)) (node (lf 1564847) (lf 1144019866924613672) (lf 1564847) (lf 1564847)) (node (lf 14295916691) (lf 1144026463994675276) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452495) (lf 8560036924712169029644) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117657878806662) (lf 14630469643) (lf 117657878806662) (lf 117657878806662)) (node (lf 69823350956087) (lf 8855392013067104190508) (lf 69823350956087) (lf 69823350956087)) (node (lf 136904298930389) (lf 1144050653250650212) (lf 136904298930389) (lf 136904298930389)) (node (lf 1121531563521933528) (lf 7969849205141493235732) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2214846491) (lf 1008922873824018516) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768159698950) (lf 136353804124246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9371954918370892693662) (lf 7674476113383164837896) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3440925) (lf 7969930271034297679894) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1630343) (lf 3375457) (lf 909828290939273254) (lf 1630343)) (node (lf 95668720124038) (lf 1080949679992897564) (lf 95668720124038) (lf 95668720124038)) (node (lf 7449731143) (lf 963872581550260282) (lf 7449731143) (lf 7449731143)) (node (lf 13282160193960349040680) (lf 5534689831825006821388) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9731940489) (lf 954848888546885643) (lf 8560289163674697580624) (lf 9731940489)) (node (lf 131954281660588) (lf 1080981565829988392) (lf 131954281660588) (lf 131954281660588)) (node (lf 119311307415701) (lf 1080980466318475348) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175145169) (lf 8191029990041315360788) (lf 16175145169) (lf 16175145169))) (node (node (lf 50029859676187) (lf 17046757502) (lf 50029859676187) (lf 50029859676187)) (node (lf 864796144299262110) (lf 819254) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 120410684874907) (lf 1103472078591655956) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204310388927) (lf 8559982887014198624278) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14966579355) (lf 1117012563415990362) (lf 14966579355) (lf 14966579355)) (node (lf 15637995657) (lf 17046683748) (lf 15637995657) (lf 15637995657)) (node (lf 123710025113761) (lf 5903633718300100444168) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195179) (lf 828753601236353050) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 8560036935707285307424) (lf 1138821)) (node (lf 123708011454609) (lf 85768618180636) (lf 123708011454609) (lf 123708011454609)) (node (lf 12175256455500821782538) (lf 1080969471201902646) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 57731139018789) (lf 7305631303900850290696) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000833945388945089052676) (lf 3244399) (lf 8781650069469870669862) (lf 81000833945388945089052676)) (node (lf 11611234467) (lf 819240) (lf 11611234467) (lf 11611234467)) (node (lf 12396716465226540220432) (lf 981890278594658368) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1941709) (lf 7674521151578461880332) (lf 1941709) (lf 1941709))) (node (node (lf 14161207443) (lf 136348502523944) (lf 14161207443) (lf 14161207443)) (node (lf 16644571321) (lf 11543167020) (lf 16644571321) (lf 16644571321)) (node (lf 122609976631495) (lf 9371981935014948159574) (lf 122609976631495) (lf 122609976631495)) (node (lf 2040053) (lf 6125057704176870785044) (lf 2040053) (lf 2040053))) (node (node (lf 1286173) (lf 139646432886795) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 123158187999296) (lf 13624729795) (lf 13624729795)) (node (lf 69825498701911) (lf 134702523826218) (lf 69825498701911) (lf 69825498701911)) (node (lf 3383707) (lf 7010510428015306260502) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3391821) (lf 7969930276531855818784) (lf 872488965)) (node (lf 12013854883) (lf 126454307012636) (lf 12013854883) (lf 12013854883)) (node (lf 1495239061920104516) (lf 1035947767908483126) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 135805726957799) (lf 7969741112153366380552) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 385035) (lf 3252619) (lf 1071964475802632260) (lf 385035)) (node (lf 15906218149) (lf 864793387331960872) (lf 15906218149) (lf 15906218149)) (node (lf 16174948497) (lf 8486457149184428113996) (lf 16174948497) (lf 16174948497)) (node (lf 17114734831) (lf 7010483400919983849484) (lf 17114734831) (lf 17114734831))) (node (node (lf 116558702747780) (lf 12885426187) (lf 116558702747780) (lf 116558702747780)) (node (lf 855786745484361882) (lf 1144008871808253996) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120901719) (lf 1117015860944076896) (lf 8120901719) (lf 8120901719)) (node (lf 17114783975) (lf 7674593213570546450452) (lf 17114783975) (lf 17114783975))) (node (node (lf 121506572230805) (lf 981890277923356683) (lf 121506572230805) (lf 121506572230805)) (node (lf 13758931139) (lf 119860995244116) (lf 13758931139) (lf 13758931139)) (node (lf 140202833862815) (lf 1103509466550960216) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293455) (lf 1044936278686892054) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 7969876235535350530084) (lf 11074183301)) (node (lf 1368103) (lf 8486421093999130017820) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132620) (lf 7896071256936496496698) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1908841) (lf 7674728314962298044424) (lf 1908841) (lf 1908841))) (node (node (lf 1695879) (lf 3506559) (lf 1071978769453793374) (lf 1695879)) (node (lf 16040452267) (lf 1117004865827602472) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 9150666036628746534988) (lf 14698569923) (lf 14698569923)) (node (lf 62129856913489) (lf 936849886958714892) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5972877333) (lf 15033524320) (lf 5972877333) (lf 5972877333)) (node (lf 69823216672815) (lf 8855401020266358947884) (lf 69823216672815) (lf 69823216672815)) (node (lf 1794139) (lf 9372063014101892137072) (lf 1794139) (lf 1794139)) (node (lf 1121530463204868280) (lf 7969885233938512265236) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2080595991) (lf 1117009264881107028) (lf 2080595991) (lf 2080595991)) (node (lf 15503843527) (lf 126458467762266) (lf 15503843527) (lf 15503843527)) (node (lf 53332690018337) (lf 5682263782215928414216) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260709) (lf 8781623039076013375510) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2751602697) (lf 3490145) (lf 1044936279760633894) (lf 2751602697)) (node (lf 1035923583015338118) (lf 918828887084204072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966989007) (lf 1080966172667314234) (lf 14966989007) (lf 14966989007)) (node (lf 16712016103) (lf 6124985642184786214924) (lf 16712016103) (lf 16712016103))) (node (node (lf 10805715081) (lf 1105960) (lf 10805715081) (lf 10805715081)) (node (lf 131954281644176) (lf 1035947767908483112) (lf 131954281644176) (lf 131954281644176)) (node (lf 9002984002601856041108) (lf 9371981933915436531796) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974899) (lf 6125012668180596998164) (lf 974899) (lf 974899))) (node (node (lf 85231410240267290920763402) (lf 112155286749191) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1144019321196232862) (lf 17046683702) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 990912328639266970) (lf 134702523662358) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 140204243271870) (lf 7010483406417541988374) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1318945) (lf 1144037459715145824) (lf 1318945) (lf 1318945)) (node (lf 15638143173) (lf 136355548954736) (lf 15638143173) (lf 15638143173)) (node (lf 1013431976714764496) (lf 828744803935240200) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326251) (lf 882806692369694746) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 891813892027105312) (lf 1138823)) (node (lf 8265006124671624773776) (lf 7527046286976412385308) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 120410282221763) (lf 112156897542198) (lf 120410282221763) (lf 120410282221763)) (node (lf 1603338648727093284) (lf 8191075019440519381000) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 112710479126669) (lf 3342703) (lf 882809992917844030) (lf 112710479126669)) (node (lf 12550758563) (lf 17046683688) (lf 12550758563) (lf 12550758563)) (node (lf 132505178595533) (lf 8486511185782886891584) (lf 132505178595533) (lf 132505178595533)) (node (lf 15906480301) (lf 6051225687487578062860) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 11543830572) (lf 1220629) (lf 1220629)) (node (lf 16644571321) (lf 116559775957036) (lf 16644571321) (lf 16644571321)) (node (lf 9076798002144061571270) (lf 8486511200076538052698) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 7231862348601457147924) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944730714125) (lf 963872583899070522) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 136352327729216) (lf 15235375299) (lf 15235375299)) (node (lf 105784551419033653416149022) (lf 134703463465030) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260681) (lf 7969741119849947774998) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 7674593222366639472676) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 85768618295324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 1035951066443415606) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805324288167) (lf 7969759126551875895304) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 647215) (lf 3449251) (lf 1044943977549987910) (lf 647215)) (node (lf 3154468903) (lf 102261292744744) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 8265105227498765598796) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 7674566187574735667212) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3691241495) (lf 13691347020) (lf 3691241495) (lf 3691241495)) (node (lf 532525) (lf 8486367059599694495788) (lf 532525) (lf 532525)) (node (lf 8120967257) (lf 9371981940512506298464) (lf 8120967257) (lf 8120967257)) (node (lf 2039929) (lf 855785094202769428) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682637) (lf 1116998269764829248) (lf 121506840682637) (lf 121506840682637)) (node (lf 14295801989) (lf 131955623329876) (lf 14295801989) (lf 14295801989)) (node (lf 140202699612367) (lf 5534653800828964536328) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277079) (lf 8781505945485701529622) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3440987) (lf 8560262117887677497380) (lf 1105927)) (node (lf 56628540153895) (lf 8043744272225569259548) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465227) (lf 8486367067296275890234) (lf 5436465227) (lf 5436465227)) (node (lf 66528037642343) (lf 7674755336560062316552) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7600842271574581133446) (lf 139647037456395) (lf 7969930296323065118788) (lf 7600842271574581133446)) (node (lf 12953444525) (lf 1008922871206674472) (lf 12953444525) (lf 12953444525)) (node (lf 48933972254741) (lf 8486466160781729382484) (lf 48933972254741) (lf 48933972254741)) (node (lf 202317723664464) (lf 7969903243938975268876) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 2214764553) (lf 15436144742) (lf 2214764553) (lf 2214764553)) (node (lf 96114251522628260181950494) (lf 1080958476085919788) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1558297154224209946) (lf 134702523547656) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 16376496348) (lf 7969903248337021779988) (lf 16376496348) (lf 16376496348))) (node (node (lf 6375596055) (lf 1008923973335646294) (lf 6375596055) (lf 6375596055)) (node (lf 14564253893) (lf 15033204832) (lf 14564253893) (lf 14564253893)) (node (lf 1585320401457315872) (lf 6272559592575707807752) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260711) (lf 6125039693076896153626) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1138699) (lf 3424613) (lf 7969876236634862157862) (lf 1138699)) (node (lf 57727112224777) (lf 1035922479140667432) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714443) (lf 9372062984415078187066) (lf 16040714443) (lf 16040714443)) (node (lf 16040960171) (lf 7231790286609372577804) (lf 16040960171) (lf 16040960171))) (node (node (lf 14027071633) (lf 3624206347) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 1035951066443415592) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 8486484176279750525014) (lf 52232775721031) (lf 52232775721031)) (node (lf 1666396739890462770) (lf 7674539170375017906196) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 120407194837147) (lf 117656804573238) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389089) (lf 117660227125306) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832853197) (lf 1103472079396962336) (lf 14832853197) (lf 14832853197)) (node (lf 3162371) (lf 7969714098252183502870) (lf 3162371) (lf 3162371))) (node (node (lf 6509830173) (lf 139646433263627) (lf 6509830173) (lf 6509830173)) (node (lf 14564335753) (lf 963872580610506806) (lf 14564335753) (lf 14564335753)) (node (lf 1013430876934635680) (lf 7674521149379438624776) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3408183) (lf 828752502127362080) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p39884 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20843cc527180c2021c3c49252a4df1f244114889915e2222936c38d083149ae0809266a4d3208c417c8c9105d499e04682cb01bd1ebe03080c10f5e231c3cc80790006491a932c2e901bd498e07e821aa4c31d8c2d2525f80da0b3406f525b83b2020c92d525d88ee174292dc109060e477292cc4ab01bd495e06582f4a4ab00dc04c47f18f3a1fc2929c45f00c20e341e4525181821ebc463883d092d1ee63dc80c0a49f22dc3c251258bb24492926c7890799492e3d780c0a49303043d788c70f3201e2923c25504cd22be46588af0dfd2a861a58aa0a48b1bbc17a5243864e0d6a920c5d909310d760e680c701b21d8c358835d0daa0de417a480d9136203291fc6ef05e148f615182eca39b004c06091cd0f051fd643587f4a47701ac0f985110299207645b881ca4731b9c895482b901e20aa665c1bb1995476e8ed80c0a46f08bc12647b18f6203028e7c3270182473c0bb523587060c7a892c0c1093244943d7523385a21bc2918c73f063548be085920085170c9c145522d898e16442ae522b8b2234e28dcc06d237148a626084e0a44f02141455225a42a488e14087e911811fce44d87f2a44301a402591b2999b01a40258ccca43f210c40787ac8f571fd443587aaa43b03cc15a82eca3eb022407982b523e91e1e435878684df0b3413747e991521fa290dc0c701a6478a90cc3d90a514696260853d23491e4e3c9884ca3730b348dc5217a2b6177a90ac71d0e85484e15a81caa423234442ec8cb10b9483e3de87f0a41b177c8ad8744917b22fc45e47b78f6e030242bc85710f2235a423c8cb108d482e39385970ed148260f68376a40f196c88b51bb81e246ea466c8cf119a466a902c47901bd480e24285cc8fb303bc3ec520180d607c40a551ff851a1fbe06091cd0fdd1fb646387eca3fb08ac314826ca3f722dc3ee479d916e1e728eec063018247740a351f981fe17d411047a591921e928fbd10510f5470637f91c110f547d602980aaa3cf0214032822b23ce0a343ed91f391921fba8f8c06523cd47be0e7819b0182025c8edc7af118e1e8a3ecc089009202aa3c6c049009607223c4c82b01821e343dc47818fb21f843c087890f3220a48ed47b38f6603028edd1db00f147b61c391eb81820f243d98825916e20928f4c7e110d620a28f3c22b04cd47961c68507079d478e025807ca3c3023c8efc47301bd1ef645b87bca3bb1ef445b87b2a3b700141e451bb811206ec8dd51d985b2475e036826ea3ab226c3e551c3a3861f628e9c8c70fb11f2646487c89043231c41051d18182473e3e491cd91921ec20c9c08b0325472e1678376a393031c17651c781de01f28e2c10b02951efe3df889b0fbd470e4638798a383233c45651bf8f121f8212ac7e101821e243db424f849e006c12a4195811606528dec22b04c906560898194a377014405551b9845a09ba453c8d50db61e463c888a6a36f441c3a051b581f20bc28d9c0f700f946c60458194a35f12042e8510b8e3a442a1b9c6770c990dc61b980d906e146b635e8776900b1c641dd858909e51e563ca8804a35708dc11c8714a2df16348b751a984be3e7a8d3c7170aa219dc3a751a589c6468e42687450f271e4c46151a1a31e1e5e3cb88cca33f07fc2ef519d813e116a8cdc71d0ed11e5e3cb88b90e89466606e85cea32f462c2ef517d8e2e45f28cac71d0e89464e8a48032a323177c25f88731092138a8c7c7290ed11ff646787fca31b19e4378518b908e232c43851898982138a8c3c57f0ebd46160a1830e916322c437f4849917e21228c1c7310eed1f0e3c987c2a303015c128485b919e216a8bfc85b119e22e28bec6730e9d45ee07e82eca2f31c5c33c874ea2ef08542ff478f8f1e200418751758aba1bfc42f88bf116145ce4228851919e21428b8c2eb05c6037a370c6e10ebd45be108809f038d45b6397853522d7050c28451698e06446a8b3c2d5054145961d780131032231c3bf51638d2e15fc2118450a2c31d9436c88cd119e22828afc74122bb17748adc8bd117e21ca8acc729069e0c328abc4bf09c14556118822f0669335e1b2833099a7146428b811c99a301a4666c0f900f9149e1cb85269997042c0964cc99992332c32c866519a5332e66b865b19a133266668ccb0cbe33228a9c12d005a094a8a8c0cb01b6086a8a7c82711361efa8a6c6330c7a1c528a5c0d101ae00ca8a4c23104661c528a3c7310e6a171a8a2c06f0e9e1ccc39a83daa2871bc41689141890a037a89fc58508ad44f623b913a9eb33d8c77785031eb144ee0f485c8a27303dc0f2821aa26f03dc89ac06900f921964638864a267161422d4223818a034c10f421d8446031c10e47578aa61d5a898c69f0ebd44be38b8756a25b1c5c3988752a25703f4894c38305e9449e24a8821224b231c41e45f385a21b4a293c08f08f610aa290c5270e1614822f4c5f30ebd172e0f4821b0bd21d7a2e3c5cb01b6171a891c4770b994486391853f0e89447e34f911d8e0a446e2c6875ea23308d415051178e86186c88ac8bb10fb232c43e51138d3e44462c2875ea21f128425a80dea21b1c7432886550cae1a84885c74322131d9c883c8b9220b233c46651038e4214dc3a251018236064287fc7230e89323e647833f169d43f626684cf006509de11a82d304ed43ee2c890f9898e156a87bc25f0501) (ReplayFast.packedGroup 6 0x21829acc48d08714d5e3b88330a6ab48b49a9d34f10bd4d460fb8384a69f22f43a2534d88ee12e406f534b89821582904c2d5065a48229a4c7390ef94d1e0328829104a46fc3d9800904cd4d1604480f101bd4d0e00c824ca68315fc2bb4889911218b299fc05501594cf6193835ea677015c12953398f4a208a99bc38d266b0f24939d27300f14a060f480ff2501453e0318507116e453c0a35333834a0252998c60b0d154cbe2c381caa65b0b3c1be9244a6570124056532982264a422dcc5b909a215c2993c69f08b144062b59100a64b1ce43bb532383d6052a990c10d03c606bc0c747ab857e08ac3d5531f81ce010421a80988f77063c0c9811b0ae109263cc8078824f1eec3ea87850492049a98ec1e50702088298dc1e704414c662808146a53f184c94f464585a24c62321c6430c8a1c5298cc6e905e94c5e07e91bb0376014415c80ad026e4c562c493138e321d7a988c08903914c3e2c5875ea61b4a2c0e1530b8b1a02ba1cdc39b07321c528e7c0850582473a3f7c08505820c9c3f751c3a386099a942c2b925094c263608774a60f0b3c07e838105d94c16260855aa3d30b443bb4269a3d209a2922c10124894c0e24083daa60301ac0f880dea5ff17bc11052fd8e7216c43bc52fb9086126297cc1f302954bde34b8690a5eb1b2c3ba5201a4024bce00c9134a5e31a54977c6b70d1d4bb616882eca5d70b4437382f0a51f01ac94752e98dda1d7a973c2b70ebd4b960fa836ea5c71a6c3af4177864e07640bb52e186c6037a96fc2cf03ea4a0a8a0c1f522814b7636992db8c161a4296cc5430992201296bc5db09294b561c383c6a5a71ae406f52d18d320aea967c6af101e1f8a966c10b02994b2e00883c8a58b1214962514185ba4502124c3a5049147a68f483cca593182c32852c78d2a1a42962c77325714b0e01b80e30f554b0621a8096a57f162427a52bd8e2e1d7a95dc507028d4ae616e86d2a56f0e3c1ed52b580460932959c32106dd4ac627e862107b54abe3ce8078a55b1c5c18c52ab809a44d2954c627254f0e1c1e452a588ea0f6a94ec37f06294a1622580aea4fb1ce43ba52718c06445a936c48301bd498634b875ea4b71dcc16e8374888f03d422380ae8f5702543d5828c872b06fc3af4393872a0e4c38a52558e7216c43ba524b809644d2923c8770bb94906099858b038d47f613591efa3d20f221aec47106b9479e040927ca3cb019492351e381ca47ba8a9c46724e11e0603387808f970b043e5480b80ca202a145c085051545160758494919f118c92048cb810e49b2464c47124c1231e162925a917f019c8fe48b788d2479245ac717228922ce02b9152916301bc94248ad81024952454c2bf23cd1d5e38b875680f3018403c4177810605da132c06504c902660408098851b02141464179810605e20bdc08302f50f2e03383ca8793019c1e440958102025220ac08708290f1e03383c6879f019c1e743cd80ce0f32134c06504d109b6032826c84cf0194133426b80ca09aa0a3c063028d104e0438412882f021c20b40978102025a44fc48d086d0a4604282908833021c20c428f810a0a3a44ec7172539226e03591e2912722fc458488b917e222a42ac8bf10a9200645f880090ff22fc43f4837919620da3fcc8cb0ff11e1645b87848fab22dc3ea47bb916e1eea43cc8c724951dfe463877e905b231c4494817918e20b240ac81710291fae40b87ea8f8b205c3e2487790f221da431c87910c5213643c884c907721e441d488d9152223241cc8a9107122064548880900f233c4034887919e221a407c80f113d2246407889090db203c4364843901e210a40fc80f103d21ae435889c911f21ac447434591360d12434c89b10d11f4644d87d08f0723243c1481b9192206a37fc8b50dfd202645986fe900f22b437f434590120d123c5c8070689004e3c580128f0b1e1400947838f06004a3bfc77f00254a860e792a084df01b413751a78e66469a8b3c08d22cd10ae047842a815f0224057427380da09ca138c06d04e109d60368274854302341505119811a44623a7c7170e9d13d638c84f4829701ac0a5415180d60542056c089015902ae04480aa81630224058414f80d6053a0a6c06b029913ee38c84fa89ef1c6427b44f38e3213ca27cc71909f11d4638b87508eab1c5c3aa47538e2e1d4a880c08b220106460458190831f022c0c7517d8e6645f213bc06d04ed4a8e0f291c580d64712950c083020e06640bb529f8c2200ca948c06b25214a762a587350e9d46ce03581e523651f2e04281d9064e1f2c0bb51c7809201ac8e3529b8d3e114289ec5ef22794a660f485ed04350f6e03783daa48713b409b47cb8f960a428dec5cd0b9e20ce26885768fe71adc3bd47cb8fe61f2a3eec2c500ca076492187dd2379202e16281d9064e46f41af87dd8fba22dc40547e1901e20ca3e3c7a3118e1f1a3c3c0130f0e1f8294bc67505e94a5601783c0a527022c0f79282a52307940a5528f83ca037a946c3d90a491fbe3f782908f6b120432a40c18f6a0302945c04900d2471a944c04d226d4a1e0268cd0a50b040423a80dea5070404940c47701bd49fe07c807c997b141c65e524f8026493c3d3407d8046006c03e527da3b6026293dc4b30bfd46ce8d9814aa4f301ac0a691b3803246ca93bc763162149d604291dca4e7)) (q (ReplayFast.packedGroup 6 0xec82682f1056a0ab415b8ed721361d7c04082bf0b02158c2b2821b21863fe4811843308ce478aa78c06f00d601a47d68e4702b2407aa77c909028623f2a76c0150046094aa75c85110dd53a68b9916ca9cf1c5c06b80d5018a539c178941b230f1a7c8c354e78dd21bbc8c1873106fa1d42a72d1350036475aa64c78104cd1f1e07381db033e156496087c72991538e2c081caa9c3089ca6fc2c704cd537607184690ab20e24219841310621f843ce881d0f5a01e41d882450131536e099812d29b3162c27952afa55e2102a6bc01d004a00ac01890fd09ed535622f842f08260ebca69c81d106153463058692a99f036c0658220a99b0b4c158869505e1532e1c8842aa993041c0cf8178a98f15ac8d854c5a356475aa61c55902f553060eb8109028d52fe03181df0f6d0e7e1cf8714a97b0314061839100b200caa5dc2bf04d952e62a385f724e6443aa5bc217095e17eaa5ac1c7265e52ce08691b0a9634d94a4d54af8d8a1ddaa56ca3502462eeaa55c8e7024625024acc959048a23daa54cf211e4e140c77154a780da09c401480dea94b22ec43e8618a2eb0bec0b99174a9471af4a50c7370ee9527e38f8740a54b102c952840ea93b1544402549b8b0e17eaa4cc1e727a5525e38e8740a92b1be426e861ca9271d74a48c1c7038a0144057548f88461162a46c5950ab54a5600c9294a5b7023c04692daa91721fc452548984be41daa43d2ef1246022404692d0a387180488b4933a38601e2491c92312655216422948390a21422a40c0d1019e023c04687090e661cc4a32547f824650fa8d6c737235951f6122861ea8f7097c44454798a963be274bc08f011616042ba4e93a8f23a5c2178e92a8f310c42198fc2a8ef1ccc3a8547582863ed2a39c02923ad51c62a48ef892470cec49154518b0a5142a37c4a70bfd51b68828766a8c3023c044869728c13ade34a8eb68dff1bfca35c84d09c151a60448027002e022c09981c8a8cf163422b54658d221a4c34a86d2a89f15eca275463886a10bc76a54518d365142a30c4a708ad517e2a684f2a8970224045944aa51b1cec946545d8b0615049bf545b8d62516643587b6a8af3c0c0cd8e74a8ab0d4c885498d8e461c7c4c654538af6086aa28c08f011212b422b544f811e022c2d58574a89b19ac3a1544b8b0e08540e35445a88a0e0c92054498a764622a23c8eb02462512a22c8eb067a24caa21d44302ba0c1c79c54439bc605747a754418e5e4612a1fc4bf0a62138aa1ec72f028614c4091850922e6138a920c089004e005c0459241038550ee2658576a8731d740e346318c621c52a1bc089002e0234014943184a60aea99bc467266d509e15d92ef802e00a41294fe3861e50bc3a14eb7811e02349774ea59d6e3a92784c72328613adea138f09033e3ada3c7c78f11a53a967528fe2a86b19d43af82b705e150cea17830ea8630c3c3a2942f8f2a2312a16c84d118643faa15c5950ab950a63c984e29df31cd43a94ead834a066475648939126234a752cef9034a3a92a13c199033639f2760c19f1d8150861669420a84b01540575423847608f438a5421845a09c2a0fc5cf018e12eaa0ec5ed0b9d506e08084baa8330194113877ea82f11ac1c68629079d505631483cca8270b140f087b2a8230144a06540f8baa168aa06c0f3055e02baa05c1ed065a063aa04c7250ecd501e07e940583ce037a221c58508861d7aa01c6ef07060bbaa00c0fd27ff07a406f53fd85960ab49fdc22f05414fe60f382cf07020dba9fbcedb007a3d2a466c8cd11714fd6260855ca7e7199430f9115a22a1d0a939c06b24e54dce2689372a7e34f4c06f808b06694fbe218842f1cfd4f969f2831ca7db1b6c9f5c79111814f9639a81e727c94fa6743815d1cdd4846908855ca7cf1a4c34b842aa7cb08842a493e3862a1d4a939c06f0a411bde07f80f11d090c4e230927307990c2e18586f706254f8601b93df8862025a9eec55908251fde40787f6a7b7015c09946498c9209c29ecd1d50f52025a9ebc2cf06dd4f5616782eca7a7023416a80dea7a31a5c34653cf820a0424738522784520a9491353cd88de188c1e453cb8a264f260f5811302994f1e0f6832d05aa0dba9e2c2cd05e14f0e15c82f781e602ba177c2f701920bba9e0c385037a1d7a8d0c35323414efe2c680a903954ef69de93bf153a199c5f653bf8cd6199454b53bd97ee2a6c3348beaa77712142f953b9a75a165c42293b7a20a1d929a8c34726a14ed62469160a7674b7c2ff53b184be41a28c8c52d23214ebe301861aa75b12fc29684e2a757221c43d53a98b2e482c2ef93a790ee235a9d2c84911a54e8e2c184f2a74313442b9539f821a063a098c137003204c29cec58725794e6e2658804a7330b541ba5397899613ca9cac6950ebd4e4e07a84baa7231a643af538f81ea02ba9c6c83908754e2e2ca85dea71315f426584f4a70f211c43e86190df213829c2c3a708754e0e26584f8a703132427b537f899213d29bec29906694dee383875ea6f308541c253638afe4d8a9bbc58126e54dd643885dca6e706142b9455f8b2a157a9b8c81b107d4dbe10285e2a6db12242ee526585c249929b5c6b70ee94da636186c101be4d9425c85faa6cf1b0c06f53658426083406f5363884615c29b0c54d0bed4d7e14c868ca6bb0a64197535b9072) (q (ReplayFast.packedGroup 6 0x27cc25f9515131200ec4e788d911fa2434488807922da0e94130879910a61dfc423812127592806500891493e727cc4824989897e13844258845110221448b6898b11fa262413c93aea427152c4ac413b827e04ec8e650eb92b23cac3a690eb00da01ac01080151f2a05540998f2ea1d701b40348e30a0b74ce404b4f2b92b21b94244806f00d2008400a854b0aa210241d1905b026623dc79590eb00da01ac9098ee502be54161c18f72a42705640aa8383207d43ae036806900420054099806b1bba37cc0a983831c1d3cae4ac854b0aa201bc03486e5091210241d1905b11ee1c5c8758f2b11ee09ec0108015026601a4011921304a6376a909d21302a652ac06b80d300d2005401183831c3e38342e4824d0b024b9a909c021002a04cc06b80d300d601a40118dd51c0637c4a5585c9070609342c092129e5701ac0348f2b1c0943ae0108015026601ac13e8f2b1de20e0c0af8f829e57008400a81331e5601b40348f3d02aa38ea795d4ef0042005409980690046094c7958deb02a60e0c7104f2b82aa09e4795505b92b214ac3a8871b0e6623d4a7e90eb13aa189c86a49d5931627544f184bf0286416a4acc8f72a1654244ac801500465414129951f0706543aa8fc2790706547aa85c959062a542aa84c95901aa03140348e672a1223d43a795230cf20bd2a91c06d00d238dc0358e0106fa394c183892aaa2f40dc6f9815b1c1d40de036806b02ba05947b949598dca1224037806912b210343a4950492b31d3c81b89590cee545ca89950caa431bac3af4a01931e097c50055138e6a26124fcc98904be27e24e7c92b04be257a484d25b0ca51b963728909139e544aa8fc06b00d254767c78e2d02b24022a89c8f501aa03148bc82f4aa1f01b403580691c6e541e7cf815920251b9648488f52a1e273c036806b00d21b9481b8e371f3e05641c19012a06f008400a9037130a04cca73c06d00d601a4a738df302c63b92a73c06d00d205740ab8ddca06f251c29a89549f0f05747c346e5939e242447a874f0dca25644c286772a2e54324c2c06f00d6132429249598cee25644c2853b13e7275412f897a930b261412f89f292b3242c29d890491eb035c06987352a0d1b96a878909139e035c069806911ea398ca73806b00d2380406b80d3018a01bc01080150e6a14943a784c909a204cc2e68de72956054c70e837f23061b9425d8697223923d6a8789cf11ea01ac7e7838302b240da47ad50f1212273c06b80d311ea539c037806b0042005439a8525099204cc776806b02be0e0c7bf48f581ae034c47a889d2a0e1d3a47ac0d701a60314037806b0042005401187490cf2094c25d815502b2544c29292d902663c44793821b12b209e488f88f4aa27035c06994e7a9ce173a484c9cf00de01b403580150046148448495112a263f4c84794ef04f2094c82e551380da01aca898fa1139e2424a8b951b8e66546633b874eaa2f14d4a8ac98513e6097c4855513939e24240ae951180de01ac0348e671c06140c72e4e3981a6031403482050442387a484c9cf1c7201ac037852100da24244bf825f13c61ccc33b92c89c7301ac0368069211e38e40ae8fa0aa1f273ca82550d93c625fc12f8908aa13035c0699508aa0b035c069806b2a0a542c0ae95091f69542e06b80d3219e54263a98ef92a0f1cc42e7550581ae034c03487531df21cc42e78e4caa07392c0ad8df6a1eb439c87a8de100d601a4a80c1531bed43d603590e700d23842873d0e702b2057c77350e79e0e05547ba4dff84da1efc0a34de59bfe054c6f2509782b2409a845c06b00d2380c87a8e1e939f273c06b80d3018a152c2a885cf2a02422c8739097276f0e0c11050e781a6035c2e78021002a04cc035806921ce380c87ac1531bd1439e03590f502be3bba84bc06b00d2387c87a8f809207242c1028902a117425c2a880d3139e035c2a585cf21d654040379477276e422c37490e6a8eb39347da81551e914ede06980d70b9e01aca3a509781a6273c06b854b0b9e54040359097276e51dca3ac98b28ea278a9dbc9cf01a6035c2a585cf2a021544875806900d64edc7018fd904fa23da9dbc74b139e034c06b854b0b9e540484b852b276e050c4a350f5a1d60554010801529de04cc877c27d1ecd43ae036806b00d2008400a8e391f4205540998f3aa12f035c06a806f00da18843699085a1ce42548428623212d439e87390eb0c4a43b2873c6270c5243d2845c06f00da43bc8738627211554063a683fd219153fe85e862921ad4ede037806d130a25fc4ca898b0e4e194c2ee86a1276e21baa7ec06f217953ee3b49247a48e235aa7cc581030a07124bac985040a25d2a75d4eb22d940b6183902c9dd705640af8eeaa9ef277c10289b4a9eb01bc03686bd0ca5426e1a39182939f426c3a6852b0aa2273aa79c2ad05d9273e4e7889d062a539e39880d701a6539c1be85c90ef1478e4ac891ea2e716043af503f80da01a478a8f0504fa37624e7c89d00de01a481f84089363273c10289b0a07f0e8c81f8909120a23f4a77872f097e416e284917309c140fea76806d00d2416c8f1903f04fa38aa8f1c06d00d209ec13f8e34a0b701b40348e65211a09e482d509b8e621c5c06b80d501a60314037806d00d601a402f87510cf2152c1fb83fd216243247d890b920e239242e494ef04f2) (ReplayFast.packedGroup 6 0x46828e7c1d9239d1fbe0ec87eeaa5711b4a9555258cb65492a18c759286118ae392862aa9ab0e24a6a54898cc65222a09c06528254ee639393b8a83f11dca0f540f88c6503a189c0eb0625453e0ef914ea67b0b0499e515381d6454aa29c1e328a54c7607e931ca5c7019497154e5859a5392a61c1db2985523e2bf948ea633077c98c541588de5052960c0e72581501e1679406a87b12fca1e541d83d2507291fc101247d4cce01e933285170b0414548cf81da233aac0c467119523260f088c8917f0b0c45f48b780ce22daa2fc58328bd55de2c09576846f08dc139523780b648daaa5c45f2a9555160f79544a9ef07bca7b553381e654ca4efc58d13bd48e61689238a8c31614a30557f83ca05329e2c0f9278955f632c93ae8c930b6c324557b869e463a92dc1f524b54dce2c09372a647044c991528581ea4a12a9cc0f9240122b607188aca98f07bca6346358c6a54e2a89c5452a2544060f79100a2330b4c88c55798c525322abbc1850ae955d6242957385ae037aab8c48d0bb955be386832ea93715342ff4965842a526a47cc22d23ad1fee2a184f285570aac34a89648ff31c2c3a742ab91f21fe44b586990d2e0aac490895b127a1fec122866710fe4ebc30f8961074e469c4a147f991f224b4391944d11761fe4155c081010a1a64490895b048a0aaaab6c8a30db555ae32e8245275d55a61668274aacf1974122828385064ebc43e87e6aacb00b400c8252aac71c4432853e7a7ce1a32ab0c6df27d61d1a9f2c37f27c9557e1c1953e87970e1c1e5555d81ea02c2a64c909299152ee11594ba9fd71ce426885bb0a3d3b061a18b2c9d5f3abc7608feaaab7160c27a5559820203f42fe51af81f20bd228bc517235d555e30f9555a9161b6aa63c11b298d4cae2ed84989447089c1628264944303bc9954a1f943e288c1d38a20aaa71d7414b82baa46f0ab491b5551899615caaa7c0e708ca479aaa6c60f006546de38e91b70ec9552e1c4842f0825552619a8376aa8f011c30b83b0aa8b11f42b685ccaa871a5c30884210d1555065088a1d048a28d2a29c1b328a60642a9fc0fd0432088417682f52a7b161c795553b8d461d9c469880111160c3437d862caa731c24381870f2a6f46ac13955359bc24a1c78d5533855e54c602a80aaa6e310d402080e708c20e1c9b892d51046209440d8841075e14ec24a5371886a010407385310a6a0ebc9b88494aa5f020c08481d72399049e0228126aa5b14c429a853719d554ae041806709fe076c3c492d4aa530e1c230843500824c7c8f387a70282549e41283c6aa4b1c7ca52c603294a1d0aa6fc62929bd4c2e0628015261602aaa91c58d0395545638287010a511e5e3cb8764aa1717aca84c5570b9153de2b681909d5f06940cc8eaea9eb0854a5554ef8ebe1bac17854858afe115a99ac7a501294ad600a92b4a5c702141158782a43b162c9bf47c7808a1f1a909c58525c5387e4608746889b113470f462b8d4618aa8f8c06f00d61c3c3848528a32f1a8c1a79408a1eb1c843a250eb8706491281fc22b23c93fc67f8819b1d993f9e15f91f09f0b233490a4f2b8d3a1d7a75dc7310e9d3aa606a8e5f818a0bd26e7ce5f0866373a48bc741100e22e2479c25f122d080e4798203137d194e41787da8c9f194c384864e9c733eac0ac901c9c3f113c3af4e039c063f9c0cf8eba9c0706940cc8ea89b8311343af4a018e3a1d924fcc4230d15277e34f80a908b527561bf8220939f1cdca7a49b1871a104a4c4c739130925d62be875e92b325646ec8dbd0336375a4acc9591b86067c7034959834a06646e0490b82a6177a481c8770bbd23d606980c5074b0884245430992b20c243a683a501a6031401080150442122c372c55102650c264ac854b12b2154447a8903061205540ac80d3074a031411089590a561b94244806f00d2008400a84090746242c4ba8133207e24124bac4bf232e1392485c021002a04cc81f890a92070c2447a815502b2256429586e5091201bc03489df0aa210244e683a30bbe462c27448f58612034c1d280c50442256429586e5091201bc03488f51206057c2a8840913620e8ca7b872f097e5214272490381d6035c069806f00da01ac7c08f831ef63dcc2e7827d08c2189c3c089091206099a484c01100064cd247ac6e5061203ac06983a5018a08844ac80d700de01b403588f51f023e0c7bd8f730b9e09f423086270f0209ac481c2c7058a3e143b98f7691eb01b40358021002a057c2a881331de23b9413e89028613034c1d280c50442256406b80d500da01ac0348021002a0c247028e031be637bc2e485510266240c6ea827b295637c42c0921d03950c2606983a5018a08844ac852b0dca1224037806d00d225d40a189b513be53dc2a884091c7238847078e17074623d43138307061227544848e1292eb034c1d280c50442035c03489751c3e23d42e780691c4201bc70b806d1c1e189c06a80c512be53d417a4975874a25d247ec7310ea123762c692e291b3180c30c448b80d601a487a43a592b2154479590eb11b21b944ac874d0a9619e433b83f72a1a27cc50095150922122c47e89f9131223744c5825d04b201ac034805f1bee39140a0813d075a0e948e6498980d601a40a18df691fb01ac03494ef1bed23663728f2b21d6256432b852b00be03ac90986772a1a)))) (q (q (ReplayFast.packedGroup 6 0x204c1bd556784be559ab96c25f0c595cae8c184852b315ca623e85c8a4b3126c92c526d80de49b2a1dc58b030a50eab49d69317315c9e39893e2ad270cfc5935479862a51e281ac4c70b225a4c9164f5fa06a3d7ab92c3a7245257ec30f50359f9a054c81a57238a46149424085cca71b4e344305721838a071cb8fc05102655c7616d94c4ae37032c2e75109a2121d12409c79110254d563909354ae331a842c79640ae2f4c942e4877aae2b045c0a75713a9d61772b88c7370eed5c3e06d84baa1371a8484d565facbe43ea1d0c4d307a60e82485d43f12161422b86c53f2e1558f643888d12c795c2e24695618cd65582b84c01b005a04cab83c85f109248a2b1ec7270b2e58f2b82c5972bc95c0e43b88aaae03163c1a39598adff5b94b7ec05503915bee263859122d95be6abd8c1aa7330cd49cc8330adef0d1cad856f5910e2282b79c6a10ee95bb639d96ec8eff1dfc40c83b0ade30f64b1356ef8b1e1de2b76c3d90ca15bae2c7962b8e725a8a2b0c55b2c561582b74c83910955b9e39191a3245145768ae8744adcb07140e480f1015d50ae260942aadc716ec9b9553b8e5254eab70cb1f067e2e42b6fc47d0b9d5b76045801f2d815b6eb5c832eadb31c74b6bc7230e3e313a9bad22d0b224dd2b6ac47d08fe5902b2dd65b163958ae0b6962aada71c8c3908b68ada32c8419f8b92ad9f5b345ee859117a15b362cb859517895b2e545833f14e95b2629f8537178d5b1e595833f17395b16b56833103ce0712b61c2cb01e60bc2b60c33106660234b5c4b598a6a2d62b15c58f2c555afe045808d06655af606180cd04424902b5dc0cb0b915ae617f830100654c460459310ad6f1d14391872118195ad611081c6ad67037406582f0ac5758acb5156b186ca0e12b57c3652b3d5ab60e281c901e20882b55c2d70eed5aa62e496a7890a1ddab52c6850e295a8e1b287788ff713242c587faad4316449ba90faad3f13243fd44eb8e1613ac3a7569da7da4852b4dc4c90a8a13cab4cc16d0ac158662639618ad2f165c2ee56958b2e467ab49c85f10aa45b2affc4c92bfd597e42a885eab47568cb2f56138b2a584ab48c34f241557fe2a295feace359c45cf568f81e602aab46c59d0b2a342ab45d65716515a26597834314795a1e102920cad0b1a6c98a4d058b3a3412b41c711065d3b067608a3aad03091454f55e78e761c52a35d5e72335220ea358882acff12fc681563fac6658fa8cec58d233959f60dc82baac3b58743a0567b90d620a2b3ccb9b067e2ca2b3bd1d70ca958f63b2963d0bb959beb378b96aceb0e9c9c3567384ae1942b38c33f165959be19f8b24acdb2e54b35c33f164559a6597833f17413cb633c912e9e2f3c5c79686291e41599e07880aaaccb1c04381864aac171614b055663963e0d0c51654e581f25392b30c14b0a51597e1b2956e89d313a4441565d86862892b2dc33f171d59662cb8764acaf0d0c51b5655868628d2b29c18b06da15ccb28c70b0ef1481e301871f240d593e38f8b70ac9b0914547456f8ade1c52b25c0fd05da036410c5649895a17eab23c143109e1f140b356458e760f6428f5643895219d4378518d89524632b20c7310ee958fe50e833f145158f6244963b8d421bc269bc71f1a6d58e63509606873f0e741cf56378a5e14e4682563589661bc2b19c34106862c6ab18c0530159527e29c83a70cb6574ca4f562f88e617da426c0f5015913a642684e8ac5b28ac1a08b8ea92b5254270562b8e1a335a69bc65b0e85344669b852d1a2158a61d39156ac4f1cec3255625880a013c20656238b020614adf8572aadf55bc3bc5621898212fc67e561f865e07b40c84445888a1d7ab0ec8bb10ba43eab0dc73b0ca958662ce855aac2f07fc525561581b60dd28adc5df22b61d02b09c59719f94d3e38e934eac23043409654b5842a52d29bac85d26e9583e5c18339172d58365c083391729582e25685f6ac130c7c6c256078e520d3c3b35605805e0074099560389121b62b00c585257957fe39a851eabfb139cafdc84d110557e639b8654a6a71c7429c93532bb957de51b8341173557d632f95e52b6756cc46955f38e1e1c2428f55f183d6044c0c855a386ca568aaf7c6650db557b651d8341173d57ae45d8742abd322ec3a355e7868e05b419855e58e4a1a8c3b255e38e6a152c28f55e182020bd2aefc34117295776260948cabb700cc18095d989aa1c52aebc59d1a0d575619883471f09574e9c388baaba30d0451955cf82464692ae6c01d04a53fae1ec8feaab9714e427455c983da082c0e355c796fa0ce45c855c581b20882ae1d15b0e8d57064668744ab7f1c143af55bd909a230ca4b55bb894e154c2fb55b980b6116aadbca3906822e72adaca3d06822e827a6cf3f1e9a1d8c7a455b3917a4852ad8c6a3281156be0f180deab5b28cc1a08b96a36f189c8db55ab85960bd2ad4c8bb0e81569e1a08a34ab4b28b41a08b90ab430ff4ad055a38d0e1deaad0c3e50c9d567e18d8384ab3b0f9c32a867aab372e2419e8a38ab331cc43bc421f83c6087aacbc4ab2b2b0ef422d559397060cf45195591945a0cf45be558f9e223d842ec8f62ab1b1c743918b76ab172e1419e8a34ab0b5614ac4c3410672289aac3c3171b495616514833d16f1560e4738341126952d62c394b4a9bb00e4a6e51a18e52) (q (ReplayFast.packedGroup 6 0x1cd44b4813b0e6a1ce44aa896f125614fc890854324e6163cbb5413b8e6a1c6c4aa806b00d2008400a813b24e6163c4b489410a7204ccbbd81f702d714e4906413b8e6a25a4287852b0e721cec39a871b0e1a255406a80d300da24ac4a0896f12be1d1445d88c3108e1f0c43b813b02d60ddc497835311ee0c6c9d8416ba6e625342ca976c8277008400a813312aa250446d80d3018a01b410d94ab11ce138cae5919f03fe130c2cc85e302ce05ac782803b01d6098c130813ab063008400a813501a6031410d982f8636122ac16c2412af926162a18984b0571994af793eba7d61d0ac14c15502a63882124c039283209220b4c0eb01da05a2c13c54b24e550a6a148740b04b4d7c14c9682b04719acb4e535f8d324d7ac10c2270f0e288aaddc5852b754cf60ec933cb0371cd4c0d57e98d2a5fa2993c0a9264d5df62c2977caf431604bd0548f8d2e523a999c0e526655fb62bd97ecaf731604bdc53978afa4e5aa94c10b2afd510e03195288277018c09d435d85920d7222ac1552885114e22a875d08a5607e02183870c2e137c1d951ef8c5247bca6f581d85ca0b7c06f54978af6525ac0dc5490e9d60662a685f8b02f20941e446d18e6e1b443bb58158d421b62c09c5b70bf560463bb82d72d560ccc08c8190a6cf1b049b3580fb0161ddc3bc8385301b0b44a00580b86d20d9c06f580986ce47a2a4bc5ab0bf523364669496b00f16548c74e4b9f66392c0aa8f46b00b1a3488c8654ad6b022c04496b488b302240478458b007022c0478576b003027c22b56dd819a033c1ba96dc81df03bc05757fd8b025ff2bffc215265d5ff64d285770b7207bc06f4ac3ad722b0abfdc4cb099e46c2561c58b158600cab46c0c92b89348e0f191b09a07072c0e3810d27b532beb468d031a4531fe63f8caeaff3079c0e157f7a0d209e472157f580660604b605707ae0e5772bf9c53f19695fc635d868cafdf0ce458c57ed8b4e4e82a80d0531db60a9484e4b5996b22d72873d0e71c2254046f057eb83de070abf4c6b50d19576639d95d8afcf022c0468334ad6b030c06696b4a127023c84957e583ea0cc2419c8330aea5f8e23b85ceaf73060cbdc57e1a37a15d2bedc0dd2fb55f7e16582d10d195f7616582a0a39303648e457db81960bb2960c04125815f660f691b0a68700b49a15093872200ca830c33b165d39a68308e6904f2424abbdd6c51e22379c0ac8eecad8b3874700815f1efd38760a981551c390e761ce842aacff031cbbd5433adbe15da63fcc7f0692314a672d0a71833433c3b190d298135dd4b3f8ce4959f05fc2b94ac382520604b624ab78e3a50cc8ca431380720c4a55acc0918312a8e55a8ac306922b3a550cab715422a8a223c055088d442626889a4a1e343cc86e876321e12ade1a78353156d318638e91088f2f1c743cb4c1998c20d4c60c4d038b2e340abebd073209e09e472557d5862a44ba4fbc9f713e216444f350e9a1d2189c84757d3a052393c0ac8fb6afa3162c87e8033025213d2be7c58f2b655f36054946697ff0d2c1a78bfeaf970c0c1c957c980b204cabe3cb9f06722e2a604c34f06963022be2c10f02221c52be1c69925795e0e38e9782a64f163499349a58b0215c24cfc9a50b2e267abe0c25f22b130fe6208c3f0cc22aaabdfc10d038d5ef63a690b09a7b08ac3f74b039606097c69e57bb813a071abdcc4d90ae55b5e3a192152dad5ede16882f4af6b097c5b055b3ab662802bd9c69922354b861b092e0af6305f419957af8d325eb62c3875eaf570054012806900de0f0420357a985960bc2bd3c48108192a063348a80af4b149497c851eac4b1034b129134af47196c3328bf0af4306142bb579fa442101abcec0c9018e0dd2bcdc5f70bfe16d49b257938b3a5e4abccc4a712c95e5e0a18fb2af2b0b3c1ba5793898e45aabc8c5b1294551be2a3946eaf1f0c543a857898b625e2497e578d86ca4bf2bc5c5a726e55e262c3854928e217e410993e4ac9b593458f578782865e1639388570ec95e0e3938729185d5e06417883eaeff1ccc2a99518a4231c9c2ce84c724221d92bbec55328dd5dee06585d0aef30db40be83308d870dac3618776aeef16d43bd53698b0e4da43ba56af842a5ababbac4c1098e338ab55c36b2d560cbabb9c4af093a037abb8c58b09e9242e4859102aa9b14cc66e460d8e761c54306954ca8d71674a35576f8e4e050cabd885790ae14223e9c8430fa55db6260946b917622e442e910528d61572485c8bb1172230c423885110ee242abb5c8b91186441443b919b0bbe0d1cbb4c1f72b3d570638e95c0aecf05b49aa4e1f9c3e186a9a7d20b269e234abb2c5330a722d2aa41d48311715d860c2976126e55d8e10281431ee95d862de9398a6ab14cc9aa537f8a864dfabafc669153d5d76048843aac871a6cb21575b8d36116abacd21f09295d5eafd9228aeab1af4a5192df0de1205e40b87a29c3f220470f57538b861dd2ba8c65b0cd22bfaba7c2451b095d3639986730ea15d2e44287eb21ed51b6a3688a0ae930304434859eae8f5664b9585c8ae8b0c5447e574382da0712ba0c54526fd5cfe33b889cad035a04597573d8a5a58a2b9dc603115d5ce639a854b22f15cde37a855cae6b162cb4d47558a961d52b99c6670db534062ca85971a015cc6393872916d15cbea4586de9027) (ReplayFast.packedGroup 6 0x16ac2b956e98216053ab43c2db04e958be0f88150ab7b16a4b178570a4e31c7c93855518b22177a3c9d1570f2643d2aa3c45f092d1d5639a8754a69f14cc9a753618b0612cc9b05511897e14bcade84e2a9fb4c8c294489391261da2a45c58125794ede23e842a96bb1c4c386852296a32d4429d8b5ca72714fc29e8b4ca6af1a8c32f9454a5771a5c95e52518d4655549d752498db2522c30c4c7398e60d4c61e520d8c1619328efd0fd09e5446e44688d4a207135429250ddab6247dcabe509380b6424a86dc43f2725422e2dd9108a0f714b444f96e922ad40ce03596c1022600ca818c6290c4a42fa3c7c7290f1e463a7dfc3310e0e3e5e34b911a9f03078c04580ff23bd3dee03092489e2710bcaa34eef87b600c41394e5d88da4b526dfc4610a064b524fbc467071a0f1a11ec2a1047a1a2a4f7c11329ed27560ef92ba937f3a746df827d1d1d26ee35b868c91e715f4aa846e5adde177a131c263128d143e0ac8f8e84c7088c09d895500de01ac495850f0dca0c2475d912d0b1e1de44dd826313760c244aa88f30bb2050c035932d1f9d26ee06980c513a91b964aa892b0a6a050c372492fa0e60c1c85346e58a1e01ac18d8fb28a1f24ac39782230276255406a80d30a1e0c242c785910ef2050c4a686e50aa225044df836f125e27dc3ff8847275a52ac2c089bb257926fe09d80d3018a5a8c11094f92b05143e2aa852b12561cbc111813b01ae034c0a189bf12d2440c45c87fd0a1e27dc2e484cb1cba0fdc4f74e5d92d225540a191031172214409d872f0ffa27dc2c7916d0dfa3c241a388c30f8613e408f976902cd27de3bc96a3068e24bc17d830e8a1f255406b80d3018a15f42c584ed0b92253410d85910a1d27be036806b00d20c6c47b8df71f2a09f47db49e390ee27062c785de849309e412449bf92aa034c0628221241926ee19d891f8d32247a4bfc74d1f0523ce037806b1efe141c81842239256255406b80d30b9e088c4bf894712de14ac87a88b9220a23cc918897e91e701b42cb88f3241526d6305935e8dcb008400a86e492ff251c4aa896912de165c184450f80d6422c2878f1302b23bba287c15502be3e021d2c7270f1e482a111c22301ae034c2e7895500de01ac4b7850f074a251a473c1551ec5143e7df89550a1e14d428789550446279418488e7271214ec4e6450f92de088c06b80d30b9e251c4aa806f00d60e962cb95111fa605547ac4223844625ba131c50109fe175c7bd42238042005409980d701a6173c4aa822311ce0c2413189e50a1e0e92479c9f720e9143e4bf853f1cb90e9629f95c084c7088c47380d701a6173ca888955018a01ac13185351fa605649db903a84c701bc0358fb5219e140c85e422392aa035c06985cf00420054265857d0ae6088c18489472a2225a4299812d00d606bc7e981592075088e4aa8597128d04ee4aa813b04461cd429a89468447255409d853f12d104ee287813b061225a2103c70d0e1606149ab9376840711941039250827704ec28789b512aa0354069806f00da080c4b487310e661cd41ba826113c6279c1a78223214e436c83d87490c4e4372111c13b01a6031401080150aa21d2c09983a4840726ec287895509fa098c09d873714061c2c18b899312aa16444f7858f01aa034c037806d00d623cc7d6906d060e3e5c1b793770406088c80f48f380da01ac28388f31f2926ee09d850f136a25542cb8731132a034c062806b044208140a18f750e963dfa4dac955137e0c2439887351382165c4da450f827624d4287858f12aa1cfc09d870b137625bc39c89470b222534ac19377067224ba7cbc06f00d63ea428390a0937724ac4aa80d501a603143b0834f06ea088418c82052035143ea7e8955206604ecae080c501a6088439f806d0042005418c94f1091604ccb43873b0a1e08144dd85431f2e41ca287d0270a1e4092b43c9b5069e25faa7ec13b20661d8406280d304421cfc06b806b00d213f42e78319212d40cea7e90330e72251a819c71b12aa04ec81954fd92aa04ec06280d3044253f2856d0ad0c524282a7ec73f241b0c6490653b188de089c8f7520d80d624d4bb1892aa12f3ed484b8e4ca0675a1c4e04fc988221a2a7dfc53f12a93976036806b211e0c1c7e949dd82e648b2466d5a30ae114160ff8ee0827704ec4a389550a0a23344ee858f0a661c6c3a288c1117222343fe8e5d1f7e24ac39b895f0e360c4418586fb068e1dec3508fc90c59397638d873712be24ac2c785071cba14cc3a288b90ffa23044469033068e0d9449791b785f60c32819c77b0d4218bc7e4c66311ed1416466892b0276251c037806d00d63efc28281431f3514164aa813b13ba23347df892b128e14cc38d874511721ff47e486fd0a0a0c427e4c13b128e1c6c4ee89550a6624ac3a288b910a245b27dfc92b0e6e257c72ec25f11ed23364aa813b128e035c069806f00d601a42e7896f0b2e23347e48e5d29fa05641c19032919b255409d894712de165c06b80d30b9e2774299806d00d623347d08947028624aa466c06f00da3e5c4af88cd0cae193c3508796919b24ac39f88cd063627da7cbc629236d27de03583071f69277609d895512d2251c18487310b2e25ba473c95513ee165c2ca89dc91b701bc036806b1f7e3e5c3148fba84c7283c2cb89e484c325fc2cb89948277))) (q (ReplayFast.packedGroup 6 0x4a2c9448d651b1e10041f78d8b26e23622c41c11f0e2e1c646ad84df178161f6c3e89d69ab71c5c6ad831f3105356e10a97ff2516356ac41cda91b3a0fec6af58818d424d7a482c719120a2732c3fc2150bf147068e0861895cf1d6c57380deb0fb1c5c29e8123147561d638c98750a7a2ed2c3dc821103161e689389f6a0b7039c4fb843120b561de3ad87190722532c1e0856d2df961d638b8bceafe31c0c3ac97f0a9734d9c92a54478b864c22919c7590de248cc48287010e0a450c06f84830a3d4c4606d875908ee450a67cc7170a762f9267ac7010e0a07a40f2852295cf16bca5c4ae58a7e33a24ecc717063236724ebc7170e322f024e8c11f0eb61c644e849d398e634e2482c7010e0a01ac03785248d7f1afc48287170e3261d467149058e2e14f45e746bf8a56241429e86bf0e2e2a7235fc52b0cae1c5c4eb865d0cd227649de87010e060f6432587050a3e121429281f30d7e61e44e949d98e2e2fca4ebc71717da14ac29e890493a701ac08f875b0e32037c4e8d311288d241632b87030e021c5c38c8705120a275c4e98cf113a2198c3358ced30ee61ec67749d78cae1c0c38087170e321c1432e86690cce33d44eb89d930fa33e2482c6570e061c0438b87190e0a2414570890715ce199432d8ae515c661f61ec987b8a4a192c28f81f3090a1afc06f9879896e03e420658778e320f6467658758e3233743348adab0071d6c38280d130061722c39c3d92c3561c634c986f8c161a32c36c58925755cb6396972cb0d71a5435b95790de161a683b8fb7060e42aac33c1e324c5619630586c50d195ef60fa85c8a61f1c6498750dfaf7a437ac31d3872b51618632a985fa3564762c2ec6c50c95616e01891d6b0b303dc10d580d890a6032b97d72f0c3d55de2119576b09b1ce42e28778a85f0d4c3918663236e50bc90a57e9890a11f499857e583de5f92bd4c7370d8a1932b9bc4d1073946de12f91b68413176410456e78a1a53124bac71912e955e6b2092df2305540e2ca8a00a2bf1c842c8915e90af1c9c42b8768a9a712fc393920b0b2e14b442b54738af6161c0c851df8b16477aa05c389082a534c1d840ef809203ba9f5c5392dcd4e7e02c84f28adf15bc19a52f98e465132913c69905320ccc1978711023253dc34851fd8c165fa2088c10d022215ca27cc58b09f13f9632c86a30e4a45827b3c6b526613a860d281991d413c36850862720d13c2e1c38c5f8c4e0b148fe4c159956317c1a98c149dfb11bcabc46458706191277dc0e300f13bde0e980ed0f713a9e2ca910510b65cdc3b24ea5b0161de271fc58909f537d62a7874e9be337c40cf81991d7137c675381a51fc9352e6a58e809a8f351c73b4ded9d0e3c040cd8f109aa33bec0cd8f0a9a973c340cd8efc9a8f3bdc0cd8f04962739fc73b8e81161f11bc113838723dd1e7e3f6879f16122c4c32c8b0e961b09145f64b05a7d61b7a3f6c7ed161a2c1c32f8b049a8b2dbc1228b16961b196c3328b0c91c30d4c75247ed8cc619a43358d448f3f1e7c6a586611a8d1e7e32e86671aa1110ea3980de817761347b384ef25f2238c1be80e5309a3d9c27792f90b0606a405d81f70e321d7c2fc8091038e110c3f6850f007e17fca25805906f2174c97483b907e61e7c47082a3012a1ea43e8820903a607446fc48e182022384178479f82b21e7a470c0d505a20b2cbe886130d251fb615b824e817761347b384ef25f206a41bc85d311c20a8c05d88b30a1d02ee072803f012a1e8c3d487ed0fa208240e680bb03a6073c0e88ded021a4e7c19092271be205947d3832d1f7937c66fc940b1be92386c268f6709de4be44708df10a1d238ea81816502b23eca470c58303ee3d9c27785ff07e6174c1bc80e5309a06a47b384ef03ee160c2ff85f925f200fc47082a5020249ec471815902b65ea471f48e38f3e5ea46fa479f86f205947ea8fb304fe0df403c8fbd0f3e074cc2c48e181ca2384471809525be1ea43e8820903a607446fc81651f7937c67b38059268604b2287cdf102ca143ac2cc7d1041137c6716815b1be16066016812ca627160c98954238d920a6c34652f98b063d9c27781f70bf2042c97c4f67b09a07dc2c1942302c215342ff85f91ece5dea221c44308fa15b4a65549b83da0cb43dd542383ee160ca11949aa8bb11f4a655423b09a07dca118583303205642f58f6702ca3bb2a11c1f728ba17ac7b39422a8bb160cc0c54239bce37560ad8dd49ecf51742c185eb03e613d4267814c9eb73d9c2838f5a9edb155c0c84e0ba846459a6f6cded1c1605647b654cda99a1d7ac2bc2c510f137b60b2815b1bd961560f7818eb0a707cc0a84ea3810a020c75157cb806200bcbe5585182a639eac26c1f70b066132c27d06d060e4282c26c3f507f217fac25c81f0f59612634c939cb08f299c1028a4cb08b03dc0f28220a24707cc89142d3846a0b4c8eb58438216486c0a55841aa6e09d408b80d9029560fe399873504ea03640a8583d859a0bd2c1dc1e5038960e60258132b06f03dc110534788f60e5c1ed466f8c4a53843f188910cdd002e9a383c9001600448f24a6b8d4656c433088a69493165c10281ff149129465358ca503fe2942535c20503fa29aac1ac2d124ae17cab3dd67b0d5d60ce23884650bb95dae23886b2aed3018c0328310aec7108c9a056ef8af6) (q (ReplayFast.packedGroup 6 0x147438a4f5d943a048c58f4acf8b022b3a7a9c58d08a138e671c8e4494a74fbc7a94a2394463d742198e84944710d42178e82893f03ac9579546826b0b9c09a98b714a61d6c38b82e70d3a0c5c6c0849f2b0e0fe420194e525120ffc94596091b262764c5a8d911b46116c30b827b086a2b5224fc2e70e2e0c5c5298d81236635dc24f8d7100d21afc28185011b3e369c0f484811445127e24f932a94a704d424f871905ce62dcc1c8a52a55b0e1c9e64a5385ce1c5c18b8d71026a62dc24f869d02a635dc52981612b0d294e0fb875b24764ab41ff928b07f263044ec8da70bf6359c6d181cb08b6069421a85d914a54cae38c98389b33118499541358e2e0b9c18f81348fe316d498441358fe20abc24f871905d20b841738d99026a63044568d9701120184035928f03ca1174a678219029a12940cb81b12972368c6bd837501d6041cc634135837604d26ccc7f1093e1c641738d812e3e057cc6047f19b3203ac34e87f100721c5c17482e705460c7c6c99427012a1e9c3ce807904fe09e46d48d91286319d4c5c54278e2e0c7c38c8197316204c4c6081a502aa36040f28d769b331fc401c87170e320b9c151831f1b26368c07186ef1b5209fc77d879b0f4a02540cb8131318263140b18da4915b05546bb47f1b17a0b9c3f88d9280b7016c1e047f18fe262f4c5f82ad28624bbca13849f05d20b8417382a30daa632c456843513b122b607587170e3222b43d6831f27b63662c65c0eb0e2e1c6402d83c1085a22b43d6831f2f923666c60884302aa125c6bb845d251d1fc6c5e82e70fe2364e38b98ca8fe362fc01b82ad0e061a7415191fd0d1a508437386e91b2636d46cc822b057e09f414687f11df504d60288134b19b20fc4178414b1970c5c6b358bf85ce5822c5ec2e7056a582638b9608a84f0b9cc5e9426aa8f10bcaa358bd893e0b9c38b96090e32057c9ed98c0a84f1c5c18f8d80a5f70b1c13e87ae94470ba434e926524ce0224a13449f8e2e0b9c18f98bf317a0064010802705d2288c93292fb01d603a40718da31b02359c24f81bb01594bee010802714464994c5f810b1aee62f4ab28d8500720ba417382a325f663260ac8d80a5f7117438c86d502624c5c11081971ace174c25280951b464bec3d64a23b17a55946c28039317e042c6bb8021004e00b438c82e10546036c0ac81311b02065ca0381bb1b36359c8eb80e3012a36443d38279060e47ec51158bfb17a0b9c38b831f318262fc6d298c51b4603ac03081030042009c3ad870105d20b840aa815f1aee3604089928f03ca35ec22e94cf043217b40cb936903920abc6cb8375318f473c6cd58c585ce1c5c18f815502be35dc6c098c383ca47e2ac3c7172b0d630638b831f1ae162fec5e82e7317d09261c68248b17f1c5c18f81631ae162f600c82e905ce44d4c5b58bba43e125ac5cc27728420aeac5bc717063e357ac5ac71731670c5c6d4543180620074a1858b18e3204c410c831f1b02057c6b858af8b2230eac56c733241b1ad490658ab9c46414c83b82791c9d388ec55827d04f6388ac55d03d04fe38c2c54d56905a647f2c53c33503da0cba816c123147938be27091050dea1d92649c27b04fa38ba600cc011ffa09f47064c719f0640b480b4c0184fe09ec7074a1586960d3c6004a13942a08140ff8a12942b2b240fe8a14986331c461883491925629634a97de888311042b1945cb0d71a5475d8eb70d6e61acb2086f10b1e17ac18455e78992579ac51c0cf01860bd2c50c08f011a4b1ac4fc48d0bc5627625f852f09c5007e00f989d003e02344ae865b23fa258a6f6ceaf1bd962764b3866b11f5626e04697e72d7e0d9438891fd28c95f86bf38922803f007c4b6556389521a6c378491981a20334047808b2fc1007e48c80d10056195c00f889d07b5007e00f802b002e022c32b956328ee51141be96c0aac7195c399978ea9a31a6496d5481811e0234a6852dd8e1a1c443254f3fa5ba1a3a4fdc1551e7d24664fd8918a8af515c77a4a099d623f740cf8f02940b055479849fb940a27ec18a4a058cae52043a849fba90e007c06680d10186033c32b8443011a022cb5f83652a921c44ab194649233246404689fb0cba199c50291fd1411380e0cf8eb29a97380c6a555638e1a558a448c8910fc5626673a86171cfd625e2e7857b0aed62563e687e10831519606880cf011e0234a325893899215042924ef790563bda6b2d6bf1ac962461a78e42a4df22dc93794c2b0bb1cdc305985cb11f0f04204588d89a215e2c45c69d257925fe7bf897f1ee9615601784d7268261542b85889855e0b3c19a81ed01bd621e34f82df303a5dcc20d913eb10b0a64c41c2bb30fb03cc05658758b7649f2b26c75d0de1356e6ad8bc09b17151c2d385f69b0f10743454d6585ce248a6adc3a7176133e6169987299eb1c1c014808d002e0224bf3943112452b9e92f864c93af362c5dd49d1952a2f7c1228b24920b0ad412746bf8e2e058435f831b1b011afe29586bf13ae14f4482853f02c605844e8811f0e3233e407b8d651b0e356ca56987519ea2b9c10c80dd303a1c64b264d8b848a2c7a6add28b0e2e08546ad831f1b52359c20083ef1b13368c9b88d9e9b0f1c645dc4d6581ee35946c34cf982c61c5c18d8d5e93af058c0b0987d310633e44eb4d87a26a4a240278d869acb) (ReplayFast.packedGroup 6 0x475c73b41fb9d0e1ac46de866f1ce6056c73781eb1ce2020c0e180c7226a013473a804f039a0b1411390eb1d16626413d882d23ca07ec50b482d8d6236f40638e87226a013473a866f1ce6056c73781eb1ce20b148758e8b04f6019404181c3003a163c0e680db01a6033431086271d020fa41ed8e850bfa1474076912514261b5475285f28baf031c0f58e7103e63a240f28e7303e239f416490eb1d161d8c23881651b7a175c0e680db01b244d400d801d009e39fc8d58e8107d23a1436b882d0c4218941388e76a35713fc72e85a310d2209a875c1651b7a0fec73f83ef08023a0474280ed2a550d761ae86b19d0e4fa40b281e51ce50d761ae86b11ce50d761ae8e8b01b2358c0ac8e6f21d639dc13a990723ae18fc28691aaa1d7589c1ae8e8b02b239bc1f58e8101d2073403081f11cfa0b240f58e7101061ecc41290eb07ee632c1e450eb8c526442358d62706ba3a2c06c81e503c607a40f38e6f1ce23a2473e86b11cf639dcc8980eb21d63a12c89c8c70a0e64461f58e8086bb644473981e506ba4fa2c88c16506ba3a1ab13c47122523a240f993e886bb44a432b86a101b20d7473b86b11cde475c13a99070472144cb13512988de119474083e51d090d76312827d058e07341ae8e6f03ca39cc074800086bb0b1c0ac8e7303d2079c7448e7d060e09ac3ef87e3101a203c1ae46b182b239cc0f48e8908e239ec09c93e900c61ac40758e85322244a444b882532120f9474059098a0e0f32358c1e71cfa0b240f48e890ec611c40f18e710106073406c87b9101e644cc8486b0a67b4cf473c591381b21b54895512983ce39f416481e91d121d8c23880c701b2644435886d52251644606c9908b21f031c31d92eb25a309dc968459b855a0bc224cc2c704fa1174240847508f61ac47448e851d0603acc58859b0931643624183dab21711f474459098c4209d2c83d1d7005a053aa4ccf1304fe4f3e8dc8e74a51f03f4947531988be0e2420a527987de3a2a6dfc047070e11840338841104a36fc96a83c91cde13f427f86211d1209dc0f98e79010a08a43c28103029937fe1c683c88cdf5394145ce7724f23a2c07b828b1d1a4a1c89a8e75009e09ecc4c866f0dae2c4c336c3e91d090a2e93c8e8b05160ffc74283ed0cda3a02145ce771d0e01a493c8e8b003e603474482d101ee46cc7378501319e0bd48bd86e905463a143368e81090637fca0398df1cf239f40f1822b060e0a2c738527987de3a0493c8e8d247239ea6ffc48301ee01a4046949905ae39f406f928f058a07a40f18e6f1d120c1c9e793190f8246fc6ff822704ca09ec73d92391d154c6698c990587da3a1a6ffd2891ce900360ee8063060e001c3d991dd23f600341364007800e00246ff5903857a0b341678e771cfa08ac18394c184da1efca60590182b239bac7fc1591b7963f607c98fb9b7a03f4c7cc1591ce563de1be925ab1eb05640a58e6eb1e713f428398d2a653077c0ed81d51cde39c49948e72a24b118c89246f79d0a1bdc07d83e51ce636f4c78c1651d0d63be2328e84b1db07d43b9868731d7625c2e858e981ee639e73998e587da056c74358e3811e007c7418e8b08023a141f792d71d01638631086270da61b9c74558df80d203e406f532fa65e27bac6ec08505821ecac63c45f08c611947418e891d1a023cc06526b857e49ac73c52d7b18e3a241fd93ef1cfe03e4076845f080644d4743801925ae210441289f71b7e13f473798db83e60532c63c3fb27de03b422f85d9092a210441298c713ed636611a822d25a1635e1be8e7ab1a705347375279a36639bc1fd8e7f08de49e496a8829237e03dc94391351cea006cc6982cd04e219d4c6ad12b1cf5634e6b18e77058e18a4113826d1cf60c1c1c18e7d059e63460f3953eb19f0e0c73d58cb870e39fa93cc4fd319639bc0f29278b197140cc5f58c789fe62fe2018e869e2703ac03c466d9cf662fc74383f91cfe4a1c73a80470cda01a400f980d1d120b441c3846100ce358c1c1953f03c607947388e6f0106042428383c71046206c3c18f1304526316741888f8d0e39e2336d8bf1d0e0fe473f83871d1a188c9e686d710524a1c44798990cda1cfc91a8e7ab17f195c1e184890a5610140279136b17b100c74547f785860a343fb86aeb1730e341c48e8107c639faa9cc0650f7247943f08011083140fe042903ea5f707a474452cfa5f639e49678fe6a5f712040fa806927a603dc73981d12a7124ce1f48e808003189497d8001001224cac58c08708be1ebaa9cce6f0a324f22a5ccd630ebd4b8ea138e7a80e711bc314822b010a0b1c03291ef0792208c4128073284e1eca039c0e900e639cc97181032521509e9918e71039a073c0ec81511ce639f49f2c0fd27c93bde77b8e8b265709ec9438e749def0fbc74083fb1cfe021416380650c5211bc1c391b31ce654e473e840107923bdc742482d859211943b181e10baa1ac444c882d10d220f42d084930aae10b42158a228c6f007c36b8e85059e22c2318c6370c6132a629e853f19cd313e19d833f16f1305660a8c7d0692313a62ecc4b19520d2463d4c13a656304c1a98c5ca6570d3c1a58c02a41f30541a7834b180931fe8128e1102ba3dd255acab518fd316e87f8c4a982330441a98c5a9dc305740b181651dc10a2e145920f29812d469c98b50a55f))))) (q (q (q (ReplayFast.packedGroup 6 0x3a2c73b840328423a1c73a91ab1b7e1a8c467428f8bb207540fb858f1d020e1c230822d091200041e48827104a21a442088cf0dae3a2c2018e870bfa13fc8d5859f0d521d8c2ab828f2a5639f404289e11ce239e4290832d0329231e73f8e81070e1184033808f045a000423e88c71d1a24cc7398f7b00d203e4c6f925f24ce0b3c73b8e791cfa18a40e9981731b93dee4998e73091236f4447840692671224000866f01fa101c2f698cf0441231e23e848900020b44c6f8409080e1b9c46398d51ce5231e000847d05a2637c6de888f82b239bc416c51130a51fbe11684891d06288c22f84948d8305946de46b18906000416898df003e49e2323c2dd0cde39cc034800101f20df4c7182f506ea1b0406f463f85a248122f4c2b70bd208821e5c6a10786193c3778e7b2256500c165987085874ca423782c3010a18fc1e5862905150f2e04282c308de019c11687b9105600041e5463f80ce08b43dc882b000218841e5d909079a39bc1aac4fd02a10a3e11680670cde0fec7398e7f03aa47b20bac2cd05e20a8c350863508c20f0c6b1847d03f63a0c9298823105247cc417886b079618fc3238e79058656048a986b3051e0c841aa81751cfa39c4a6398608c8f0b34151847d1d06494c41191f307960ac4bf443cb84ee09c41aece79044a0a36161828c83f718840fd828baad239da0fdc1fb1b7a1884230822d00ce00043148e8d090a0b449628e7d0516499c06f8e79011608ac3f78e70851701ac7378e7b247263e20fdc0010cde39ccc7192d71d0611f492f98df1cee0b443148e8c80fb000415e98de802346fca5d400180223a1400084631d1201f43238dbc80fb0f2c740990500223a1400084631d1207cc73781e902b639ca000c28b1ce600046de81fb1cfa07c403e8e6e83f700046de828b1ce60f2c740807d1cde0fb474381f303f63a2203ec3cb31ca3a02000c28b1ce600040418e7103d66402000c0111d0a08b4000807d1cee07341ae8e8b04fa20b43d7435d87963a041f586b085170044742822d000201f473b81cd0516078c0f38dbd1ce239f404182c50f5e09f473d835d1d1648e4746422d81d603b411640018c420f2c74080111d0a01f473b80011b7a19bc73983ef07c60fb47458e7f1d0e18942ed8e8d0bae0f2c74080111d0a01f473b8065039a231c9a384fd111e030443c8869107a125421685270aae16f42cf8e88911f01f44478e76918f00447428e8314460e24322d8cd09290006000807d105a39da000c6b107963a0403e8e77039a0fac1ef8e8b1cfe09f4000803b1d1a3dec2ebc085010e63121e5c0111d0a01f473b8065039a036c06c8461079639bc0f881eb03e6079473e8e711d1239cc16280830bb203b43d980c110f22094406883d118e36f489284950daa175c27f8e870c8a3a3449986210c4e1b4c745876107ee39fc01d8a231ef61a1c12f933c926753241e4827d070e3a2c1fb8e7e8c8b231c32245d780fa39dc1e58e6f03e239f416281cd03d639c404180111d0a079473980ed03e63a2403291250daa118406088690f6620942ec80db01b2175c2d148c780223a1423083cb1cde07ac7388083039a01f473b806503ca39cc07681f11cfa0b1406088690f6620940f98e8901b6036489286d5247e3a1c27f940f0baf0f34a0a87610c421b4c74641fb83f6175c74643cb80223a14230807d1cee01940e683cb1d0e231c73980ed1266141c74481f503de39f473882c501061ecc4128159249b36f491fc40307f23a2c9548e7e9267004474288c71ce603b4230807d1cee01940e6923f1cfa07b473880831266493449980111d0a231c739923f1cfa07d474485d908c203b40ac8dbd07963a1c03e8e77058e0afc7468e7907f20f3473f8825108212543438a229267231c73981591b7a0f2c743807d126639da91fc0111d0a231c739846101da05646de83cb1d0e01f473b82c5001a24ce31398bc918f0044742846100fa39dc14581e303d2079c6de8e711d1239f40758507118d0f2e0088e8508c201f473b850302b639cc14581e303ce36f47388e7d01d6231a008c07d1cee00446de923f1d164cac0088dbd0cde39cc97d8e870796056c73743cb802236f41e5923f1d1601f473b81f1250e39f473a82c5044e24cc13352fb80220ffc6de43cb8fc620ac91f8e8b002236f403e8e7707fe0fa41fa8e871d0239fc31383cb09fe140c97d8e889267189c49952fb83e639ba91fc011080236f262fc3e71d0100460088e8b07fa1ac2134c2ad247d004603e8e7731324bec0748e7303ca39bc0f48e8903ce39f4b73830704fa189c2838c5f002209a297dd89900fa39dc13e81cd25f63a04313800b105b0b144168e7c911f0afc447400184fa0b1c00058cb8c161a1c32658998c8e3a2423696e79d024bee1f286b08c8f07cc0f48646905b079c0f88647b20239ca116ce730cde36f203ec22d00fa36f2116c22d01b2358c1ae86b11d1a09d4c8386472dcd08b603e822d1d1a19161ae8dbc845b03648eb80c7003644d46de86451ce608b497d4645b1fe39ba116c22d1cea00e411a8e79010a20b40e680c71ce6079c73e8e7b0582191474280eb08c63deab13c46d321101f606c91d7018e01f2416c0c701b2475c00d822d226a36f41ae882d1d1943ae0f78778905b39d413f990f1d1507ee06380d90d6236f489a801b03f6) (q (ReplayFast.packedGroup 6 0x2d473e88cb1d0618843218af71d01232e341868711961c5257bc325004e0084000851b01be038408e8e77022639c405f84670016073c739866f299236f2413c0650106076c06091d506ee0c84a614685804e0084000851b01be038405a8e7d023a39dc03281131ce2020c08b8115017e00bc6b187610ede1dcc38a8e8903b61a0c74184690ab203043dc88690fc2169427e860b083264341c68e80864b009c010851b016a39f408e8e770d0a3a2c1928e8107de0fac6de8e87280e209a192c0270042000428d80df01c202d473e811d1cee01940898e71010602fc1928e8d0c5211bca038e73039e39ec3db837d10d65e7425cc7610d650c96013811d1cee146c3428e8b016a39f408b81151ac618c41928e7909721b9c36944b9822a045c9024325805e044c08a81170a36009c010800101be358c08e8e770d0a3a2c31884b901c202d473e80651ce2020c05f81030512232c38a8af70ee63a240ed80c123aa0c943418e8295ef0004aa448cb8ede552228dc8cb0a350c9619294c29197032c05a8e7d023a39dc0898117045a0804742847708e615e44658af71b7a03a473984a126392bde738822d1d0a11cc74184771d12156423a8e8d15ee10043274af79cee08b474284751d0218a457b48cb8dee48046de46f784fa39ec9968e8a8a374b8c22e80cb016a39f408e8e7700ca044c7388083017e1edc3dc886b0fc2146c74686f708f63a0431486af0daa635c17a46f7822639c404180bf08ba047473b80650f721f8428d80b51cfa3a0c746845d010602fc03287b90fc21ecc41286f70ab23a242408e810c5237fa37bc45d08320e341c48e811cfe0f8c1ef912b1b79146e22e8483090a11fc7408e890dee3a0a05ac11d1cee01940898e71010602fc0ec80b50402146c22e8483090a11fc3dc8e811d123a0c3f086f78ab2232a28dc0b50402044c73881d9023a39dc0418117022a02fc01380011ac61bdc31086430c623a0474586851a7a39e428d86871d123a0c23685592a7134f605f822b064e3f9c3ed8899a3e60a42342c00104fa637c6de451b8d0a1a1c36287150e76625c28d46f7804e008400080df016a08040898e71023a39dc08b8115005e12e437b8d3d1d051bde01780b50dee459c7408201022639c404180bf03b2047473b8065022a045c01380210002037c25c87b90fc20e3403280011ac610642ab851b0e2a1a1444c451b8eda146c2e846f7816a08040898e71010602fc0ec811d1cee01940178115022e009c010800101be12e43dc87e10dee47540818d631d124aa4741855929860c9c73c86850e2a10641c68e810a3a6432954ce711a7b019434388999a7a39e225ccd6309723a2423684691d023a0cc868683255d12e60008d6322ce3a042308e850972119c74144b9913212e434186b70e2a146c2e751678a32643237bc0b50402044c73881d9023a39dc0328083022e045405f8021004e00046b180c108ba037c37b8e8922ce118422f8e811d0614643219346a2cf02d40898e7103b2020c05f811d1cee019410080c1004e0084000845d01be1bdc74492831d09226636986830eda1c5237bc46308da1bdc74042018042009c00080e1045a037c23c8e84816b044c73881d9023a39dc05f81030042009c0008e8d22ce038411680df1d0a11d423b8e811d1218a43b180b511325daa05ac22d1d0a11dc74484731d06156405a91d510d205e42d081970ba608048a88e72a2cf3a340898e7103b2047473b8065010602fc8b3927901821ecc4348825255213f496b94151d014b5e27e81131ce207640108027000214642898e891d0e1d8c464940f0aae15647428e8324b2149a954c1131ce2020c05f81d9023a39dc03292790f721f843db886b30a63a2495486290c4a3a04745934707ce3a0c1f08e850ab2552c73f52a98ec602fcbb55279822a044c238846f08d63a247408e8319a64d1a8b3c00122ce1cec0a85167822e04546b184178c161c5205fc2bd005a475c05f411d805a475a05fce77057e39e41628e7d22ce0cb4017802700420064b5c9279058e3a3401680011ac61a1405f8e89082e1354aed851b0239105e3b998ed09b2174205fce77057e39e41638e8d0d0e3a0c1628e7d22ce0cb473883210002009c15e927931be36f401094071ce649ac74280bf02061564a6187cd0fc2106420b838d27de3a041ef98f0a2cf39dc0008027057a49e41628e7d0042037c15f8e79005a459c172836ea4f339dc1628e7d057a000493c8377058e3a3423f8e8309063a041c684851d120afc73c82c51cfa02fc0818321065a39c42ac9895298549e616386cb1d1949ae1638e8d000211e493552058ede5a928f6c7750e121a2a8d5d641063944ae0008e8727d2059473d8e7327ca05423f7c0610baa14ac231822d000221e441e91450fde4fa421685270aae0d54ba4423588ca12247418a230fde0e24c66422580620f6c9a3990d1d063a341128e77046a08e43494225810e1204744845d045a089403282c722563a2c36b84991b7a19bc73987e383aa449224cc625058e09f413387e31086203c24c512b87d60fbc1f08e871b7a39fc9f785d5071263348a24f7b858e141c31494c09b7f1194237846b1d0a3a04741808f1161278623282c90f6524ce73e81dd284e39ba413c1651ce509a61658268851f17640ea8e8108c20a3c31086230c52) (ReplayFast.packedGroup 6 0x47473b80b507963a0225cc4031b79105e12a811d1cee02d4740800b1cde018c05f86290c7a02d4740811d1cee18a435080071d1205ec7388021004e0004042808712c239e4741847d0ada037cb3f86892bf1095608e8e77016a3a040058e6f00c602fc16882cb1d1a39e4314808504aa52ea132c17b1ce202d474085570ada560474142018042009c00080e1045a037c23b8e84800f001c08e8e76800f002c7378007060e12e473e4007816a3a041008e8d0c52105c0058e6f03be141c05f810304ca001c8ee44b9816a3a041008e8d0c52105c2c780011cf60df48d58374882f02d4740800b1cde040c16582cf1cf239f4183851d13a908060058e6f03be02d4740850702f639c405f810300020b4410085d723ba105c1838e731cfa0e0407e836f0302086220bc2d10402002c73781df016a3a0428380bf020647740ac9851060e36f43238e7c83af48fc743417b82f63a340058e6f0042009c00082d10402105c0bd8e8d001639bc0eb8083016a3a0403180bf08ba11fc24287b91d063a24415838d0a0e0f1a0bdc4b901ba02d4740811d1cee18a40058e6f03ae040c00082cb059e39e473e822b32060c9c1838f7b09fa140c45f86431d123a1c3ed822d0f923a14a85817a897302d4740811d1cee18a40058e6f02060084013800109720384116826501be3a14183847708e639f473d8e891d060df4959926e8973002c737811d1cee190c73d83071cfa02d4740846f03ae02fc04180630f6e21ac314800106fa12e41ba4685a4a63a0a321c0b51d0211bc0058e6f03ae02fc04180630f7220ac3db91bf023a39dc31483ca8c7b1edc3dc91bf10560f2e965826c84cb02d4740800b1cde040c01080270002038411680df1d0a11dc2398e89229e3a0a05ac265001639bc09f800b1cde099408e8e771cf60c1c73e83cb1b7a18f405a862100c602fc01780190042009c0008d63059e22c41be8e8506ea0dbc11687610e6e5ae4321827d1d1618cc31c87151d1a046c73880830f6e21ac3594643804e002c7378265060e39f405f80b50c4218f41e58dbd059e000473d837d11623a14116903f1cf24f1c73880830f5d18f6321863d1cf9190e132800b1cde00b4183826f1ced18f631e8dbd08ba002c7378021004e0004c7480df05ba3a341f498ee8c7b1174132800b1cde0084013802d00024fa40ac91291ce63a343248e77060e39f416e80fd01bd146e0058e6f0042009c00092df020239f492f83071ced0f2e005851b1cdd02d60058e6f016a146c6de40b584ca002c73781591cf639cc05a8e77060e4a7473e4265801639bc03180bf02060f2c22e848108f611d42418e891d063a1474681df010e08b43dc91dd1086140474383df07d639fc74586d72a8d000e03c800304c90f2e0058e6f0042146c6de93e902b20f947398e85318e0f2a28dc66f31cd0f2e0058e6f00c602fc081802f0a360b3416782cb1cee39f473c81dd010a0f2c3d9822d1d0a0f941f493e91b7914763df94ba8a37002c7378021004e000420bc0df31be63ea08ec2cd02390f2e3de91fb028e4ac4a5d40b5805a09ca005c00b016a0b447464325844239ca05ac0b50016044c7388083022e045405f8d6305960b3473c8e77064a1f6c20b86211fce3bdc6de827d1d160f2c8a68e80879739dc032846f0f6208b40748e85079639ca20bc3250fb6002c1668e7700ca044c73882cb1cf208ac05a8083017e49e43d884171d02537c77b80771b79105e00582cd1cee019405a81131ce2020c05f832524f21ec41168e85059e39f41658e79064e045419b86a101ba00bc1ed8cd326920f9c7448e8b0ec6189463e4325822639c400582cf1cfa0b2c73c8327059a39dc11580bf113102d600580dd022639c40108027039e076473994071cf9002e013851b00164a3c739400b8c863a340008dbf022639c40e7800b0c863a3401380210002146c06f80e1023a39dc0328083017e1edc43580b50d65002e0058e81082e3a0c3218e8d023a39dc0898e710106045405f86210c4a4d1c745851319a60f841f383ef1d0e3a2473f8e850fde36f205ac1131ce2073c04180bf004e0084000851b01be038408e8e7700ca1ee4421800b1d02105c74186431d1a045405a86210c4a1a8c9a38e8b19a60f9c74488cf1d0902d608e8e7700ca044c7388083017e009c01080010a36037c07087b710d6002c74084171d06190c7468325016a39f408b8115005e358c81f8e790d121abc38a86370a3a3a2c31e83da8017190c7468325004e0084000851b01be038408e8e77022639c405f862908de002a20bc6431d1a0c9401380210002146c06f80e1023a39dc0898e71017e11ac20b8e810c52002e3428e73039e002a342c0e10cde3bf46de44178d0a146c08b8115005e358c41383db0e6e105a413c6850ec2190c746846b004e0084000851b01be038408e8e7700ca044c7388083022a02fc27e8cd31d12076c2ac80c110d21692342c6431d1a11ac01380210002146c06f80e1016a39f408e8e7700ca044c7388083022a02fc08186851d02209c66983771d120c840ed91d12985209e3218e8d08d6104401380210002146c06f80e1016a39f408e8e77022639c408b80bf0206209cc758e888d0b190c746811d1cee18a457b46438d0a146c32186d3000202d473e8027004245c41ba46439ac600040898115022e))) (q (ReplayFast.packedGroup 6 0x9f44888e7b0022002c037806d0cae193c06a800131ee0df41ba94a305e9002e03e8dbd00da39dc13e806f1d0201ac0058003000239f416293e929921184c7a8e7b1d0a39cc1c191f8802301f46de801104fa09fc9e78e768023051c746807d1b7a00040bd80111ced05ee100801f00fa36f4001800124be0f5c74091b91cea05ec12a420184020a2a12ac07d1b7a00e422e800300024cdc03c8e830f3211f44108e8931e60f32100c1471d1a01f46de800100230b1c10092671cf200447f391d30f320954740846f2991095603e8dbd00f200ec0068e7f07be4fa2100c2c7003e01f46de800101ba117410094c91d0222c4240847b1d0a3a2474186d7316212640ed81e1045639c473e8e79065a4ff41138e74840301f4008417b8296002a0a3c01f00fa36f4000800705a23a1406f822d08ba120c23f84851d023a0c7449253010e20940bd8201266e00e473a94211cee1b2c0a3420180fa36f413e827f1cee508473a417b8002007c0038e8500fa36f423f8e8309063a04929882b0f42209404384851d12117411682d10d9e051c73b949900fa36f401c93ce828f01f46de80030002504c73e98f506ea046e1c08e7280fb046c31080f900f9046e07c811b1d02051c745817b1cee189c03ec11b1d0201f474681471d16007c3378e7300d2000400382d1023a3a1406f8e83045a1184242838d1d120f242ec8825108212549f781d7809e44d20bdc07d2d0e3a3208dc07d0d623a3203ec0f9028e3a2c03e86231d020fa474286251cee007c3378e7300020f8c1f68e7f1d0e176c11a847b24bd01f60a38e8b02f601f474283f5023639dc0eb8e7504f62c4a0ebc07d1d0a05ec740846f028e3a2c1fa8e7f070e0f2441491bf023639dc163820101f6007c034800103ae39e47f38ef71cf639bc1838e7d059e0df406f84a3235d080607d81471d1601a4000826b297609ec73c8e7503af499c16582ad09460bc208dd56902f6051c350864f23721a840a3817b0c9e0b4c0a38e8b00fa3a141fa8e7502f63a042378e7f070e0f2441191f301f6007c0008e790452497c16684a305e20a8c146407d80fa3a1c0bd8e81028e3a2c36b822d0cde39cc1fc8e7f02320a3c4128e891082231c0eb407d840225840bd8e81028e3a2c36b822d08de019c00f866f1ce636644208843104a0f241e6838d09fa13fc2818e831d1239bc08d847d00fa1ee2100c17b1d02051c74580f90dae08b423786a1003e19bc73980010c9e497c1008e7f07f23a1c6cc8841104a0f241e6838d09fe087ec858e82840305ec74086a1028e193c745801f000203e492f86d7045a19bc7398119051e2094744884108fa075eaa38e8282f705ec1eb817b028e3a2c23a8e850dae19bc73984811d1217640eb8d3b07da17f20ebc6a102f6051c23a8e850cde39cc2408e890bb2075cb1d875d0d3a072c5ad834314cd075eb2685fa82f705ec0a38e8b003e01f43378e7300d2000407c926731be497c73c82cf1cee02141158ef71cfa019473781d307d20c1c742826d045a47ec4f0417b828e3a2c00f800102f639dc07c925e82f705ec744866f1ce6075423881471d16007c03e8069000203e49338e79207e08b4336417b828e3a2c00f807d0cde39cc000817b017a074c0e78e7d1ce218dc967417b828e3a2c00f807d00d2000407c926731be39e41678e7d02f60c1c0068e6e82f73f9c3ef880d0fb620bc001800103ae0804405817b06bd08067f387db23e608ac1a5829083af000c00087dd06b605ee73883212362155c2b68e8308d662e420c41478cde39cc0068e6f02b662fa08ec47f05a2637a08dce73000207540e78e891ce211f4997856d0b91046623092a6817f39e40e998dc816b0b6c31d94a681673a2c73d92391ce60ff474384010d8101d6c678e72802336f4005800d800600040a5400b81d239cc1168e85000239ec1c191f927d1001e080863e8007358c01780b51d0205ec73881190236000c22e846f08da119c2308e8d1d123a0c742856d08561a0c38a876d094e5512001c0031d1a001c7448021004e002cc068e72801700440018e8d0bae001c7448201023a39dc05a8e81001639bc03180bf03a205643d98dbd02b620940eb4003801639bc00c80031ce605646688dbc800700440038e890006002c737811d1cee080405f80b51d0218a40068e7d070203f417a94150daa59ea008c003023a39dc05a8e81001639bc05f801100ea3a34314800d059e39f2008c0dd0006047473b80071d1202d4740800b1cde040c059822d1d0a146c16882cb028e3a3473c87c10c52004203ac003023a39dc0058e6f017e040c16e82d71cfa39e40ee830724e9000e08e8e77000e3a2405a8e81001639bc00084fd0a063a1c001822d04023a1406e85eb0a360b4416585c91d1a39e431494bb0ca60992001c0b51d02002c73785031d0e13f40038e8902f639c40108027000607440ee8e731cfa17b403a94010702533a03ac5ed01920374a0e913b06ce060c10f4003801639bc0a180031cfa02d474084fd023a39dc0038e8904aa105c74685d7090a1dccc7083ca800702d4740800b1cde140c74384fd023a39dc03180bf060e105c74685d70f661ec4412879d23f60f2c31383c51d1601d400184b880eb047473b80b51d02002c7378063020609643c1807524990f2e0058e6f017e018c3d991fb104a) (q (ReplayFast.packedGroup 6 0x3a2c00180011cee1904ab4400180e63a14001806f000202d4008846508be3a3474182d1011e037a008c0b51cf6000c037800b1d1600040088e8d05a2080406f944506fa5afa008c01100f239e415f80731d0a08b403e8dbd00c202f404287b323f652ec3db87f50f72203c11580b3059e1acc14883531cf902f603c8e79045639ec008800b1d1602f449982cf06fa080417a82ed1d1a1b5415187f6816b01e473c822b057e01f46de8e7b00e63a1411680030022018406e845d0902120c7448e8d0166509c0ef8e6e816702143dc87b7101e1fd4357828d0daa0a8c178407980fa36f403c8e7b04f239d40398e85045a000c03780610002499c0fd8175090211ec24186d507060df47448e831d1a39cc73e8087058e074c892407980e63a14116800300de00440008e7b0166499c03c845d090211ec2418e751d123a0c7468227010e538416391bf017e4792059ce7b00e63a14116800300de00440058e8b00fa36f403080011cf2021415f8fe723f646fc05a80b301be117424087b71d1202fea1394bf1cdd02ce04780b3122502d673c8085045a01f46de806105a20b3c7468e7d12662782059c6330c721a4a03cc0731d0a000c037807d1b7a000493381fb246e11ec36a8e7f1d0601d601d849e80e7002c74583e70007002c745800300e601f46de83fd00e901ce0058e8b00061bbc039983d1ced01ce740800b1d16000c37783f31cfe0e1c0598e8d08de004403e8dbd00c20f2403988250dee01e417a8e7d1ce60b2c07480be80f3002c0018e8b0dde01f46de80011ac609e417785e91ce901ce23791ef276208ac73a82691cf1000e08d8e810022002c745807d1b7a0004742822d08c2000c7419253104a21040398e79011a499c92f8e7700f2089436a86e7092e3a349f782c7046a48dc13c8e7480f301ac737807d1b7a01e48a982c504c901e60e881dd00f101ce740801100fa36f474280031d0601cc05a8e77057e087c8a992e31cdd02d614480030236002c74580010c6a02d4349407380063a0c7408e850236002c745800100e639dc1669297294d01ce008807d1b7a494c41191f300163a2c11582bf22a6080473d8e8d12660a34167923c80073a04742846100fa36f4116811b0022002c745806100060004047925f1cee01cc0a382251cf20bd41008e7b059e3a3473e893331ba20948fd83cd117e13f418398d2844b00047549266843f118403e8dbd045a018473d837d1cfa24cc18398dd23f652ea0a3c07d028e36f20fdc2cb0b3501ce08d8001011e497c73b8e851d02002c745807d1b7a1b9c74682c7046a09e473a807305ce4ad48b8407380163a2c3738e8d1d0a1bac6b1875f00fa36f4163823504f239d40ba8e7905863a2473d8001088239fc1c3807327d21794447832482eb0b2ca79411b9d0200440058e8b01ba046c3ae817503f6080492282f51d1a3a1436a821f286239da10fc2a308ba01f46de82c7046a09e473a82ad1cf208ac3fb41fb82ea1174008800b00fa36f40fd8e77319e39cc07482551d0a087c746848508fe08947448e83104a021ca098265b1ae39f210fc07d1b7a0b1c11a82791cea39ec156837d1cf224cc1619153043d095603e8dbd319e39cc074845d01ba035c068806100060004059928308e649ac7468e891d06075404387b3104a505c45b84fd31a508d603e8dbd045a3bf2112c07d1b7a02cc23f86851d0907ee0ba875d02f70b4c8dc82ba82eb01f46de97db028f000c0008e7b070605ea08dc00b01ba3a2c6b1811b29de01f46de94b9056e39d413c8e7731b209ba08dc00b00223a04745807d1b7a358c08d8e85028e4bac23f8e8324a620ac3d08f1300724b9c73a414788ba3a0403e8dbd0022046c742822d0f0224246b18e8d29be39dc0a38e8308fa3a2416194cd1cf1051e22e8e81002201f46de811b1d0a08b448487811d1a537c73b800b1d16358c20884872a4205d208dc00b0022117406e80d701a23a2c00080b30dde4a0c2398e8d05e23a2474182a3028e39dc08d8e7504d222a473c4147871a051c1e7882323e609bc169835c828f000c00098f282370e349d84079823639f2008c0111cee002c745807904023a3431481471d0105eec7a8e72828f004473b800b1d1601e41008e8d058e000403783e707d60f847428e7f02f6499c0a38e791d1202140fd42018dce5eda0a3c07d1b7a3a1c3108147268e14649f441479d0a000411a85d30bb60c9203cc0111cee002c74580790dce051a0bdc48108f63a24741808703f501e60088e7700163a2c03c92eb028f3a343148e8100163a2c03e8dbd07d601d6743816500e901e60088e770c42002c745807d1b7a018400082df02f63a1411680791d0201bc1f08e7f0076051c73c8085057e08ac0fd8e890902037c045802b011e39c41ed8e830a32117c1c4952f1cdd07ee1f08e7f07d63a1c03e8dbd26521fba0a3c00b1d160f84037807d00060004156926700ba0f441ea8225229501e600580111cee05ec742822d05463a2c03e8dbd00060004314846103f63a3474482011cf21a1c1568e831cea09e401c8079028e1e62100ce89045a01f46de8061010a0afc11598d71cfa07848ff417b9d1602cc746862918bd004631095688017002c31080110515051e41098f313ed0046005801f000218943138e8d1d020b44936400b80fa36f4008806d1cee) (ReplayFast.packedGroup 6 0x4126824827b20d549e61228b2e809f013c1e0527589a2148a6aacbd10a5e2f0a6a7cd551aae19646a7526f8eee60343bc4195832a070a934c1c303961604bec4195a9c60652463c8c71699119e233926913ed13a61d384e9093149b638687110c9949ae22b953108a1494e23f94caa49b108c0065249899e04b291fc7250b2a1da257bc22915ed48f624686dea4731ad4b2152378cea26c2916c5392311485e3629330a4171c7c3318742a40b11fc215502da05a2f0a900c6c9266147fe0918b7ca3f313249d151f39476048c5e051ef9f6e3e2430b8faaa3cb1a8c2f451dd9e2a60a47c14c5d8a7a5fca160c2c50582419a609cc1318b9474e35b9874a3a30cf45bf51bf86a6482a8dcc353231d46de5bf833d145d46aebc1872f18a534c66578d309853182c6144d2181fe3482315c6590c55467e3939658a3271c64af3441f883e61528c6c1e925fd273e2bd95bc9363273c8d6446788ce26c28bbc42f263138962c18e248c8f1614323516788c24b528a9c2af2d850476047811c8ce719ccc56514f8c165ea2307c60f2845453606698029df700dc77d50db88e6436a72ec4ff1cb926ee34a89baa0cb00ac832512b8d364632894c585296d1e260dd8788a24b1ce4a234f678d2a3d9a751c0811d4506560f58194a2370dacc0843738e660dca22ac07108a944663939792a1335b8cbb049cf939e5d5270ec1571c39419600b96dca08b1614a37503f8b82594a81cc09b2b2d40d63458691090655ca078c0f1267d0a3e2b6828e9fcf015c8c94fc1825a04c402c93969ef716142ff400383de04340db80029e2707843b1945a9def160c2a785f69dd30b6413a4ee7874e14e4c314ea98a7e570c8cf4e8d8bba156c24484111ea53a2eae987469d131a9c36d4e8789121b7a742c6032e7a1964afd84989d07165ca7d4e818d3a4c3a2b5c7130e165a8c2b58cd68eff180c304877e8973050c25c4e7f8e5a46da736c1431cd939f690b90f49cf716fc9844e798d46303273bc1390a510676916819d2aa139d6331825f0509242e25f87210a72242a739c40f256e1032738c67728ed39be81c874d204539b61a982fb0749395e88085249cab081429d85de9c971a8c45395e49c7f0beca204e258a9e13d26ffc58727664de26f0d4830e8136fe9f687429b7b161c8bb455d898246242ae811f2e8536661ec873b0992147a6b1c123285134f62c3987e9a5f180cb964d2188f202f2685c5372f2d338e3e2885899b70e9cb1495fb0c31334e2c29648997b08cc99d477d8b8232f42ba857103da1c2c3be4c93992632f63ae91ec992715d42b887bb0e161c3cb51877d278e1a4a63fcc7d01be17047524c7d8b7e4bd262fd7fd084e037c61dc5bd159d30de1228bea98531b1499886930d324462181c115060518ae30195e5223618aa16bc6910d160b5c3694c0da8da1b62144c6a305112c4e2c484f295ef02148ff4ae581fa088255bc52502165e92316c6a32b62446c31649f984ea0b6419749d58b2e45b2499c29f047d244e8068f9502b238c2484c6030931240e12092068fef1fdc3bc48cb86ca1fdcb5148c78a762c7a45fc2fb115d22de268936291532294445972c913301041d7984b012d223e29f91948c7b019c31e486b8a6643d2426d29f258d20a681e9047060e3e22413c5112791203e3af869925d520360ac815b1ba11b8e371875e9017602cc2693668c7718ecb4346cf8d9e1dd23fbc385301a1dda3face57086239523f7ce931f811f8601b803f008238923efc2d925c91f7651b812317791f6e07880b08f9b149c20387c188e610aa3dfc46927b91ef606d80c70dde12ea3dbc1c700a207123d7c10d03211e76028884c8f1303c43c0c05101591bde35b93248d832ffc60646b181ba0b4416593e68d132ddc5f38bd1206a2f72342ccaf1a8519be0c294f92822071a336c5ad159d194e34b89f88c8f1c04898464380620a8416b95428c7f108c978463da55a11bc3c44637808203940cd93d902f118d639396592f0a4ee446b8153120518ce34c8299057517a624686d88baf175c84c906504f239b22ebcc931c7a09fc82245a397aa2a4c591956b17ad166e1b2972a8acb1adc3bb451d8d6a26d228dc6bb25a512661d38618882f1c8c6198499082e1c843919255185112e63a381670f86230a20bc4170931127e855909d064e3fea24cc71d0e4630ea20bc71f0e461b1461b4413805e007409643d1824628ca1e7cbbf024628e21e5cbb7024628c21aed52d06ba14f429f8cda879314f457243c5811e11f49ff43bb80c6019c774435daa5a0d74685435f894e44ca1aed52d0a76338a1adcfb11e8a055472443258b22346216dccff0b2e347a161cd211a0234ba148c1e330b10a3e0f79728851b07bc8d8428b9c960a2c77381631bed0a2e0ae81571bc10a2632c8603249109b64718c7e84d70eec71f4269898e51aa132c35305f6050c29b8ab684ab14bcb144235b0e208b635086da844b1c043af421f86762e0a0efd3772f425f94b6f41758d320a64348414788464bda08dc69f2f9902fe23181e110f102f616e9404816b04c487340b39ed6066c748400588c6039c218855902f21f348ea87e10f52104c002809680fb156465e407983da5fe2039c6d308fe1a42006c697266100060068e6f31fa0002008c0c923ad002e2ec85a2800715940c840018016)))) (q (q (ReplayFast.packedGroup 6 0x21dc1af85df0b1e0e043bc435f80da1ce439b855513e641ca1a8c9550a72088c0fb806d00d204eca768e2307021d1c3bc89e31185096e0108015026660ba128c06f00da50bc1a989eb0e764432126c6990d1901f617d825b06a20c32011c22306be0b9c010824d06be12cc2c285832f56151c2f285870af64c2c0699473002a00941e0802304a2008409780d7085601bc03594ab23c63b8c7908f1f1e4a3c8c77a80011e5210d403e424d86be01b4034801500460c6c12698ab0dd6478c6c2875e86bf0d7c49548ed8e32160c9c844e58e462c121afc31b01aa0314036806b00d24cac2a3854d11e213944f281431f2a37dc13c827d1f123edc17882b507fa0fdc1af8e911f623eac21a89ca89cb15342a3852b00da01ac03490ff09ca23b40a18f9504fa37da478c021002a17b4099848a91db14ac87f88bb108e15342a3822301aa0314036806b00d213940a18f951bee3edc13c83fd07ee3e244b28fb11f560bc415a835f1d2210d447644e591861f0c45d88470ba601bc03589cd27de23c47a484e51f5a0c1c7dd4f49827e3ed40ea816691e3088c0358069023e048c873821511e113962e9822300d601a4010801509ca3d249f690969f77088ca7883811f754fbe037806d00d601a47ca906d1c6241d409f815509cb11b4272532b84460054035806905160084995826ca7db0854097503793e6273481b897aa70701b4a738f38a06f088c036806b004200540a18f9f29ce4cac036806b00d2050c81b8df2a657085409649c5824607fc12f8f04938714c48ab48ed9386271499588eca01715f49c14df59bea153c385955a980301b403489899802402c7108279202d088e18a82228b3f155c21544e5a312167c433882525aa0f1c26184e4926b02bc0e1492f82863dfa48fc675140d23d62998e7c8eab14e4a1695ca844724d401080150446136c09988f5125601ac03480150042136c099828b0a8e439c2f88947028635dc3af833f123d088e4a08755044601ac49789891256342c4a3492f8a86153413147558eaa25a2111c75512d201ac0348941125e09b42a1854d044524be06a80d3018a01b403582210a9a24ac1ba93ed125e3eca9f6c0d501a624ac1ba80c5043201ac03482210a9a0a2c0d7893500de01b429b93ef31261c349cc93ed02ba390c1838e30a7df01ac03489e731220d3c0ae8fa8a7db01ac19c8fa9069e26b29f4c4ef2f913eee037806d00d63eea9f2c7330ea5397e2a5855304c51d5606a87550cf2397a7ddd84f1f751d563ab875511fa088a9efd04b207a18a482a4917897e245a9eec5830bed4f662d89272a79f182c36295f8a773502c9a553b38c06196430c53b184225eea9bdc29f06694d2602c96fca67b1a649bd937ca5bb595459348cb86ca5afc46546518e221c3438986512e3a4b7299cc41121f54cde17d8b6ca65f20b4b179598a65b162c27d532b82466272405c80b30164c925a6d76516aa14bc5a653298a722c7a504ca0928ad4c6698c819f03363c3a98cc00103323afa97fc7590de13a7e04595ae941328240d281991d3d4a76b67929d17a54bee3ad85f6a5d73b6c0d29028a5cf1dd41bb52e3886a01041c3811930f60ec2755c081010e3aaa2b4c56908fa0e7290fc46f0799026622f8431092a487c04c51eb8a9a3f2e2c184fa9f5f019c23791ea9ed713fc7d64e9589b2135c01947ef9d261fbc74a84351f950d7e34f835e81673dd47b58faf1d223ed405981cf00094b5e3bb85d0a5a714bc29c8aeaa59f00f40cf93dea597042c90d814ca58f17fc0f485f6a423480416b4d21a4f612ccbcf48eb8ef217e469085f683230644963860b242256dc35b88eaa58f0644b1f8a292b120a649af89bb0d8a4b3a0c8d63f1452562414c95b5144a0d3c39492c726be1a843b388d310020644c5382f92596147451b97c114214b2e51495892c7e0a64963935f25a61a64adb8073259628d20c8ca292b1258fc963935f25a656d45128729069e1a843b388d3100205d414c8375065e0ccc17c8707060206442b38a112f821b8cafb8a35259656da969c6c90d764b3e90895b6a58f58fc514958905321c44305832f314e48441ba82e12b6d49c60ba847f26bd23ae90895b72c7e28a4ac482990d3223acac1868f26be1c44384832f314e4994170847d26120dd2908ca372c7e28a4ac482990d3223acac186d5258e4844388937d065e629c51a92cf2bda4b4c35086a30d1e56d41b59271048218cc07980df083a109cc42801903214b4eaf6871f1b7d4b3e51495890daa28dc96392110e221844381860114224b3c36d88a511165cb451252cfac7e0a64c53832f26fa1a64ac186a10d461a3cada96d506d659049f8875f0ac653dc2159565014218ca908ca292b1258fc0ba935f08fe1a8451b82990d3256dc4759583146a1b6c45188a510fa22f4abe82410c665f7c2f980f301be28941b698a71a6e0cccaf6818b24214b2e51495892c7e26d436295b50d422894b0388d50f221b6c3338a10a58f196451a5211868228c4ac483010e1a1c4c208816d065653dcaf895992b6a581c90888d1145e2174291855f0a9228ca95ac33d14754ace69a8d0f0b2e3532958c6990c260a5c34652af82ba404a4fdc9fb1c854aa68b39339263d4a9e0469574a53b2f9c2ce8bc69a0b341469c52978cf261aa947c365065d441e87f91072c0d) (q (ReplayFast.packedGroup 6 0x263e00a9282931700548b84985802a450a06fc01501bd260e00a910e80670054019497b802a43f24b4c6b7053225a24b7c6b726be0a64388870925e20cd4147877492d3098c3ba495f8b0e4e524aac38b26bd25362c88e7c928f16ac9b14941802a5e6a48ac5bb122918fe34d86b7084618fc329823d0e120b542b2493b802a160475b93950e0239ec2b282eb301524ae35b87f30eea1c2c3848573278e26ea48fc6b70b560d4424587f30e1626ec9e396ee92373d6c7784915ac821604845867d25791eee3dd85749223005405493bf13be4c9c7c081c88d271994349490d8d3e4af2441c3a7270e21c445195712e3217a237ac3a71dce1bcc37a88830c3123deb3a95a891e314f434948df826a5eca46dc0a9264e072420896989197163495d488f8d3e02a415d486985aa08f42588e0a90530bb4406c0f3038d098e978826313751af600a94a3235a07d435e87370d2a182c7b391fd2fd2149c9e982e930091fd634a860b1ece5fa4293842b006259da3bfc0150d2a1adc3788eb723da1a2c96f87090ac91a4eb3a95e889631c2c1ce856925e90cb630586c50d25063639b94ae81370054bb1818d26c6108c34a832d109a1a3c8a084b101365212304c2992d0605d22f2c719030a50ec8b98681066516962d2832d2ec5178e24291bc8b4b1a5c21181470d1e182c9624549a6c655dc38784908973460c33f8332892315fc2118147293615d2245c57b0b561c3c38485710d060d421cac7150717005494f435f8d8a26d21a8c5ab0ee90c3e147868a86130dac8f442638c224eda130c01506ca5afc46596b10e1a500414e928e84b715fc9304251ad461c2c2bd88cc844714cc8ae418f8afe108c34b93630aea447426c818e82d716ac2fc413f8d8a528206bcd23039501be34d913280db078c0d7821880d70e04c6840698a0e4aa2011c0fd2b5500863fa8dca802b23dc00a8023027e5dfc4af4015802a01b4011813f0a9249cc2c7981b0cae4f6412f89952e72392c4c7401580da005411180230042544c099813f0a9201ac034938329ce53d4b62406d844604fc036806b00d2008400a80d7025a0854128951704a204fc11180150042035c096821504c205ac037806902b605742818e1682d704fc00a80210446008c06b812d042a4e740b5825b29da01ac034850f1ee1094647b816b027e008c11180150042094406b812d042a543c9ce94ed00d2547c716825b8d32478a06bc13f01ae160c0b584fb04a2096c11183f3070617fa06bc25b02d6008c09f8021002a04cc06b94e704c214c433b903684c304fc011977f2a19035e00a8021026605ac06b425b82d6008c09f874f0e66098481b825b128d0986011816b04461d3c399870b1d7604fca76806d00d601a401080150b064e8caad812d273a085469e85ff0b1e1224259826118024a1405d880d137d0986488891b122a3f94486425b82d6008400a84db0a6204cc06b425182d64cac09f416b9cbe008a09fc0230612163cc1382628277196492841258a6e12e206bc22300d601a414583832ef5008e01188f681a742ec839862921a50316ab885e900bf163cb794025885e156a011c31b004604ec02f875b0eba255406980c50042005413189850266122c10d83950b1a16044b480d7004a10ac00a8021130a04cc24581f7128224ac49d894d0a7243fc45d88c3108e21dc91494630bc50356299915e80fb41747338279211d017e02f80230276261413140779c9a1764724405f804660c401189550446096c0fb805f00fa035403b83652c5625ec4c9858f0a7205ac2ef871f10e6262c45e91ad0e8e19ac4c7407783ee2554092858f12f6264c03b8994824b07dc4aa937312f6264c4ca89830e3a16540b540d58046098a03ec02304c601f402f825b03ee008c4aa822312d21c8c890853f118621dc06a816b0b1e58ac4b740d58446276c1b2835e80fb25a4011895504b6448429f88c310ee035403e826281ab07dc4e0895480fb008c4aa825b03ee017c29f9121118621dc9c59373129901de38e816a80bf17941a8825b03ee008c4aa853f00be276c44788c310ee177c02f835113b603544bd405f804625542f2835104b607dc037806b00be265438e816b0b1e16544c1825104c1017e01189550bca14fc1a8825b03ee1c8c87f816b1176230445c88c3108e1fa43fe88770bc6122423180d5135a0bec03e8125027e017c03b413f827e0784784412580de01a42aa89e7080e0e8c4e1405f91be1224037806900be1304a249229100e048409283a307161024187891f141627f4248860723990c3e1c586090efe123c8e6407789fa237c231858f00de01ac02f89f10b4a1344434852901821cec03b8e75140d035601189550b1e01bc035859501aa0d4c4d0899f04a3134409d852881ab008c4aa85950b1e0354069835106ee179429f825b00de01b40348c610d4209444d0899f274247c4990961b134e097c46d8a051c65094601189550bca14fc63086a10b2a43fc45c87fd0b1e0354069835106ee1c8c12d806905f60c3c18d8ce513f6155499091f1274209422f2c22304b60e0c2f246e584be1984a9d45e586a2264c4d58a0f01aa034c062806d00d601a41a983771b3641a4721825f04f209f45018829286a42aa1a8c9690446096c011838306a10d7e39c86e486a3088c0fb895506a225ec29f90ff1186) (ReplayFast.packedGroup 6 0x28caabcc69d262555d61ae90d087270e4cab9c0590781556e39d83d90992150cbd255518a5617fc1ae554d86da0dac4e5554787b21cec2648ab7270154ee99285c3141d54e610a85872f7e5ffa560cac10cd231da8f8c54d23e1236e1d188daaa6346249c592a1285554be5ce952d86722e22a95d1411a15504ea098b9899fb462467e551f878659ca9fec0c727f9354e6a6865b1aa50bde15a82f6aa2f25941f88d3caa27151c47544cf829e5ba4267955aaa1f0544b1781e50709528e687865b1a2936662a18d988767528c1d98a1ca9eb1344a7a550d952a14e45475393a7260d0c51685391465207e5b6853916cd0ece19d8a268027004c40f83b2aa17312432d8c4ca9fb14e42978bc6956331243348ab0a9f71cfc9de54f587b21ceca7a54f788ee11e497354f5a9fa6232a79c7210e4630aaa78c583297553be33295b6a54f4a9c51a4995932a1dd2a76c5432701539eb098d04a41f171493e4ea1858e1f8a701c18b1c0615d438997e49c07062c2bb4187805e006460089e50526061c06f4c15a41e3052328c7070ca1351e6a38ea11c063f7a673d63719cd537e391964ea99b1fdca64c7f106d2262a616c71f18590b6e16d85952bad329e19d8b84959b329c32d86691599530e508834314e953062c594baa0c341845c654bf96c20cec58b54bb8e760f642a184c9156e4dfaa5cc58f296f30ec26897b92cc1134e01784d32f4952c65c2833b164d52ae06394a78196262a627cc4f2fde2c6a2d6c20f0b593c4e2388f12a9470d0c19e8b18a9370f5c2e4549986862842616c7210e4630b2a41c6a12a0551ce34f9314a8df0c6c9bc546d9a521644689546ba5fa16c48948a0e888f36f422397fea6832cac1a18a389d2b1bc41ee864e83133a540c49340a8c7042cc6d545bb21a4c0c3ba545781e61e02097d7c5025d511e0508456a877014c02b81caa86b48842ff84b5249550c606c942d818e0bc2a14c2cd284f040417852d38192037425d4adba5a62b6a2d6c5ad0bf532fe29c852f197d4a7e9e4929ea8475894c8686f0a82f07f4c2354158b2234faa09c3391709503e1dc89faa81715ec3af4ca7994e198c56554079a3a4b72a01c019015d4ffe9ff940299db343469993ad19d9501635c898a9a3b196c3348a989a0b341468e54039616198c6a454018cd2198c5f453ff8cb619a458853fd841616040bf94909877134461d53f188561a3a9f7c3c90cb632a29f6c4b326cd4f66544833b14e94f4e063971aa7435d7c5f7539f842207129c1c597044512de25184b701bd4da635a860b26be58fa9b3c6950d6a1bc29b2c8472e79339eaa68ce695b72b6c2998adea69b265437853459f620564724532b826a4722993d39f09e94c4638e859522b94c2e29e853717693eae4c18fab01bd242e2cb890a91d716c447552f58b52109c2b852e1890a2b0a96fc12900654b162c5937ea54f0d045cc529f821637b2949d34f14c14a0e69a866b15f91836269860ca50308542c3871d0bfe12245825275842a53e2939c9b50d8e1b244fe97b101bd358e29e8d6292231634488526fb15248328fcc54123f1499ec298fb2a4cb169c93a5259895a3dea928c587042a4de417391cb03ea07b44b28cd3038e1edc9c751f1863637fa8f1c4290d154786054858d038d0e960a183a48f1f050c2ce878ea3bf1a84c394dff842a512c6ff8d3c91b7163446d502b8d8e1b2406f4e539f7a394c0ac902a90d31adc34a88690ac946f6ba5956a861f1adc34a86f70aca1fcc3868709061e0cc28d6c6f712dd45c638c915f8b164e524a6c5331299446e35b86f090d321a41314fad86ca5afc84585b70e62446c06f82170bfe04044c789e31f5a446a475c8eb0ee904460888fc0a2871224c0a514183ca0542034d0bf1db643548658fb700d242d2887c0cb01b6086287ec17d1585434e2e180de9ee3143c869900902ba3dc2869c50f1c193b562ac84669da70e047714dcf9f9e3f142178fcc9b9b434c6e68431085e3b4a6e6d0af086a3b52010c0211b9e10bc21a8dcca1a73b5c8618433216142ee4918a0e8d9f1ce42e186ce81af035c0e450938b16423e0c2933c9d0f3a1c4ef47ab9db600dc07187aaa1171cc44759640a0bb07c4294503781e60bd281ac5b71f753f9e2df877a9f770bac7dd480ba24a202a7ddc98b14165dda466c3652d525a8a2b5c56b11993eb6386928e9f57085c2ff4f819a7a3d6c2db898e84a316ac1284f5b8b0e250200ac015254d3a7e00a8e9e9e930054c074e95802a3a52475c01511d53c2600a8fe69dc700549374ea5802a40d262fc01518bd37fe00a8dfe98ff005463f47f7802a1fda426c01510990f1600a83c49d230054a58460d802a183228dc0150a35202e00a880a9cfb00548f04e7b802a424a003c015000d02f600a80bc9ceb0054c444e5f802a621a726c0152bb538ce00a93109b9700547524d23802a55e2672c01523bd300600a96da888700542214ac3802a6072507c0153015282e00a9366940f0054c064a05802a5fd2501c015158527f600a92e093f70054be849f3802a4da24f8c0152ee527ae00a925893cf0054b5c49e5802a5b024f1c01524cd276e00a9400939b00549e949cb802a4fc24e0c015280d26fe00a9264935b00549a249ab802a4d924d3c0152699268600a9280933f00548a04995802a4b7a4c9c0152525))) (q (ReplayFast.packedGroup 6 0x33dc679970f15d1193e35a91fd1ece0b4c293864eae1f55ac5a95703818e5c3a6f0c7211bc15bf64f5845aade7182c362987296b34a2c200845296ab2d545ac4569827e15a419656bb818e5aeab78d2d32bc155763ed955d0bfd5b3e2aa9624950711e423b877a9437286c56b809315052c0632b914f0fd92be620e80de95df2be45779355160125a614c96cf12d156be36686cb01bd031643888a30189526eb59941a85ef259425a84b3094242ec3bd86cd05e1014e02982f699d31cdc362813f0eee527cbde4cc599d223dc662547b9cfe34bc1a386a126492a965528aac94f3180cad74a7794fa29dc53c95db14f52b262da870922a64f0c00e93e68c971cdca5096f10eee192c0fa949a958f1974b924ac595962b1456486f5158d1b461b386d0998f0beca3d4cbb998e14ec65d4c298c161b1461498729fc71c8c17d8fe28ac71cdc34c86c50ac6485a52fc7370d321b1490b813f0eee11f41b485c88ac7158c3af4a5994be29642638a5aa93f1b1430583d708fa30a4afc4d1185be0e0c553c9830bfd2a965538aab154a527c5574cf19a2233c252fc4c1097e297ab73c4c72e752d5629f853716a95b7e13982d3047226ea569cafd15a62b7cba888f6adbb3d2c7db81551c9d5b6e25387c099d733ac1d38cc6a96f1cec1ec94b6ad8b1b14c38813f2e220a54b6246dd8bba5c0c36e513f93e244fa972d7a71ce53bae35b92e50ac937c623f87749aa337c46a880009bcb3bac6f24c118efe124460896cf8e1226eab62c5b706dd5b0e0f38778a22319fc88856c1877e402ab5cc68d0d1e184421550eb832607b48754acf8b822b3a212c4252d531b2c3454c93ab120144319477d8efa324a3cec7810f3a032c6a956a5881e0f5425d56998792549465452e5a5ca1dd2b41c76d276e1a2aabac5552ae959ee28d868c8c870e2c3218032a3c75934046838b23c600ca2b1c5630ee959de24887092fba26eab39c5c90fe533f6c4e8cfcac2b121416b4cdd8ab643e42608cdc8fbf1b1439b813f0fbe1ddaafecc490cbe311a888ce0b0eed304634a86b70de25f7401887c090d31c8c47b44918d6e21a43ba448b8b56122c4a384912ca1285634b91108b3360cc2cc879686930d2450a8c1094d31ad430596f0949f1634211980118bd07f60fe8a4f040a29a2527c1fd149d3a1e1d18e869eef0e9cafe84989c274c8c9cc81f10661328e02c8051194537e6709816502b637e2709ce1302ba3ddaad5c66d01bd507619798a706e93d4699181c49bd73d44b398deaa4571624930513387e617fa657ccaf06a60d3c62a4caf97fa0d2c6054c75876e1a5c21084a71ea5315e0c2858109ae10a42bb4c4581ba5852618d4cf2839190e3219432869331d4652834918892ffe06480cb0da51b063608c3096732ce4ad546c18d820d4c5ff8c5685b70b6c6574d4f8cca1bd2694cd291a9d328e2538697226507f60ff81fd1945354e1ed84069a931ce436597529a53354c32f86651a9134169158d28858734141615613a5a6101a891d123080d51b62d9820f0bf94176386871303ea417273cc7251cf150ce21092f69a6350cc2b94d2d8f82149c20245b9884e16e268bc6db19dd341668282db0cb2584ca3642db85b634b42c88d169a0b32bc32c8d04995f0b6c69f4685995e1a1469885911a35486638687132431148e29183eb0a51541e7d890a5060e41c2504c0312fb925665048958a3bb547413c95069ea347740af81591de1183630595d90c1a00ca529d4cb05ad288e5118a531ea1464e305919291cf239c7e95673b052381277ec2791df9282650482791a8d598616782f0acb341cc0ae8f948c47188c31286272181188e836862320f1595686590b5086a3b6ab29cfd11f8e10d474e564f80e61a32b26c68d0d1e023c1c5564984be351a720c2bf058e3902b21d0a91f6a0c1c83a563b8192036410d4d41843603641784d0988ee17e2192c50721810b0e19282c29a0358bcc298778858734246a0859d05850c966808325058558de07f84baac37430483c862721b1585e2cb8e4aa85b0e148e582cf285922a645485e8abf7160c2a9981b09924dfc39a969b07c22ada690c1230cb2180c27445178b0613ec9d184b326c2348496385169dbf10bc21a8edeabd32d9c5b686f516c9579e1a995b082d715ec0b544e790fa211c30c86f909cd576e29788f691b74624914811f11b5575e0468089057532d686886ef218d32c665a8533196153f6a7e8bb50a662ee2179c0c3019e0bca3d7c335314e1eba1a6c5911d1907e61a681f906f5574e011888eab87097c5cd55bd977223dc5d44b1b9516091458d55af898222fa59cc339067e2ce2ad5cb3b06763152ad4c5872a25434e2e290d2993b05449e496e9307524d60a893c92dd2031c0f289349497292c0fe96171939544e39c9512830f009c0c345ad8af616b2475c73911d542ee1b290ba8deb14e437a52cf81ce4b3a8d5c7212355002e231800a841303b4104406f895a01ba20fc57f083d38ce0658e32a31b03fc8c64eab81063aaa276c1bd09da04c2acbc065304119be2c0866e9ceb022473a48a78cce229aa21c0e72885317e2688c5e9c97199c725400b83aa002a002c1db0009562634c98849dfb0b1c77e420983aa0822ac1c47d30ed40ceb5f90329c6703447194c01ad7e3002525ca4b040a2992ac0c341040a) (q (ReplayFast.packedGroup 6 0x162c96e4a57aad6595a337c66f153e19bc027873f06362fbc93c905314ae19ea53bca3d01262eca52bc5830e325482337c04f0cde1f4e39f91f1298519be337852b242a22ec02785830e7e0c6c8f8955d25ba1f4c43e82452ad65d447624517a72e145a337c04f0cde1cfc18d8a57048a1f4a52bc54d209d1f4e02785830e324e54595969d0d462ca23b1cd0b164119be39f91f125b9121e77498aa809f013ca008a97088f196c54c404f888e5b640279115195219bc243950c8cdf4ebc1e4448793a20914994404f888e5b643a088c10f22013c5698a9f090e111c33796d90e8222ec0278ad3154a2a7c46188771172441443e873f115a0c6c2d1980726a24e2a243ca9b1532479454642a9830a588c8b9858f0e0e5752027c4470cde013c39f8763090e22b433d95690551121eb6c8741117621f4b87958317de0e9c2434763888e013c39f95690ec619ec154d6b328360c6c85a90d120a662ac865855501de0fb427e8edb217e0aa49544763888e19bcab481972db21cfc36a88ad2b060c6c52b876320a662ac53b83ff03ee1f4a3b1c6d52ad21d0446087e90dde1b9c20183eb0fa607dc1c0971b14ee0a0482a904b0ec618a48ad8cc51a6529de3a088c310ee22ec43e89d12716168a3e9c379070a0d1cae08a77209a3ffc10487d3119d29de3a088b9220a22ec43e89d11a8a601c2d14a57a09e41cc65a97d71a8a03bc12f8ed9055210d45a348ad8d2a160448c82eb27fa45cc4c5851b0e065e6a337d40727265b643a088bb10fa342496e9663074e5cecaa093af14ad121e93c93af19a9111eb6c873f088e0c6c24382150b0e4de4337879f1b1612cc0fa85fa8cdf4de416783471bfe14ac2c3821528961d0445d84930b1e259425994311305124e42e884710fa3e14b87855d0b45121e39f831b0262124ca03873f063604c4b6c9749090e151c3379569115a414c7a590771a8a097c3ee48ad8a8e04c420186eb14ee27cc06d8151016a17c43af8d5f115a35c253bc3812c5e02d24f9cd65070a083c4c5448782621cfc18d904f090e3d1a39ed49113fa5e7a370cd8f1b2a09e46b0466fa93229da223c73f0af60c6c223944b042a4ff49bc82cf239619bca7c81852c0a55243db89e6888f1cfc18d8131088e124e33d879f1e96414c243cf5d06865502223c73f088e4c2c39f8447063612cc2d68d8b02a204c42bd89f3090e17b42d4849320523d2c0a98fb68927262c3758cf50ebd121e027857b0e7e111c18d84b30b5a05446c589f30daa04c42e985fb0e7a1f6c4c580dd08ba109c13a8487216a3d2cb2a90cb1f6e414c9fb8edb218a41dc082849301020e24a0c883c890f0fac39e898b084e15c424387050dc127ce098873f063655748278ed9294a3d1a4c2cda90ebd1cf6045808f0ae9111ebf6831b2646111c9bc8c3b2f16472a223c57b0b4e04c42a385f70a420fa4145404f888e0e8c4c2804f27de5b64ac18adb222a32a4a3e8b4c809f0e8c223898513e61cfc39e929527fa16040a6831b06ba5f242aa8da52dfe0614be5804f051549d61a98f8493e75b644f98d09a80e49d24c2c447252a0e8c4c297c9284a51b46849404a84b545cbff967f2849342625983a30cae4ffc6c580c701b64adcb12852b1a115016a0292dd2f4e22ec90a8d54a80b5b6493ac74111765e9c96e49858e7e111c94a96d906365f244c29275042a53e4a165275a61657aa4c2d2950e7e111cbe4831b2db212cc2d68d8b130a49d49284d8b8cae007c34a94052c6926169858d8a888f261439f879f07465b642238743117621f4b4c97a92b055a664c2873f088e1e7c33d929507465b6418d97c92d3243441fc95eb0b025bfc0c293d92ad262aaaf5c73f06361e7c6c554a583565502223c3a30a8e51b422396052ae551b639f879f2db257aa4c2c695130a0e8ca3694a527df4ffc9f78d08a94b5b64a529582a8db4a54be484b30a8e111cbd58657003e58d4175946d0a355eae39f831b2db25d246c557a9995223641e455eba5ba57acbd3c87d11b2187caa08343165134268ca88bb108e34746845583adb21d0445d887d108e342446c9387177934265ea92291775261634a8d0907465b64ac1898527de529665494a507912616491873f0636134494a83b322e630eca5587011b4a052c1f883f707be26142945583a52a5f241d1958313e65e9aac1c4d122e64dccac197a0af4f1cfc18d96d9280e362e94a97c907461d0445d887d2f4e0fdc6c58f4aaf4f3d1c6c5d4ad11b21f72684c4b30af6362a4f9d6d927de44544f985392cc527ce4e8861f25b9269eb3f95589283161c4f989a71281026607380988faf34242ff44b18d423f221a2c4b10d15092e1438285044e0d143eb824aaf3f5f64a01d4032969524610a858729215e6e213868aa2670fdc899542d842a50b2bcbc29f14055e4e15781c2aeef30ec2c085b915850bde2d582f6aee72c7419d8b7aaed70c6ca16576586a6601a10fc21f164958ae2dd962aaec32c8c1a18a30acbb597458b575f86ca0c3abaac34314655d4e18d98aaaea328dc0498bacae975d0c51957498a7a598aba1c34316495cee1a18b1cae53562402a8632ae4b07bc06f56958a7a23da754c5951d513cc62bd85729e3b14d4b4a4de39e62378c13c8f1cae3b1a5435a86752c695c6ebfb9046ae333344c555711805a1a34c5282a0ae1f) (ReplayFast.packedGroup 6 0x98416898df2ea5139624684e4922f14bc48b49f386ca5afc7dd80db063627ca130c3650ef616d418d8260968f27f40c5c18b06652cde2999570964f18cc172808901462a944fe92710e220e2c0c0937c9503512c2c392f52b5529f614c95892e52324c00c801d2016295c388961f26f9295e0ba9271085508d614c823481230e9c5e1404f94ae02445f78bb3153e19a40278699261e23c45e14a57812228f419e8b8d01222fbc54f8669009e1cfc14c95890c66563418d82e7003601245fc826f1b7e62ac35098710cf51d8e19e8b8c84970d4c8d08fe30b1e39da048c04f0e7e0ea453e8a57009e092c0488a8115b62ea449f9215117621743b18ba316f6242c5d29777174e50ac2ca83231f092a06027869914fa295c1258091261e2a0256dc71915a7162c9c84aa585321824199982508fe43f2540d21511821e4438e866f247a19fa53ec04f0496024452b97af0e061c1c34c82e52896485446087910e7e0b7c53e8a810d1a593c350823522162dcc1a98b889503161c10a82af038e4824a374a7d8d320a649af98a72056593a52bc2e7009d19feb4a8bb8835715f4b4f8f1d1799024604881ab05ce295c90a88c10f221c745158baf067a2dec14c867e94af4854460879114ae29deacd923d2b25295e90a88b9220a23043c897291926402c434923d16e62f6450fd8072a060d1c456c6a1304921a614c921511821e4438e8be31b7e08d44344763a42a23043c8871d05321d8c14c921511821e4438e866f1b7e08d491e88698d462f82337cbe30dea2efa273d5910dea564a0d5c8ed01230b9c33784370d32485445d884710fa1c74ac8959b074e23dc24c82552a4a139c30091b70d7e1d7c43480910356554c5128a27146e09bc8ef945490d3485445d88370876104434587af8d425a72337c2e7242a23043c8871d05325ca43378763975e19fe11a8dbf0d462eb2337c299242a23043c8871d0e7e0c6c33782351b7e19ec35182a9216919beb4a8bbe886f28ac19e8b7a8497013c125873f07530b9c9de424b9756092c5ef804f242a23043c882e7247a2faa125cbab009e23b40278a9716de485446087e91176211c15183790e7e2eec21b8197042a0b9c5f592810a561a64bd6854706362f246c0826522ae54440af83a9049510de90a88c10f221c7451a833d170a0b9c5f58299046a36fc3518be885532eb406ac3a71779013e02780d527420aa433784370cd2195ca7d864f068622b4508466f8e7e4b743379171277919be21b866f17be2eec4858bc88cdf1cfc32b8a69277910de39f865727da4ef2154c657163a0aa435a8f6723fa1a5453493670c9e4fb420882d309123a54ad088ad272e2d348ca88bb25ba598c41b83a7086d0aa6154866515010aa653e866b16bd0356154867f009e19bca618a8d152a4f648b894c115362a44434848d01aa2a4a337c67f05521c643378b2f17ce1d8c4608bb306861e4451e923d0b164e545fc466f809e19fc154866f0e3a485445c88510f5e091488b86f9143e2ea41a18a2b13ab2d94a6089d51749287e38e866f242a091488b86f9117221444608791143e48f452b858b22e22dcca5d89d51799295e9a086750d2a25d43274a1f96da5d54a6096c9178e099488c8b8310d22f4a3d7cb1d009e19fc15492151172441459287af076652fca608b21237e2c623d7c04f0cfe0aa490a8b25118621dc39f87af22e253045aa88692d9a55c459548698b16132c9fe81851a611ebe5929215118621dc3d787d3943a3aa459147af8afa52ec50e8f1d164119be5f78bab242a23043c892dd17be48f48b88bea855319fc1548a97151a2a5437a8a8e855319fc1548bef0b472f0c5d986f517cd0aa633f804f0e3a1ebc2d187d3048a445c300866f17522e8cbb982a9175e608c91286a104ae61cc4858ba48cdf1c7490a88bb0676168c460879110fa19bc5dc8b7d055248f45df42a98cea1a54154864e8fa7485445d887d0e3a2c7c58e866f9dce0e9c4e8861e8b47485445d887d0e3a19bcb3185a32e863b9cb9d47af8f5e32a45938bab194e2f7c5dd970b17d63d9c34a841105524d4c5ea47af8cde2c9a33fc67f0fa62a7c90a88bb108e530c2c38a97151e2a34b3a8255074e14ac27392810d7e295a33fc7af0cfe1cfc434831b23e249e42c18b2f0a9a557453b8ec490d319fc5f747af8cfe2fbc43487af178651f41d38bb290d32cdc5a48b530a7a21a23d7c88111821d8eac687428cff013c50f873f23e21d8c90a88bb10fa1cfc96e824528fa0e8c305831b20a60ecc39f831b0b061c643af93950a9a47aca2f955d272e1c2c38987af06860b4c340867f145656746e647638a9a1cfc18d94f1099e1d8c827853716411d8e3b18d44943f013c50f82150e7e0c6c1c28dff068e14acae08c610b1e1a844b284b32852568250fd215117621f438e866f164e168cb9d96632e9223da337d215117621f496e947d0686598c1d38a2a8b47550450f861e809f1cfc02785a30f3e1a5498794068b47013c33785a30e322a7c90a94c31182162c3c88a8d152a48f452bd3951535168e569866f009e4854460888d0e321cfc18d8aa50b46295c1229053272a19ea52bcb29162e34bc35193951655168e90a88bb10fa162c2be8a57242a22ec43e8a1d0b463aa45924aa58e322a945ef8bab2e1a4e545f54ad397de49e49038bf4954b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ac5808e75049e2df424685e90d4226d49c191d096fb485412088bb10fa187c1d186010ec2564c9af86a12b664a74459900a96032f845c3968b149b62042f441ab97c62cac5c481ab26be520c5ec4a198d2a25d41d5864f97c22f5c5c3968b3102540a273d21511821e442739663177a2ee428e935f194e2efa2ccccc51a5e1804b319591177a14749af8bbf0d4257ba0a2c145145228f42cc866516fa28e22ccc145147a28a45128723198a09042cc8719240e1d0c51b88bb0e6e1b1443e87770c3e0d941d18d65076639d42b18a5e8b3333141208a2d16020e9caed8a3327e628bc67e8a38828b33141209207028a19943348a19091e2934b1f851d2b09123e173824e828b051466243ab8cea193a0a2c241242a22ec43e861f074e0eac1d188c310ee1c7488b86070c0a1be49038a2511d2239451b8a2d1aca28cc73a8a2f0a664d3c2cb915d1bc216641ac8357091e05148e64e75a32653b4118933a9acb0e9c5168d2f91da093a3fac2ff0fe90d1638783449a13097c5f44abf8cd62afa662ccc52b4e013c6628b9899fb1adc92a419186820642676c7212bb533160278cc52c5933a63518916998b013cb1f95850d320a6453e95a5074e5494afb986530e21474ada86a12b6e1c74c154c6b86be5b12616c2d330e1309634a923698231a5406c82d52cf52df632b84e48efb16fc213877c960328b437a8a2a8cff317429f867e9593288499f840694ef16bc7d54a6996420d0c5174a0986ca06324f9c33d18dd272e2bd940b292e16b42fd870706ee16a44e549a5977a0aa47454993979a45ac5b94933802e037a48bc65d1a5d1fd63098932831300640c444258c2210923f1c67514d11f4e38c922a8ee313f48d547278c2250ca2cdc59b1f591af635a87f48d670b24789463781da1f8a0c4c0cd031116961bc94168ad3512c7c0406b859e01aa04dc09b0a9316942a443cb8e4e3a0a17bc1970795073e0e7863684c303cc73a41118afa04449c4423d8fa62c92027c04f05ee1af41b28d09009e1af41b482f7047a528434c94d12fd22b0a11ec04f0ad2098417b86bd06ca1dc49fc837d06ce0da411e81970e7e19ec774948720a641dc81486b31585225648b81c68d67117486c82c705461d8434c899308fa263c240868f219640c415780ed0d663b6c44a803f2669264e22e90d9058e01943b090d523da075429384732062432c4b086b301da516248bc1cb021a5f623b8c04f0d7a0d9c17b856904c2160434c82e50ebe50dc3808c7e8e7b1c2c4d246bd85ee1cfc027856904c20b9411e8b270d7a521cad7820b2b3d1af634c82df05ca33143bb93250ef61c04384873722e61a2c346867b0a4e0a3ca2e847d078a0abc0e184bb199a102217bc04f0ad2098417b823d0e7e1b1436686bd06ca1dc235ec73f0d9a0bc4108959e890f1ddca1896b30e025eb4b8b42f785ee08f4027856904c21cfc35e836706ca1cf448b831b090e24ec67444878e7e121a49dc60b185261ccc2d93b6922f1cfc027856904c208f417b86bd06ca0d9c09f87718636121e9ec91b5090d1cf61b2892306d252d43b889650b6a03cc39e477181ea4e3ca4880192fb11af63bb93250ef650c4b5987010b925abca5a8ac92f590cb62aa8da485ef013cc3a856904c216049fe823d0e7e0bdc35e836706ca248c18d962f122e1dc42df8c7f0422637c07981c7298e0a3c196867b2fa50cb690b832d0eb24442243c67b090d245e35e804f30ea58bc39f831b0ad2098411e82f70b0204fc3ba867b1dd21c2c829907721b23edc86a857113a24d1c85f90310a0e330468a970d15d91af639f804f0ad2098411e98750eee1dec39b82070cf655a418d985330d252fa11ec2e7009e1adc4c986d5009e15a41308eb709ca24ec34a930f13e60d1c1b4836706ca1af477482eb06fa4fe4377898b101608f43ba8a770e02047c966875f03822c049ec8c2d1412091448b4b01a0aa3ffc7628f89207a413482880ed0102018c7504a09985a339c3a088bb1172211c3fe8a08847b1a54131847d047929de1b2869512761dd438087092cee26ecb88801b281a49a2504cce719fa33b46128e7f18d527ce34a893b0eee1fcc18787092d0628241314993809e15a4130944b0b0e4e544f98701299115a639f865709ca1e7c58087370d8a182c16987770ad21a343ac985e89cb1dfc35b869505ce0b8c17586f11cfa0da43bb87f30e1a1c044c985c119ae3042130cd65009e09842728b7d1db2342495891d914ee5b4cb7994de9db329dc38d94af29bd29de3a188c10f2229dc21b466f8cde2eba754c5b1027d3a5665a8a889cef2d846c5c33d14492df60278b7d1cee359413088ed1a124bf46c54e77809e09846b28b7d24aa23b46c5d6d30e8622ec4239591236e095421b4cc5a90e33126b2c261196a013a684c3690d96521c5614b7d809e09842728b7c998b1dec2da85b7158532d61b28ca98532489cab74b7d97d62dbc51a8723067a2e141b288ad1b7d1396173826184c22df42724ca78d4217a2272cca726820d0c5158a2509ca28ca653cb1716562c942728b1c987712345824b7d84c2013cbaf83b296bf2c94590935516452d565928b1d0dea2c7a130c26107652c662da85b7131527ce81a87f2922f2c5c58c8b2916422c7c17d8603122d0986a61873f009e0d944f9818d2ad219ecb5994312d7e) (q (ReplayFast.packedGroup 6 0x106e173823c85fb166466a423d849e013a0c8c6972b5e361a0c6cc2d30e503d6c3282d3229d029e053818d01ea53ba0c6c2fd01ea4da468e80a781ea05140c6963f2b0a0d7c05089032bed028634b82990c66029c05087270112279c60098a72a9a56bc20e868e831b03d40c682fd047a0642121c2990c661c9c04480a713ce30046228260847b56d4391874311821e44adb86db2c7e1a8435189b52bed064607a8b63068228920c6c145047a063475b82fd053232a4978836d083a26fa0c6c23d01ea090c0c6958d0e8622e488295852b6a56b40c88b95143e2d8a17ec0f52b09063607a8243028a08f40c695848487051407a823d0b0a561414c8f2b2fe21c1ca0e423d81ea58fa0d0c29f180103d607a86650cae051439f81a105ce0bf411e97a30d8a182c3298242847b1cfc0a280f50cca19a40d0801f05ce0bf4bd1860b031208f414c8a5b24e20b944fe9227066605b4af8921915dd08f6332959a8313182c34b857f031a08f4211841f240200340a382970066062481589eb288d0bf634b858511da291c3af42438d8a182c32541a78d6e558a0d0c0f50cca4d0407a814509520676334865726ce111a07ac1a101e906362bf89190135049e34f858528c21d7c383870314b503d607a81a7196a069c0c681452b2639dcac885390e461d1c74588bb11860e8c42e887704860bf452f91b7024e067419e8b8085fb051434f82fd04d3182c13442fd8a721d1c45d8e770e460bf419e95cf17010bf65138a3114f228da134c6c530ca0f6416995f884871a7c211825b291e50dc380870301421a4414a8c7e834f069c0a28a3d2b1a2f0c4b982430136573c5ee418d828a1a7c2c294610ebe1c1c3818a5b028a51840d3824304d2122c73b95910e461d0c45d91b7097e358c0a18a27024e3f8c1a3818c84d33524a3542438ec628f207ac0f503431f4c0a24127944e28945188a37145e0becb7340f58836069c0a28127143a2cbc58f8b250a721d1c74588bb07660e8c423885d01ea2c8c91681a127ea5bac5af412788364e4c0d3826908360eccb4481450d2e1d1c45d88c110fa211c42e879106865d2c9a0966311d2289447293870e460e8c07a8a31098248b42b08411242e5a2c30192072ad622bc12182fd0dbe049c418917681eb0d94b5f857f207e15ac8b1948f04b616fc07a87070e025aac06f441b876605140d394612d12161493087010e0e1a5c1b28cd7251e5aacb51877703de1a1c4f8913f2a661142134c1a7076609a4baf968884d30514909870328a212b42c281a71432106cc52826917ba145c2958d550bee4b1c53b451797861d0445d8847205a462220dc41b041e0e047dd441b99a612b42c2830db02616d44c54269895a16b4a2885850d360bac935841b131508f605383bd291d069e0a28697242a22e488288bb10ba1c74134830d034e08f428b833d0d261e3ca8185950d421da41a398252b361a8c5c3860b0962131c2608b7f25b256423c7c8692b251a4e90a88b9220a2f645c087af0e22182c9ae96f717ad145e11e81a7061a09a40a28697242a22e488288bb10ba1c743c78a312a0616543508769068e6094acd8e770d460d4c28b860b0962131c2608a4525b21a4a3d7c7af26bd1e3e1348a328c9f1a844da423d85ce069e1868269028a069c9a0864f068608f2327d761242a22e48828a332a061a8c327860b146d193e90a88b9220a5d8451986971176217425884c70982598c96c8a688963540c258948c834f0c34bb08269242a230c43b88bb108e1c740a296852cc648e4260939309c6069caa091c30c9d069eba181a72715193e1d98321242a22e48829541240e193a186ca430289026e21181750c121c3c04d4269828a1a5c90a88b90ffa1c742c28a4324c24c5438287070e021c0ca308a5d1482129c1348a5b2b36298ca2a935706a60bec19e8a310d4228dc7c28fe30f1e0c349e893310b1e04e48db82570a46632a134d6632ec20ecc38382692eda29a42c7854725f5298e38e8a2723fe56448d28b809483051434b93150b0a498439f82e7049e530c18d974f148129760a294610b0a498438187071cee597452dd35d24e20b944fe4a4da45a2934a154a4384b61c143818a42949b06649c54a47863604c41e78d709487194c9b186a12f9d29067ae831b026235c249dc299136a1b24a0e469394ba296cbb28a428b3334fc37a8cf68a2f299c5208a632eca291a21bc54d0a2d05160a28599028a28ac1a18b1d0d2610dc28e835f136a2ebc3d78bb28d270514662824116ca1c8c3a188bb10fa4ebc5d645998cd22a320a2c14503230de40c841ab8d2a1adcb1a4145828a19a45458145198a1cfc24793bc828b16640d58145198a09045d092072c6656141af8b9a8b3306ac0a28cc504820cf41a18b010b321c6412782e70d262934368c6d1027e1b142b1835f1276297a526d207196a2e1a349d58d17ce2fe45978b8d222e1d0c30088c10f2229322ccccc50482481c2d18b550b320b9c3378693103e1c8c9f983a716f91a4e349835f2b212c066628241240e2c043a188bb10fa187c1d38d2f16fb56441548bc306be598a580c7232da65634bc68b609433537cb6997912b1916665f086f51779139e815987283571c740a28cc50482485419e9207222e22ec46088b911860d0c300887d0f22441443b861f07460e9c2cc84e71432) (ReplayFast.packedGroup 6 0x313a1e4c6971f2e1c1c3818da91b4a5f9cbbc83f7062656bc27143a9874e5254ae543a188420edc30883a0862712ac8ce42a98caa0fac326419183220b9c2b44191847a029c0c883130cae1cfc2b481a7087e0aa2189c1910e7e0ea4053858d032219a432d873f0ad25a149ca824f0636361430b8d9d0626369491c83c886270fe42aa83df07e2357c27e8d9f0626368a243c58d0d2e08949878ed3090d15a6a7d8190890f5ac44918697070a45a4243424b8e323e5a0c8c1910fa6092a10fc3c51be10646053824b043e06442b484478b1a1a7ca1b822522621c1c1599169223e02a49df81c7021a111cbec86530ee64d8a159c3652ef25a8c97087768323087c053824b0b1a1cfc159820b042251a418d856d22d208940c88f4886cf1204241877a8567093c10f830d0566029c125858d06fa15b43af8da91b0236144e88367013e45bc080919d2a46166608697c886cf1634112875f06fa0d941b4836721760bc498494f708fa368c7a985db07ee36922b6c6970495121e1b28369090e027c0c890ba890f16342439522888f08943bc877703de0b444c791b10ada115a10fc0a70496111c2b4821e8ad719ec6d445698b1a51a410582df158627ac20e811a8ac30eb478444938e065eca223c0a70496087c39f82b30a924efc054858d038e0434be4932330720c6c4ef97d307fa238c812437781f6467210fc0a70496163434b8377043e111ca3485690e7e0c6c108820b0d2e1634249867b1309111e1258697014e16342b4824b0d2e111c96d9464895f550c9e8829f0065111e10f873f05660ddc1258697014e163418d85492862111c33d8493013e45bc81c9523030204ca249d02b09c5111e127905321a227448148493095e43542ec90cb13d60ffc1b084472fa5087e1258697014e16342b0821f0ad31c0c3af456186ee1cfcbb5455d88465e822a4c53d0a7e2ee2271c69727a21a2c14e8af8895f1a5c2e692031b0d124e2c684230ca655dc0c28e030bc5087e0538211041607dc39f82b3049612bc2498747118621dc2719061043e4e2c59144e38e8e230c43b833b17062e349c58b80895f194c0a38015031d124e2b5833b16a1121e0e3810d2f92523c8d843778496029c1bb843f8d2e45a4c50843f06c6529c1b198a10d2e27f428d8d86887f16349ca870706620bac0be848686ef029c125869722d26284a55837705c610fc1e28a070d1510fe053824b0e7e1a5c8b483770926567a1bbc0a704961a5c8b498a129560acc127858d272a138c2578c1106ee082c9188da71b02361421f89d10bb2368a21fc6970dd210fc34544878d2e45a4c50848689c7029c125869722d26284a55858d095e3044ae48376895f092c053869722d26284a55830d0416121e28d8d8713150c3639f959e8567029c125858d042a0acc18684870152191c0e384e303de152409394b4890f029ca25858d0d2e498488e8701128e138c2da85b7090e027c257919d2ffe54e4be44487a17656bc24344e3a8962594894849d1b950c36053824b0e7e138c1864549842a163405481c703de512c72f44e38b1a02a410a81c72a72447ca25812709c607bc72f91b089c74d8cbec946e861b092c053830d0a56129c6de430dab1a1d0445d885d108e0acc05382150496163439f8697061a44742c7854928de0d1c2714549842a5daa271cf850a922f0c2ae8bdc892707d41bb82d505ba4f42186c0a72f32092a159c0a728960854125858d095a4964669852b05ce0c343a388bb042a4964295869b22d2334c256858d0e7e4984c52870705525f942c7944b042a1cfc18d937913160bac1a389cb2fd2124a154c31b24a1092e053823d15b608f40278241075a092c27182a90a56207ca7e92070e460f2488b8feb0d9e1804215817518510aa61258747117621f4027824109c608f405382a9275e1a6416982970566269412986d1027e5bcc90b80570eb60a3c0e444e3847a013c05385ad08a30adc987441b85be15a2154c61f275e1a64c3282a88497092c295804f048208f4053958d0e8622ec43e861f0746106c2c588ed09e61324b64441b809e0904ac68743117621f430f91170c02481c125852b047a029c15485610d320eb42c382151b7a5ebca1d870504a608bc30782e50d222a04b6d43ad80625732125c04f0836166411e824b04821d1c45d887d0c3e0e8c70f86fb0df2481c45c88512aca029c1d68bb3175227545d643ad814e162c3a3958d118621dc45c88510ffa23043c8969f075a11445fc89930b2e2f32228d5710c964a721d6cbe716da2f1c132911928822e0c5e983470bc9092e2cc804f0482387c37d87472b1a22e43fe85a32bd256f4bb4804f0482106c337823d0e8e22ec43e86991c3e180437c885d1172441425892070c3e0aa4af486070c0a230c43b88c10f22211c1519565014e0de40cb84510c9624f45d1890b09c60eb40908ba50f0a1cec26883d904961e2a325c5810d32627c2f481f70d4250ec95891e28b5b029c027823d042a161c15a8d028b33013c05382150b0e50ec129822f046600c4a258241047a56343a19207117621f434c97af11da4ac430f869105ca1c14154847f205619b4215456b8a7e14f46344561903e1c8c33f4517ab5e6092245c58b09921fec2a19327077206860d08a0488a32edc4788ba6888f4c8c0a583010661107ea4894032361))) (q (ReplayFast.packedGroup 6 0x3ec07f80c715f12c06489815f0a22518c7974a799c624034489815f1e5e4b3427e851314f241b257dd2cd1e5d2be68068e311226057c8e28f2e86df0dbc4e64aef9ae61d7a575c24523792b7e1e289a102352aae38186528307060c26c97629483277c1d195569267273400a92d6877b559437192e9077a2552494d8250c12489cad1847f0be51ae634c935d05321c44b27465583fe1952192d0d7064a3ee2324c51f0a421354948438f926617dcb0593dd0b0e2aac1c789290d7204c466286e72ab20b9c2078071226a006c00e8649116a47cc18f95351e963d045208f2e926717f41c786b90dce0b44207955905da083c499913492531b9c202438f955617dc2bd858727ba582c2fe9253071e032c241910f05ce03c40988cc52c4a19e494a91f314c6514c0008f251e523c8c77a84310ab2330a1c7d60b0bee17f42c380f127ba04c45558cc525f61b9c16895592c4a0e3c1f188b515be54fc06f89e32abe0b9c00f950112512b7e10781e5063e0a2a555d3dd2c161b9c5559287081a0e3c02d4aab8dce4a1c20748178b2e491c8cf47bf871210cc3df8817012d2a965f1865917bd2a8e00d98189543155c2e34a79a5aa0f3485b862920d5121600384850bf529de10880de94cf093c6c78a6394c62a7222bc10108ad298e5868b2c8cab14ec32a4a5d875a295a52dce4320d209f48554a4f96da2d9c31a8b68948f279c19b430384620c0a522ce5b0a0237f2521d0830a023e6a520c27b0c2e2c2250fc1cb038e0434c1c4a1d96362e6250cc27b161d1696c2385a503fe327a502c54b12f526ee289814e932b1c2c40249858d0a06443bf47f39a5630e412f8afa8eff2614a738d128947128c28d430f8d6e3adc34a877f22360404239830f0fe626ec38489950ac91fce16589e30b8224ac3f9858106da4fec662430f8efe1a5488d847302021adc3e096b900620b2c4f182a106da0c3a4f8c5332c3927ae1b28aa5195112be25795e493ab4df438881748c6b14b42cb84bf0c69264e4c997812a95272e156824e934b10d4893811886df0324063836e896322ec45c885d220a12c24c9c45f085e45124c2d4e71a0925ee0a781510032031c89a497383ce07a4acc4947a99e2ffcae286d291cb03644724941aef63b844a08e1d02c237ba4a0cee11baa37621cdc39b28b5248e298853515bd24662838e66920737e472948e5818e0bd2471d599230616dcad7486995422a8a418c0dd24ad20a68318e6b04f2425233fc1cb0cfe072240fcae501b21ed21cfc39f08551fe6555814315d51ed607e82f48f5f1fe427b478f92f613da3c5cee92d0e460a3c2c25f02863b923b9cf0f1c3605547be446f88e211bc85e40af8b0e1c5cc249261015d1da623c86d28ec717cc7a64727890a1ed2375d06d08da41d236fc3cf205a1a8c3ee46d18a5637fc1ae46cfa6323fa498c8ead1dfd1a4e2bf890c8cab19549c5467f83c62b92337c58f22c119568c591888c5b1c9431644e389c6277a326cf1d274e5c12325c5970bba4e9caf246478dd619ea28dc6950a361bc231fc6952625187e4ef811b07461044b8346118b1e1482307d3ad23163c72303cb2b048a2a6a302c6790ea1178e34b8a4e8bb71a8caaa43078a86176c18344f98b1604ac9a484f8883b10747a945db82560efc27c45b582565b022d6d7e308a5168e95a8b8a8b332cb419d8b8a895f47dc9d944ab99b20e9c67d44a9997e32c2252c10101be1294178443fa0564f421e4c6952cf50edeb26869108fe02f2184c08b011a0224a1c82ba860f503c672419d900a492413540d7833a035c46f80a6833b035c25480d7033a035c0c88697014e1cfc1849451062e093c21f97ad0e0e1c0cb0498b5314a0edc709941d1aee0b4c6c883c91b360c1c210cd45150d0f2662283752fca3a421dbc6972f5a1c0cc5287070b1a0894a28977912821fc44dd89e307ee4672184c0a70322035c184843f20ca1a5c25783b703425e749ea43b78d2e10841db8f5286131a5c2c691c92fb60f2446e8225061e1c0c98389bb06124f1c41443c98c7e4f5c37b967281af064405383c901ae129c2b498a30d2e046c1de841d2aca0e2c98980a90d2e163468197df1355035e25583c9094e035a1dec58d014a56e206bc0a707921664109820d01ae518498583bd0c1640acc3982d327a116661e480d70a563dea271c0a90b1a4efc2cc81c6877b0f2406b930b0a56029c2c694612b521a5c2578c75077a17da257c58d014a56521dec3c901ae4c2c2d985af0322518405384af087d035e0c880a70b46035cac397b281af029c0c885a30ad2628c05483c90b1a16b42fa85ed0fa6447cab289df02364f6c9b183bd083a138c06b45ad815216342a68d028b470644177456d82b235da257c9e7095e06049cc455d83020cd2257c38b095e4ae40d04549ac2a1a2a1e4c73f277a0644053873f079215742a492d92d91157605483190ada108ca47855d023515b62b4956501521a5c2c6930f1a064f6c0e480d702fa2b922b4c0a90d2e1634ae9888f277e071c14a82972bc2043417a9467297a116a2aec3f107e64342271c2990e4e270460043c9879212ae38c8f97014d0f260c880a7079212ac62743c983221cfc2a48747118621dc45d885d06321a5c053843f2cde5b849c383a32cda13047468595079259a2255c6970b1a56fc2ae443f8322) (q (ReplayFast.packedGroup 6 0x209490f4059a0da039c04085d5002a0474837843130f1005683c86230dae1aca002c04720d600f47ca80631d96039c007900d001636441fc8e3102aa3cbc0359069002a0864572806d032e06f42f68fef0ebe41d40848004802b3644007900d008e41ac01e8f9507f238c40aa8f2f00d613bc02c801526f204da00ac00f201a00f47ca8d910016011c83583f91c620554797806b20d207740318ecb01ce086c0cb81af27823fbc084801520ea00162318005239e41bc3409066802b039c040800b07be41b423091cf20ce0b2c00a83c520f241bc16491db27c103feacc87790e721552070d6591eb638c400f80e0807b003c8069141001e40340f2804720d64714797803d0a2641cc0b18b0e807b3b2c007900d03ca4714797803d26463fbc0cf814b004e00ec27e80e720da019c07f905b20dd03fe007900d03ca4714797803d26463fbc0cf814b020600bc00c802d001603fc83481d9239e419c16589e5047503fe0f2814b004e0b3c1c089c1188a1ce410f40fba0e6058c79792a32cb103b69778560817f042c9f4408b81ce62ec04b40479d9610d41d18489001e40346c88047017e01ac04540bf801e403401d8e3100c210d407380811b2201ac83480bf05464c7c3d687a51086451424b85d30daa207c0769263039a07943d88f952cb20b040aa82b11e5e13b43af40ed801e4034151931f0f4641a401d8d9104162b0c07682c105920ac483c875f2782281c23f81b31e5e41d483787c71fdd03b683480e7010203b205fc00f201a36440359069007638c4030843501ce020400580bf032e4b043d187ad1086125c36a82f1057a03b61538878817f003c8068d9100d641a401d8e3100c210d407380810016592c076883f107a210c41787a5258203ec07f82f1057a21e405f81dd03b241d48bb8f951fde27bc83740ff841e00ec0738081091236444c580ff20f20b2443c80bf03ba076483a8f951fde16a4af840ff940e1b8c2f8838e81f7003c8068d9100d641a471880610102498cc3381cd03ca50c47f787b92cb2067c1648f2f20f213b437140eda28a125c2e986d51a81022e834808b011a023cb5f8fef20ce114c193899a808f3b2c023801700320134025903d1e5e03b483b8617086a0104007900d007603ec07f906d103a0fb41da84df20e503fe21a80e7001e40343d38841258212540cb819f0ba60a447f740fb886a0104007900d07860e1c97183b10c462064503882120ea459c28384fd2afe3e52076c40307de41cc9b8906c807711942319079140e41d2007c00b001e38c401d8f9502a6492c7974047801644d2009d287281a40f483380470c2e08a4009403b801e38c4005803b20ee100c07d403b8076003c71880ff01da0ffc83840ff801e03fc71840fba0e6058444d8f2e81db03b49e484fd03d64f2c1fc882720da41ac83a86eb22ce17644128841119e125436b842f20f20474837403b801e38c4005803b1e5e058483992f307f241ac7f78f2f033248ec83a83ff07da41c437580ed0bb218dc9458eca8077003c718800b1135003e0fb807102be05944898f2f20e6042c4dd800f00e207dc0b2907301f641d40af8f2f1226042c074906d07423fbc150812f0262136c27788f320d600ec1c3812d08260144765819b0f7e226421a906f085a1f04838412f83e2065c066907503aa042c07493e9029e41ac375906d0216364427e850d0a2a04bc765805107290a861d0807103ee059483980fb02be3cbc489810b029a0a8476585432e3d0a867f786eb20da41d40ea80e9033600dc085814d09fa020c030800b27d241ac96a87bf10462094150906e874301c40fb932312250a863d287b325820af473e9070847702041508687054641e404a82c923b5003e0078ecb00e207dc0b2907301f641d40ea815f1e5e244c08580e9245e4c8cb7489bb1fde13f483686eb03361684097cfef20d200dc040907500c21efc96a864520dd003e388870d00e207dc0b2907301f641d40ea815f1e5e244c08580e900c236440288af903e207ac7f796e91376003c2a1812e801f1bac27e906900a202240cb800f047600cc1d09410801f41b483391cf31ba003ca934645904a63743d9906705922d5231bc4352eb24b02153c1d903ba3fbc9918f94801703e4718800b20e659640b18f2f018e47120d4cd910ebd002e07c800b0196032406181a913b640320d4c1f701f740345808e30801703ec8389075001617640d4400ba0ea2c6c83680f31d96002c0d4c0fd201903861fd907680172d4400580fb20e2118c07080370c6e1e9c4208495086241bc3439067054e06a404a463780e207dc07d9071018e20940b2891302be41cc797810b259a13f48b385a1a7d241aa005c0fb20e2118c070800b20de0e342188644801741e407c8e3101fa403403380fb20e2031c31b85a1119e210441e8a7910ca1ab4005891302be13f457d45a181fa40340ea80f91c6203ec838846301c2032c35386a9134a41ac53c884110ce12542d0842d0aae532a53cc0c7104a487cb1384fd1f2a057c57d46379c6240340ea9079010203ec838846301c2031c31b87b30dae209483b816520e60fdc53c4b558d0e41e258dcb1b16a303e47184b1b81fa403458d815f1e5d2c6e8068071018e059448990730a264b32587c3e31c612c361ef90729613058c79740ffa0e60584c218f2e81f7) (ReplayFast.packedGroup 6 0x25c1728c7e883f56bc4aa43e3acbe5bea1e3d3390d15051606b917102890f16896837f2b310ed6b7a86d8876336f469e84890cdd0e86398855327c50e56bef9036871f245c9d588d886eb0dd4234847121c90dd6871846b21d90d8613d8dc686ab3b2476782791ba50b06521827914890af6b408bee854f298c6c242a193fa0cba14dca6320a50a4e1ec873b2ab6150c8814291900e1854270424b899e3a6211dc12316cd087e5b48b770b3a2daa10dd2e7083e1c2c54040ef81de287a0edcb7304be2a6a0eac29306c20cca0d9d4fb17d606cc5df88f101ae2eba0dfc4c1096106ce0d981d517d6162c0d98719037e013c9c8824e837f06fc5f18b9d03b62f34102853f29f61d1c46188770bbe163c3fd8d99074654945f841db973a06fc5f1853321ea230c43b8205129a177c5ec858f09964ddca9741d5828a2faa0dfc583037e06445f541bf973a1c6419f9391165506ce12581b283771534651826a8367162438c9131268106c62c795ba8307097c00240a58306108c34b94850236178c052838b0c860a6c0a341a98a76220a0cccf291e7609e46f44179afb647244f1408bad66022a09bc4c111b5004eb9b8012825f55a4821411d8d325aa2084c581211d041e9578e0e81f74c8cc2997150ae5038654882451641025e2d5835105ba1de2045c2f1141e47a203dca1f0f1a01ec74f406bacc20e12030d53b24f9014e00290312c35012678690aa808f3da47ed815721e500f606482d115cd008e4f38334802b118421a808a8027149c28f400f83d2086a005c45325361f62002c00f201a005471880fb00263b2c00a8e3101c60184040800520e2003c806800b0bea008c10d9299039a079c0f2907520d23e541fe83e507e241dc83686eb20d6141c1c383c7104a20ac3d987a105920b0477d90791c461ba40fd4023800a41c41fe83e507e2008c374906b20da41dc0cb80131d960054718803701c641e4956882310561e943d080951df60a8c1278e228047001483883f120d60f94836838707fa41dc00f8197001e40342fa80131d96005471880e30102002c6c8803d1df6388c40f806b004607ec10590691fde0b0400381af20f23cbc31e815503c203847ca403d80263b2c00a8e31006e038c002907100161e643cd88210f4a4f3404b9079085a11e425d4023803e41b40098ecb002a38c40718081000a41c4007900d1b22207c035820b20d2001c0ec90790c460b247d74015800a41c41ff800520e2003c80680150bde41d483983f520d610041f4907720da3974411881b24424a24797981f20790056007900d002a48847974015a0e6001483883f520d6003c806800b023e055c26f8f9503ca44e4c22932d002a16342c081b31fde008c837808f1cfa11cc4c592d2804741cc0098ecb086632cc62e8559197641d48a38752802b047c007900d20e6055c7ca913900264c8c0e44013800a41c4009844b001e403400a81bf0351004e007900d002a06ec79780131c6205547ca816320e6001483898c3105a41d41f281e501120ff483b80070702014c83c877b0c46568483498ab24ed004e007900d002a06c47f7808303763cbc083800520e201241fa83ff08020fa4835907320ee41b426f8067070e004a00ac00520e2003c806800b251638c400a821b0bea41ccb2c8163008e3cba00ad28b007a38c2002c005002a4a2c7184015802a008c002800f201a002c084821b0be21614839878116110426002803d801e40340f28f9502aa4c5c79740158016008c007900d007a042400a821882130014945800f201a07947ca80231c6259640aa8f2f00db15340984015807a174c011801520da1184002800f201a3644107806d1c6203ac08491bb0fb6599c797842d003201540aa849520d63e544208387029a209427e83c68213364400282b90ebd01b651091310fb100f6002928b001e40340058023043607947ca80051b2238c40aa8f2f0f1244c48dd4023802a41b42308067000a003c8068197037606c40df8f2f1fde041c0118e3101d605540b18f9520e6079401e810900da41ac1c3882d20ea4c74834811d06aa0f1a08ec083104620943e487b313c205e415e90790ab226b423f906e8213076c070c82d20e901b66c8806d0ebd00f6002800f201a06fc6c8875f007a41ac036c055089e4f0a01ec005001e40340d88fef03763cbc0118e3102c641cc2f690750ba600f48378559132500f6007900d000a06fc6c8875f004638c407581bb1e5e06c47f78107032e0054836846100ce1a0483391cf00d641a2011d28b00090056002928b000a1224007900d1b2238c400a80231e5e1e248dd869f007a011e0288cca807b5964222803ba37601440dd878924864a6a011c00f201a38c40aa8f9503ca058c839851302a10056002800f201a364400a8f2f02c62c3200ac44d0f110016023906b007a01b4718965907be011c835803d00da38c4b2c83f71d96003c806800503c63fbc0f4907500da00f47ca804720d638c4b2c81551e5e13bc08481e720d2033401d806301ce02046c89077002a04c40cb81bd0416473c371802320cd01b6023906b0016075a02cc4311da9001601e8f95008e41ac7658489001e4034005800520e6596471883fb20ee0f8c02c9069059e0e041ba821901c22b9202cd06d0a06007c01d806301ce02040ee805920ea281c83c862313c2)))) (q (q (ReplayFast.packedGroup 6 0x15346de83f5128119ce35386650ce6542a353c6a72bfa050c68646a78cb6197cafe86738286528a337c58b1ea1069e3328bf280df069c1fb80f300dd19b62db96c33025195650580df059e1dda327c7171429191624684b88c8707dc79c815302be3e7c71b9323261918de2648ab6820f041c7b9462b82ca056c6fd4623a05e38540ae8f788c37402470681631e05185e6998a652c9230f230ac61501d6039c6e146159c36038c75f442f9d723afc2178ebc8bcb211c9c3915714c1122ea4e8a2a8797112c29a957110e622f4890886f220a123425c84bf098e2f5c5de8bf30afa122c5fa91b907962e1c1a397c30bca5a2a245cbd7091657dcb3c8b9b0672424c5c3448b97ae1c642be848b27222ca225cc5352e25122e151896306765a2c5c3930f06ca12e42f2817d09165d1a300c75d2cf917d62cb8bf48be3032c06886cb00c117be2c388ea8bc72a3c2edc1231421153e14484fb0912163c77b44fb8a9e160c2578fe50c560e8c24483c309f650d42034025898e16747f295e511a221f442e80252765175619c8aba85435f9c15045ab824619522d0c72113e1166ea1092d08ae30fec5ac43c9b1420f222b0c115029d151634a911a8a8306cc5fb45158cba51ea289c08d2f2d142e03891dc88b31164b7e44ef8e125a0a276c66111510946128859a893b150caa340158082005224cc603074e470224acd3d1b7a614c6ff87170b0e08543a48401128204a409584950e26132c24c828d012e071a24ccd3d1b7a11dcbf285d10836602425244958b0e085489984f288e715046ff95fb0635113e29d8499074e5d5a226cb031885112e09781f9046a0b9c5f1423583f204bc2258be1046a1c5c2268563092911362258be1046a017c4018be716da1ca42268b83266e0d4cb9f9185178d11365f38b6d0e5204bc2258be1046a5f0c305805f11aa21844da829902ea1a8420887670eca0d1c2c7935d066605b42b38bd3253a4d2c5dc93230a8a2d72225c1f9025e017c401895716da113454a89eb1706112c1a38e7e88972f7c4ab812f03f2112c5b6844d13d62e0c396805f266e2a5412f880323065664366831102862f1c17290d2889b188402f88d5025e1b540fc8be70d46579ca048b83068e0b7c35c444b889e07e202fc1f900be113211ac44d03f1017e3c8847300be12745f08bdf025e232c519844b067a08d45c1449d8daa2f9c3518aa50db5017e5ef812f03f22db4398847330da2ee43498bd30982232c519888d11022a5424a8be10c0655f412080a117061cb448b805f22e91256b9f8a5e88e72f7c5d4812f11021a642258b6d092a186c24c824117724c3c5198a7d08e50d463ff8350892b180437986f90df6180c5f086770e665cfc8d38bc7177214c40a196750ffe214c188951f0a1511ce19e8b82863305547e841f9972e5744b0783d1175211cc5dc8bdf074e07e45f0860b025e0c645f1935f02ea1a842088a950cce1b6caab88a3048220dcbae863288e72b6c09743d187a22a52235c64f2c0d04de423885d026d0f461e8831917c6199c5ef43d183f22f841e886a10d920c645f18b97025e57442b48bdf0482578452043d183f22f8409789b52c1d0c6609781f917c21474b0741f983f22a5432e8bde83f318845cb81f917ce0c645f296d7117244145b696072af61a842c783d108d30ce45c143d1825e1a6414c982526be2f7c622870f014e035c9bb96b8863307e45f3831917c62e5c5b6919711a6222c5ef8ce915290c660fc8b97025e0c6433c9739178e04bc34e8be7172e2ee425f853107a2522c94e976f16d90f465cb9581043a0f420fcc46903f10f465dc813107a23c520fccbe50e3e07e45dc8743117621f42358ba912122f7a235cbe501ae2f7a0fcc1f917c62e5c09783199d0257420fccbdf025e583c2348be50e3e2e5c15189532a4a34dc90383a31176230446188c5048221f43c887c3102a3a240508ba9198a24245dc87fb0b162f1cb64829916da0c6464e81432bde2c140fc8fa50d4a05a457b446997be180cb938717172e04bc295854b0aa22f1c5dc8cdb17525eccae8412f952a04bc5f1846b17c219845928b6d15d62f7a097c46917ca19e454a846b17c22db412f8bdf13a2093c32e812e88d711a45f284732e7e11aa239c4691ce22f92235c46917ca1ccca8c8b6d178e050c54a846917ca05ac5f1874d17be274412786671f2650c40a844698e7e1134b374463884649348a1811a889f06445f2444d97ca06445ef430789920c1a225c66715290d46b96909b1cfd086e2ed93b282d762a433940fb84be02f6ab48004812f36f494297ac80db01b405e855302d501b610d8319017a525c036816b289e15ec1ff951301f6439a036c0bd02d601b404b8701043616ac2bd892b27220bba04bc0bd292e513c04b83510cda260a1a8c0bd292e025c2d58779289e0d440f6898286a31c141a885ab0af615d433e97ac888b039c31b40bd8436247c05e43b3a3e6029ca5640bd8436513c05e8831138102f607e85ab0af61de43bd870b05a215c423f944f0b563a7c05e96512ddd086e1288445043608541d9421b843611142d59497089a112c3bd444da92e111437482d1284d112e25a90ba843711142d582510af6037406580db0896525c239849d150611e410d87ba8897036c2d582510af6085421387ba888b15eca2793910e02) (q (ReplayFast.packedGroup 6 0x3cca0cad07f21123b34954908281235afca22406183625ce40d887350e9e195c38b80912f12112c10f81950a7612bc5b38bbb128a2bac46397b317460184188419583621cd43a78091043e232c48a8194843f1cd411c419583621cd43a780910cae065449f8b6517462eac5d384c10c062bac58e821f00c31a841728060843f097c396893f1112331c17c82b316f5065639a874f0cae0244bc4844b032a087c5ea8883176d087e048978908961cd43a78657018a211c2468621043e08d45b38bbb128a097c3018aeb211213b458f92d30d420b94869927c846b112c24681a928922dbc4ae811f04be190c844901325a626841e24195975e2efc5ec8beb0c06113a048c235083602444658621043e1354be185810b160654b0295730d321cd43a78ccd05be1f341e08ab7080e1c3c14643c187aa143c65e82d6832b5f0c2c086990e6a1d3c465819507aa143c29382e505be07ec79f419588e60652146c7690d15065614680250e6a134cbe1858b0b021a64465838306fa0b7c4a086b926460654bc980a32c9e0f0489195f2851b5f0c2c0802525160e0c1be80f905be070c89a86b926460064146852089ab1cd43a780250c42087c11a847308360244465824f0a1e134c26a85a707f64a2cb9a838328625acc07c8a1f29c617cc4f1875d27e1169e012838328625acc4a0941b029619bc94a84068a1f0fbc1ea85f31cd113562698637156e55cc26a98392936101a239c7350e9e161ca258d3d1b7a16bc2d383c30b660f9c7d58473156e581438786b08837232c310821f0e6a1d3c0ed841b30922fac12786072081106e5d787350896143c20d454f87c25e92287c1db0cae1cd45f5860309d259d41d3844f023e21c483f8bd90c86177c1f094b8812308d44658621043e1cd43a786570d462ddc5d9825f0a9e112c246908907e65cd483f809117dd08d639a874f0cae143c11a86a316ee153c225853b04722f0a2a7d84917de2bac597450f8c42087c39a874f03b612bc2258215309234f46de83c317d6093c2d984010c0e47142878ffc895f1cd429d841a846b232c39a874f0cae153c11a83c3089614ec188921d17450f0e2c382151b7a07142009323128108d6465854f04be188410f87350e9e08d42c38215289634f46de94350b66260c16884ae846b195c39a844b0a760c445d182352e690c4612f872d091a13b42f486fb114a22ac400888b10ee0c44317813902b60f0c30885e08a9f1cd43a7865716ee1c941d8844b0a7608e45b344afa032059471e441b977e08e6b9a84c92ee208d61f08636843f1cd43a787170c7609dc1398275006208e406e953709a24f9a0d8c6212ad200940d88b6904be087c1bf962f046a42447d1815b202d087e0d88ebb17a22da412f821f16fe0d4c11a907c843f06c43a7870d16d2097c19893c9043e08d632e8bc8843f42447d1815702ba056c79e8e3b244231c20d8cbc90cae19e45e68b6915d62c8438b97b3174a06c43518bd108361a64225930f03522ed20d8c679179a180c32b8b6912960e3c27683a7046a12545da4025a25e19e401240bd8d420932012c02516de009454386a9004a06c411a8dff225a2ddc25786a31df202f43a9871b0e164f9472588a70b1e087c3b38111139e0d1c0988762836344b45bb84af0d463be45b49705114e2a1a012c4af27ca3be401280fb1521009635486f3095e180c05e912f0cae1d4c38593e5225a050c07d8a9f0d46009454784bf0a623ddc31a8a952f0a06c45464025900a2a340128a93272e0e8c316854f04691bce35484af225e1d4c8968ef9152e2f245f7818302861a8c31d983f1f711aa625793e50d522dca375c4bf1eed1aceab293da8d5303ec54d44df855a0cba257c4af1bfe137c9f28bbd146e0d0c4768b28895f4f943548bad089612bc8968bf50b2e137c5de8b71225e195c3a9871b0e121acc51b867917e20d0c246833d16524584c408b868d67112c2cb87170b160f2c9ca8bf08d534f9426f8bbd132a1d4a26fd3e51df22f2c77c93e50ea61c2c05e912d17ea2dc426f8a3716e2136c0988143287a14c4776858f0b2e16749e4844b1e622f5a26fc4bf017a37fc225859729d24eb205ed3e5225a1aa405e84df17ea3cb45f886b31bfe112c2cb83cb11962eb2359c0bd27ca1f748978679017a4f94896811f0ea61c2c9c484f50eba13dc95f97710e1228dc19e8b8714a649c4b4545db898e12e226fc0bd095f4f9477c8bca817b02f426f8ef9176a44bc33c80bd0ea6047c385912d1df238949c484f707462f445e68bc9253a12ba05ec6a90ea6047c38593e5225e176c71292bf09ee0e8cab4800504be02f433c8a9b089618b635186570b2e5c1425788d50f2217a456a45db89be1aa49f29569000a097c54744df89be02f689686a9153e097c9f280bc89bf1aa43a984df0c5a176c2988143030660fc7d945db9bfe176a316c4df1bfe3be40918a2e89bf44bc33c86a91df21acc548825f225e195c5e686a31792180c725862d000a0e3c2c7863b09be3062359c6a91df2112c29685970286499c86746a99e5a1acc3a9811f225e195c38d870b27ca44b477c8b7116e61a8c3548e25257e4e242258b65253a4ed2354c23b0d511ace8968b768d534f94897912d1df228945bb8b711bfe19e45b986a3149d1a9e4e08ee286970d2c60343f58b164dfc0e293c923d6) (ReplayFast.packedGroup 6 0x1924292858f097a1c4c2688331152645d45444003aa3605bc0128061000600840b89565029e22cc20d4171848201c45b4825f05062f220b7c003179500860018021179501561428e3702b637ca010c02500c201545518273000600840b78b691792097c32e817105460a140ca83891be6056c1c181068713333402a4195a12238dc1fd840107de0652142c2850706142a142c15d02ca54120b8cbc901c205c47c3904080ab00941c1800317960184001802100aa05bc4a0807116d228bc5d28bc902e2097c173859b179a0a145da81231a420e24782428580060184517802116d2097c0b7894100e205c42cd8d4705ce2f345e4865d050a4e245b4894b00c21f944438ce917a21cc44f590ea85071974141438982b63b920b7d3c92dd2053c8a0897b005a09cc0b740558006018402a88b32aca053c2579287128107ce098804b033905c65b48bcb1642559c5e440558006009402a956900c20e0c666977d04d628bc5b48bcb176a27142254055804a000c010956900c20e0c02a93c92dd205be4ac8a2e80ab0154a39816e80ab000c0308a6880434a2c0018061004201540b7826b00a206720b7c061004a02ae098841a80ab4a2c38b814f02a2006401780c701b602ac1ed869f121a370422484068043000c030806700c2008402a987c80430094945800300c20e0c010894080cf053c00c987c80bb00bc0a789408043104c3ce400380c2019c02e92d903e6515c0128735113a0174264806100ce07cc31b83e12d36000c1c1802080074c8c00185228043017496c889d0e6a018403381f30c6e0f849cb841307aa10ac551827307ce0fbc45995fb02e205bc010838902ca401c8018435085d0e2682c8edf20ad05be012806100ba57ec96c873500ce07cc31b889d07de0f841f38aa304e64e5c20983d5085605c445984c909b605bc1d7838909150ebe6e281651d8d0e260cd8e0902ca3fb20b7ceab1ffa18548038fdd20064014758845f00820df41c494d520020ebc44c816f064e20620b8c4c909b61104225848b03fe134c7558e151c1e381c70d8dc31c320104032822729aa0e240b8916489a709e4269900f1d663f7c808810729ba146480a44d382ca3fc2220c02104f211040b2900f1d6610cc8084441a0fe3b7c84441f3a5b2132444e8735004a1c5cba0938107c20fec1df953707821494aff97a503e61104013956507060df4c3e89591bc6000475581b1007e55041518ac308ba11cc0e983d288e73c1413c8dd887a7039404a84d50f460c9e03298568363376c79381651e050176033889d00c204c425784732646017494583fb08020fbc193889d00ba0fbc20083fb251611cc99184af00c204c403381b0864f0f4c000405d804a11cc99184af00ba018409880672e721cd438b9841064e093c1be94311bc6052c016801902065f7426a84d3045613743e5968f12b113766eb82791de90c9e38b80250e6a11cc03380610262610499184af00ba5ce41be84dd22a647d46f184d50a2a134c1938f011bae059477944dd804a5114098837d05ca0b7c28787170e6a610426e84d50a2b5ed45c344dd804a04c41be87170e6a610499184dd09a9143e869959889bb137412f8d8a89ab13546ee44dd946e2fd44708b7083b7076c5f844d59e7205947824473895e018409884731281134e6ef82791e3111ce25780610262019c44e873525160fec20083ef00020f040d883d3849e0c441e941b180020a8c2cd81b108e628dc12f8a24895f0e0c012405d80c20174012973906fa24a2239cd4b1aa24aa4367405d804a0df402e43d3aa820f4a188cd4b1bda35449b886ce80bb04c4b9c96bf00ba0cc4197932328620c4202ed6bf004a093c098889d2e721cd438b871306020174bd2833307de4c8c20dc38312810f0699183c087a73c9c7928f1f26e23c821e0ce570a410c4601283832d660b2cc6f894080bb1c4c388830105fe5e941f783e107a639348a9805c846f09dc11b89f880cf227432b973900c2047c03393810fba08ec1e794ad15d63d741888cb5205a1b7c674888b114a1b6a188d4ad2e720f3c11d889d0cae0c440919590862328b45138311205a0d461a986e486230bec301872d062221ec30c84dd101222bc446835086231ff4443851480cf227432b973900c20e8c03387dd047652b43018619071e21ec35086df0ffa221c992851506ca47fc5134067804a1cd444e83e107e60fec03097390622047c38b84c925b25d041df95ff2f4a14942208103264654dc1e0841b02c60e0cc3e8043023e2564755847309aa019c4fb838d09a6208c2578e3489ab058470b44d380ce27dc1c6905b1046371c257c2270f0511ce0b08e188837010c1c1987d1d5e106c13c8dd11cb6398482d8e6288374224841908720b63b321e0c061004a0f04716838302be40221e0c11f02c6389c7158e291c1227dc41187a5259e37140b080f10c350c4608f86570482559418884c90a9e4e02188c7dd04760f3ca56825f2afa22143f58280847708ec512428d8c6e04c2030c28d22fa01845e5973905190ace30586390a4e1a2a146c061051a232cb9f87350e9e087c5de8be917e22eb41d382b30a76112c2c382151a7a0f0c89994350b664714315862285671cd43a786572cea228c91e847308950a36030951b179508e6b029573254908d61a386e483633cdc0008f352552))) (q (ReplayFast.packedGroup 6 0x1d742c6857f2d76172a007c003089613f40da819500721c5c13596bb1f2e003a128d51b0f15003e12784fd30a6003c128426b8e2e3e5c9cd8130836b06d42bf92ba836b1c5c7cb8003004a112c0ca803909fa06d4b748aa3230207cc1c182518a6a3dc4aa08d4503fe24ba0dac003089614d427e81b5251625ec2578239253a164439896a3146243ac6f642399ec63f4c0a9903a836b000c2258535032a00e427e823904d606d211cd62f029e0544acc802d2686036494e91d700f906d60988003089614d427e8941078a4a744738238832b06d41428025121a16342c481310006094422585350d2613f4173951b07060df4ac79599047640b40ca86df253a5e1a0dac025121a16342c4813104a21a4c34f800309fa1c5cc2996bb0b8e172c4a0928b25560aec1be81b4850b24342c6858902620944349800309fa10f41429853227a451c4a085710e9d0a162448131000613f41428ebb0e6234041e2840112810a16098844b0a6a13f494e8f630476065425c42518d3e5802125d14130a617e2123d7150ac21c5211ccde71c0208a60a1823a843f3d64a56902d079e3f943ee41bb804a55940a7841a836b3aec8c186870ae10696c298940833b0df4acc419589fa131c17b8a5882df14c429a8bb881e312049818677116902be098928b2442287a056d28b2442486cbfd81c68127050c2858e008073000c01c80ad015e14d4049819d03762a52049c0ad000602bc8d3853500722a5c2258a9901260444036858f153e18fc27d8a9a812702b400180af0a6a112c2c184fd099e469c54c8a970c062a1c0a18a8d007228440b78a93098e03c48ba8a89032a0944aae8a75153e024c27d8e9b153659fc33c84370966075c9724195815a000c057853511da112a078c8fb0b1e16748458a9e815f03c410f80ad036a000c08f80af150e23b40a18a93089607fcb7d8ce302cd03c605780ad0072000c27e80f12e2a4afc0ca40f1800600940569389015e2a1c0a18a93098e087ca398a8d09fa06941bf8fbd0e5e00e48d38a971532180c11483a301e20b9c2cd8a9b1f3e196418291c084534e247e587af29ae454433c842b2c6e373a0d2ceed1efe25040ff81a52516092c225421f8072530a0dac0ad0e2e15f49c840af80722842056c039142202b400189230072178c09884fd150e112c0a181ff1dda450478840ad8072178c098800309fa02bc5478a871422050ca1e8eed0b1e053c0a891410159065600184fd029e4504033929e815b4a7c2fc8019018e161405640af800614c45474039804a000c27e80390a62065449189070b0e085469e8dbd0fae49ec25a977f0b1e122454d8ae3036a5814a1a9303015e071ca9c81ef2f923eac2058ae10e923f94c048ae8815f014405741b5800613f42c38c9d042a5ffc9458940832b000c01c85350b16065427a932d09d60f0c2254195999a469c54c8003007214d40ca82150895065600180390a6a112c9208195000613f42c58c9d007249ec54d8495036a070632c8a96836b38140b28f82832b000c01c91a70b1614d427e814302ba056c3fc8901155a2abc10a8dbd24f612d41fa8a9b092a492c32c8e2082e3190c809416f8e561cbc5574039919600e454641398cf24a9201cc7170072457c0b7803902e2232c09c84af003a000c27e80e922fa19e41758195307208e20cac9412516075c74c94e31f8a10cc6968fcc82df00e40b8800309fa232c07484af0e2e457c099816f128105c600184fd119645f42579241005a006401789fb252a19e4952816f85d644d2074c14f05ce05c201cc4af1196000c27e80392c5e4f24b74814f02a23274c2981c3005e5ee406c80db0eba56648a9842b1e7d00e6012837d153604e425788cb00725acc0b78101283603a42c3928b2496072a074c139095e2a6c01c9431248205bc0038fd711965acca0d977f0202093c7c78941032a03a44718a7f0d462a120b7c24f1f1e36f47e7848d13a103a64f194931f4e06d41528e9880732a5c25782e5150e04e400180392516075c9258e99265a3f14a7197ff074e10cc56e83e3177100e609c84af02de3e3c172803905463dfc0cb8e0101d2065415c82b11d323e9c04a82290f4e1f541234195895e250409c88cb0e2e4c3c95e91732c0a55cc0e08fc51d3210cc3e68fcc82df0b94ab2816e807300d489a8e01007200dc7c782b51d3105c600c893482df4aac4a0845127b504e60018143150d03160a1813908425474804924b02a601861278eed1e4e050c210400380062a44010c735000605bc8bc87350e9e0084546806108960654543865715361234b9f8a9902e22a7c0628657043e2a5cb3a8a8e832b14ec10f8a8e82e31ca43518e7922c20d4c2c7859515124dcc549406180422a1c39a874f0cae5e24b9c8a9b153e1ca41d886a300c105be00188cb00410186b9f8a988043009454387350e9e195c50880212e7e2a6454b860300c204c454785e302de2a34327844b03fe14ec6f38f1106fe4544b1d827508aa3bb499181e51e0226b40d1800082df13a47bb853b0982112c549926526465fb2030d73915362a5cb9f8a99142257ec96c844b151a1234030938107460a2454f833d1d2a530a030d2d9142222cc19e8a891926530a010c0250e6a1d3c20083fb25162844543973f07de2a6454b83c1051a1cb430193810bc60004188837f2366) (q (ReplayFast.packedGroup 6 0x2c01280ad0156506c23a840b252a5f2420d40ab804a000c27e800b0056025c05582e506fa02443a78709081a39cc9a380db0d323a92055d6b3015502ee48c8e00815b025c015800b000613f40a880db0157506c739409780160154055800309fa4a54be480968157000c27e80ab00aa19e49529605011502ae0a7802f02710156012838300a9024e055961304e90156a8d805501764cb4095924119ca5364062800309fa162c64e802b007255a4be187f5015a024c7b840bb817600940ca83fb018a015400184fd0b16327401580390e2e0e0c7b89391012735144e885350125065602a84eb2ee2333402a84eb2ee204a42c593270772065402a858b09d64c9c3a782250e121c34062802b0016009438b838301760404974924109765acc4fd82b1047d065602a858b0e9e089439987090e1a031400184fd1ce6103406e80cb229602ac11f82b122e20bc2062c0550b1607ca02ac055250e0312083c231045e587c8aa40c580aa000c27e88b30375025e0a7808b8836009202ac09701160154088800309fa041c27b97150189041e00184fd2dd20154088808b018b00ac00184fd08964a7429a8fd3028628940ff84af2075025e045802b00aa044401c800309fa025c05d844b253a14d403e40bbaa3655a2055c1950e6619043a7409781f2075a045c055033a009202ac02b000613f402a857d0b8e094401280550afa0df4048809700620074209808b0f1d025e01580550afa451c3a78025000613f4b5d85c706fa002cba387bd01e2025c92584f1080d025e00184fd01e200ac02a857d228e1d3c2e3802506fa460c37386a100165d1c3de81ef0cae1c5c3ae96bb0b96163c01c808b080e4a2ca8d8097089614d46f68a37145628e4512860309d9025e30b85351bda29bc52a848d0db9022e01591470e9e009400184fd30a60fec20d4055800613f4012802b0e2e015438584cb0e9e171cb5d837d101e460a02ac025008e000c27e802b00aa5f0c2bb871706fa1d7c9ca867d2862460c6984055a64e13d40968027000613f401591470b8e5aec8bc97c30115011e88093272c2213d2015c00b0072000c27e977f0056161c2c1813100aa4a2c4bd80471d761e2c32b83ef08020fec04b94ad17d21e145b740978262017404b8bad177a14c41d38f54812f180c3c28b650dd62d9a02ec23b0fba097c0a18f9f1f363e6474793711f39016e09880c4808f00ac00184fd00aa25ec94585830b0e15ec00580470b1e179cb3f81d7226a00749db813100b6288c11487ee80b728ac5d1943d16c9011e0128055008e10041c185fc808f00ac02d800309fa01544bd80710b06161c098977f0072017406c820f04ea17f424484b307d21da410f80c500ce52b43ee86df0cba011a033c91b04f63ce427f8a4280bb1d3c384802b0eba01542bd800b00ba12cc25084b5226a005c00e89830f82484202ec74f0e1200ac3ae802500aa15ec00585fd06fe085c89b809103ae589400e8d2d1d49016e943805580aa000c27e80250e62340401585830b0e02aa02ac02b0b06161c098800309fa025c0d2809700b600ac2bd85830b0e5dfc01285fd096612841be8131000613f402a805d07b501562f995690262002c01c800309fa019c142805508161b7c05d9295029d019e2f980252ad2122409880390cae1d241f98067295a08ec3ee902d0dbe0f3c1da8ce880cf002c01c800309fa1c5c6f1819903c202ec9e4856102a2019c4ac839f286200040d88eab05461f8423983d308da0dd205dd4a90582141c27f8eec812f00ac2c18587004a000c27e91410155016e0128383000613f4005802b012e160c2f383ad00b603c420340978af613f44d3875d2efe17f425984a103f617ccb5c4055826242143ee8de921de3cea015c1f3036a12bc2fc85ff000613f493d802504965dfc38b802b0e9244cc04b956906fa02441358283272200941be800309fa50c492e93970262071c0c280bb1ee200e400180251a8a0af402a89030126097c1a9853118d902ee01c80031ee23514083814304f237ba04bc1b5095e17fc00184fd04961c5c3af928500a22502015c1b5005612bc2ff84b5000613f4bbf800b00721c5c3a792a50e160a3427a83bf2ad202ec04b87808177262405d835504fe371413e8ec284ff09fc1b0428d800613f4125800b2ae625020dac1b5095e17e42c785ff096a000c27e824b2efe00e438b8071251650d495584011bea5ffc9c8800f818a35140079540850b55a42eb402b895e17fc25a801d226a000c27e824b00560ee4b0289408057007425785ff096a44d400184fd036a00ac205828308261254b024283800613f4125894084d712bc2ff84b50bf249ec01285b71a22022a0dac4af0bfe000c27e824b036a0fa41ee802f003a0e64a6d894083e75f0c12741b5aefe000c27e80f107b612842fb419584ea037477740c5a95208ec3ee94ad04be0a0a007d43d13ad002e3278717001e002c7cb81f28017003c945800309fa06d4c29844b0a6a065401c826b03d2002c06381ef255644d46f6801b2a3628941398a37018a46a2005c1b5001e09ac945800309fa002c75d83fb0ae211f4a4785c88017171cbf193d30b9e15fc0eb847d001507a60f4985884d7003c94581b5000613f42c681c90396078c14780f70ae2075c75d85ac801f000c27e81b530a61c5c007894124c2) (ReplayFast.packedGroup 6 0x1bdc90796b912d20dba03bc0d700622c740c8805d00ee035c0538031168a2d6ca9283a3074e1fec5dc408b832200c434c966f01ae064402e8699163a01deb3c80a70322196ca9286f507461fecb70405d84d21f8c34c82ee8063035c018805d068628f4048917100ed008e2da8c57030a144c0114077811600c402e873f1a5201dcb6b408b889600c4048805d22e201dc435808b0a7e1d1a045d1710b161994a5d8d1880ef00c402e80770cca2fe203bc8c10f22112c018805d176648f45fc403183220cfc018833b16f100c6045809100ba419403b809900620c1a04cc07700ba41940488099025604a44f3851303420e2ca0e8c4521320b749f3409981224b1403b40938cd2199454d407780ee19940489171036501de39f831d00ba02448328093253a171c86a844b0b161c74b648c9d22ba433c7da915b0912100c0ac80768127132c62b818503be13e44f3409180ba064415196690322024422582a32da2242cb7040918126064415180910cca035c04bd66f2dc21bd4b2d40938fc6064406b833f0126196c90382451589024e64f8c8d190e2b3437a409183220a8c54d866901ae0cfc6478ca10dea322202ec19105461cfc02e86570cca035c187854080bb0244225805d0e8e23043c8819105461cfc19f80d72cb61bd45c887190b164e5491e854081230644045c2a32c7d017629f844a80b7129c7bd4047868223a2020c08d011e033c0688f3e807337943b94017802e016a014c71900420efc014955b052600b401381150c1900a601083bf004a00e4020819115b600a49bf812d021e04349be85a2805300a456d8025007201040c88021077e0ee42be805d008e00cc08385a280bb009401c804103222b6c96c8a7d0b45011e0168021077e094a014cadb00420efc014802700b9010634c930f0a8601042be938902223f04023810f26fa562a020c08b007223b401083bf0772150c96c84c900820a6452b8c010e221c241b1833526465c8a020c021004a0efc1dc92d900820184662408b80721a6401083bf0e324c3c3af805b13d6562a020ca71067a31e201cc8ed004a00841df83b90746150c96c84c900fa162cbb896b5025200e4045833901220104a09409181220104be34091aa4a019c0848b868117009401083a301165f1ca0995251735022e010802500fa162cb5a83bf07724b64501804193ce4264020407dabda015605392a6804b150c02a947880431feca768543272e008402b92d908260182010c02128f21274b4f875d25b253b43fd9457057609dc8fc80210a864e5c20980250a4e4edc21587cd00fa1482012d457198a022c01281012495008696c849d29da47e42a184fd00420b9c172867b24965a94205408b862e2fcc6e68ad70306308a03ec0cb1135019e018804080b700a402d40418d32184c02040618d32094c1198041852e010202ec12d26fe016e3ae82532bad010634692050d2100e601996bd02590096662821d063e07f4002901d1ffe38448108eb504f210cc56b400f9ae21d7a005d7830ee2346a001d51b00fa333400184fd00fa003c75d83ef08020fec3c5802b00aa05bc4bd928b001600e4012805d00023bb47b08f391eaa3d5c1dd80810282050c09e80e7086a010423083871842096412e91cc804b009403e800f0056000c27e805b00c20dfc07b820b23060244ad740618e624a2ca7181c32d7607bc89a9747119a0064934405b804a0674007c025000600ac02a816f09fa01f44bd928b00720e0ca728ccd001e538c0b885c704720b6c225825f0b2e62ba007c07d004a03e489a801d000600e4015805502de075c1be8091199a5394943838300c213f44bd928b00e2002c007823901160fa42009703000e016c04b8066811700940018039001600ac02a807d00e24a2c27e897b02de01841be928729ca333407c81d7226a007400780350706022c1f7934707b664347af96b30546024c04bc3cf295a40b43ee865921e1024e0008f612b1e0262045c025000600e4005802b00aa01f4038928b09fa25ec0b7806106fa4a1ca728ccd01f2075c89a801d001e0e0c045400f89fa163c078941f2776003c02e8f65054600047768f611eaa3d5c7a782c92885022e02e958f0895018634a807d0116195c75d82eb226a006c139801d000600ac02a816f05ce13f44bd924b00c200e438b942307d2024c32e94ad22e6171c3bf90e88127009403e8003005601540b782e709fa25ec92580610116195c75d87170fba45cc2e382db070608e2045c003005601540b784fd00fa25ec04581430cf23f52045c48f0cf2000c015805502de00e41738d4520bd01f601280ab0e92025c02a802b001600e4001871700fa112c0b780ad01262fac5b78be901162eaa056cb67177a2e8c0458bbe8127000c005802b012e112c0498b6516e23a145b940938006002c01580970156195c225809317e22eb40d485f50795024e0018025028600ac02a816f0016025c01c80ab0cae112c27e860304be336c5d780ad10f621149d9943f28fe0e8c08f8a2b01260e0c0b840ad84be44143fe88872e0a0c2c48b909b1765022e0a1825f091a3f3cc20908880fb01f402a956527b6000c27e800b0056025cb818151011501f600184fd004a002c01580972e060544969827501560f9c02a80390706506c23b816f1ee2142c03e80bb058102ae04b80550056))))) (q (q (q (ReplayFast.packedGroup 6 0x249408488ee810b021404c40878062482c3f189608103021c04093848107020c0438096813324dc018819112b5025e4a1934b129d010e09a9390806300c449b8047008625aa03bc8df12d1010e018804300ee24dc042c33f124101de04b88cb013201dc38b8085015a1cc4b6a839f053202ec1958ea2815b02b403b80c500f25e52062c0770132021405dc633304a1a0c52e408580ee0204043808505323b42056c09900ee18cc055c06726750266084809680ef01dc04bc93701170ce44984077811601dc04e80a300fe024e9be829906020ccc1b6841e811702a4041808701161a74740948b12e2024c4e489af138e157c2ca886311ae55ec4bc409392b6020c0438081012627a45dc934b074e4e32049c94f0106021c040855f0b2a2184431883911ae10ec1d389b32af625f2045c0a90116024c0568097010e02040558835013102b603b809d0146112c03f8083010a4df434c89d505321c4418090db2c9a3fcc19983b7133e3f842ec8ff48127020c04389f5137a28344f6855f0b2a218c46b957b1321022e03b80ad0152160405d808b137a0424049408b8152020c0428109126e022c1578ff28117123404540bba1b65c0c41940ad8212025a04cd359013102ae05589b70672268a055c85b0106021c2af89708133022c4d7409788d226e2049c3391351022e19c899880ef06e4be14031806225ac02ec5530005010e155939c8063112c018896b129e000c043854b12920f8c496403192d6000c38b8031055645cc225854b11d2020c04081ff024606b43e78849275a2522018c943055625d2011c05d004601dc06b8191171e06440498b90804701dc29b819100ba010cb5b844b11722144053807700ba0644018808b0046025c59896fb1679025e0538191004622ec42e88b900ee017402f8097181d017e9aa805f21f5025e05381910046214403b805d2df62e52045c0a703222b6c6274077808601740c88b9280bb010c0458b6901160644053805d00ee008c2258b6b040a2532045c44b014e064402e80770086035c018808b012e2e9443588b90ffa214404c82990155025e045804301ae2e9403b80a702da022c0c8805d0046035c9aa8ba681171c8c0c880a700ba01dc0118043012e21ac45c87fd015a0a64045809902da02ec4b781b2817721ac45c91052d221a22056c09710d622e44288191014e017403b80310157008cb7d8b2281330ccc19a834705f25102011d6bd0045025e391805d008600c404b814516ae199461d40978e46029c02e858b0e32010c0458f2b1799022e332848d0e86230c43b853f26dd01de021807706722dfa03bc33916c2029c02e8043032201dc33291712a5901de5c1886b117221442c5873f063a327410281432df6342c7db812507ee047c8058b8080bb010c06b805d0cd201dc2548ad1014e035c0188b1d0cca196c04582990212025c87a88bb108e12fc45c872105220be419a8ba72ece112a04bccb70a3a32e2045c33901ae19a455c40778cca19a432d865700ee022c04985d4811701dc19c8abc80ef01dc1d3808b014e042404983a7012e2aa467f93eb1a0d024e39082550a5e468a045c031169a1e4c53d407781ae06440188bb9012621ac45c910515c6025c03b808a812f14740d9409399be338428e8b4a81172d4c1878b4e80bb010c02e4077966a5a445a5405d8672035c05381910896025c02e8b7b174a04245d393550b42017e0b6841113a90176b6987431172441406b80a703221bd45da95c716ce0424b488bc306be25a40554043832200c402e807700be022c04c80430fc602b404992151172441405d8b1f2b8e11ac5b340bb8dea112a049c05d00ee017c045809900861f8c04940ad88962fe46a78bc2813354941d38bc31772064469b88b9220a029c5b3834f300e5b845db81092b8d010e045805f00ee017406a80d700864ffc17e40438896010c61386f50cd22aba021c9612db22ef437a85390eaa19a48ca9107117622e443e88470ffa0ea427080430dfa131426191592ed2538411387868117029c01880290ff653041d195251651017e0c880a70062017c01487fb29820e8ca928b3e80bf01dc02e819100be329464886f50cb6199465587e31959017e02f81911721017e03b8191074e549402f81b30fc62e6a02fc6650dea485402f88c080ef064402e80d7014e00c403b8c8b190a2cec6058029190214e48ca88b9220a022c62a8caf2372601c2c78c83296e321c32d942f1589022e34c8109190616540df87112ed901de06b803100ee00a458e40778896017406b803100ee2ecc0c880a701ae022c04c8cb71836196c1a78f850b2a32cc084833918c5026606b80a70a72465445d88b9118621748828877013230844bb8979015a30742ca950328564c449c5923f2bea1ab40ec8202815b042419c8bfc813314e48ca88b9220a029c06b834f300e0ce45d3810916f5022e5a48b3316820d3c29c95c10b1e16545a184d126ee2ce203bc0d70322596c3f1844b00ba035c0538bb301261a6430592151172441403b8595037e5be203bc33916ca0d3c8c796070b1e1a84a5b89b518c901762258191011601dc02e80990322035c04880ab8e7e537c2a097a3187502660c880d7011601dc04880a70e7e01746648b8f29be15043a188c10f220ce45bd96e305321b6c35088312d71024635b912523a6) (q (ReplayFast.packedGroup 6 0x231440a88c10f222e541bd83392cda0d1c5c088ad0db5016e5ed8a9301c6577c5188b9512a20f4420b944d118a205402d81f7041a084c1bd83392cda0d1c28b8b8080b7038c1e895df1462129c36a805b0a9a138c17740e397b603560c88bd481a32edc4788bd4817302e45ea80d1172a000c2a580e30aa6112c5b58bc502862edc3988d0115261b5433381a901aa2e9a071cb6b152619dc3a680c517ad035622580030a562544398875106fa3b4c3bc974712fe07bca1881ff23c228c2068ca930e620de4bc78b6b0cee2f5c3c5825f062a0012067c341146100ae2a9802b074103163c58182817315440018b952cda1c5c1a08ad3146102de286971481631afc6b84073ae4204c2031d02902c2434201bc03705ce4ef40318621054640a4172928b1db6075c89a90b500963d2c0b0933321a21e9c1ff83ed104a432c08c90be80c74a2c151837900c640a476d82e5226a00640258f4b02c2054c975933321a23edc3d483ff24761f44865820921a9018e01b82e70f3d00de17388fd0ea251dc00187350a5600dc03183852ad20b941a3800500e628143ab9287226a012c05b80b1153502de13d8fff1f12054c78d40738006154c3a8873500c60e141a382df05ca00dc001852b0e1251dc47e82e7016e021c00482e711fa51dc3a887350e1200dc03182e505be543c05b9569000a000cc55827d03f60adc15a8e111b9237dc0398e4103a2039472880b90dae39241f283f11c8e18f472240b99a2a050c62640b7aad2001431280b7315609f40fd82b700e6394205bc1c1153502c60e08087955e2c445768aff02860e942cb86fd10ad018e3a882e5006e021c03182b70e1251dc47e82df05ce07ecb274063a8ee55a417398ab00c5021e04380370ea21cd4001947711fa1c5c17382a307f2543cab4928924420ffc2a8875707da0b7c0588699016d02c600281e922a21b4c02980b10fba3c6c7a18a191e8102de1c08005003e082c8b998df0b8e0b0c22e96432152414485990bd04f63c2a058c325216e3b7486692a92181021e94594772ad2021c15a98aa810f0b9ca3b803700c72a6c54b8659153100de01b80b9016e1d4439a950f262e5b7201bc00928ee02e4ab480050162393c05b87510e6a543c7db8063000623f417382a31db600dc07182e505be0e048558087058a07743ab80c5032e082c04a8ac30f46117419340c59db64a648a890d50da6014c86c83df07ca11c4b2a91e68173002400180b707f242d43a887352a1e3edc0319477054655a4944922125160ffc00290531e964fdc76d83ed2196089c08290bf263e0e1c92740b78ea21cd4a878fb720520b9405b91350096054c7a540b78ea21cd4a8797d281630b9472794772ad21d44386873505ce543c7db81552fa63d2c1c09869155e62ac0fd84df2642127c60240998e620c6c045c08b00da1cdcab48005070a03f43988701013202dc05c875f12ea15fc05882e70f3e0312058c0b1049e013c5f98a6304be286c76240c58e621cdc33d95748173026404587372ad20e1404387310e021d7432380b90f3e4504c3440b985c61b8c3bd85bf13b502de07e8737010e1cc4380870b159e45cc8a0864730d21e7c5058fe713150266398809881171cdcab48385010e1cc4045820f22823eec3cf867b30d202665ba819116dd022e39b9569000a1cc438d808b0b1e1dec3508099016e0b9c05c80c5187e36fc62040c5818a2bfc69d866b1b7d03160c18a9b0cbe36fa05dcd3315fa097c61e40b9816e1cdcab4808b070a0b9c39b8731000a02640c881f722821e7c33d9869186a253461540b78116163c3bd82d1070a03f435b82f081332fcc3f9844d0b220262045c73101722a7439b87312ad2001405c838503ee022c05680b704be2dd205cc737070a07dc05688f5089502de398873717e604bc4a68bd6815b55a45e580051522097c5b44099985e060c578408b8e6e0b9c04c8191015a022c68640ad813207dc39b80ad11ea30cc57981831a3d02b604c819105ce07dc39b894d011634ca04cc2e70e621cdc0458bf2812f435431390bc81171cc439b879f0cf6022c86a83672275022e39887370f3e19ec86a876d00a5021eb5f9486810b11dcb92408386c605f40e281c71f7e50441994081853249ca03fc58d0d2e223c09a83bc808f04dc30f887126d900c61bf821c8013025c0048031013201fc02388bb0e461d0c32f89610cca022c468892706be26d4b1c89fe80ff020447f4009810223fc040804711a2026403f834f2c0e020c02388bb013200c487f88110ffe002405c80b70d5e225c8fd82670616056c1bd40838062011c45d808280ff00c402388bb010201fc4b080839a6e243a03fc081153600c402388bb0e461d0c32b808100fe1a544d8891c8103011c45d80310102020c39187430cd227fc0188099008e22ec04187230e8619a490589610c16022c4689607067e1a849af89268107020c01880471176482c4b08991010e5c744c0886b130d020e0408031008e22ec33592f9242a265a040c031008e22ec04092f91259020604081b30061020601880471176482c4b0807f1849011e042808b0102217404c8379006223b40fc8047005204244a4805f129d0206040808510ba24f4041807f0136022e0458098810302044ad4097867e0262040c8370102217404c8339133a020c04c833f0682) (ReplayFast.packedGroup 6 0x1fa00fc01f015501de046808f25ed018617f937a803f01dc00f804d809a0264177404d832e026439f82a30d32042414c835f01120aeca10867b0fda0c5cc5a83ad213a3b6c00282bf04564b0c727804d1f2e0182044c089013a028c049818102fa107a00fc01f00460264a0940778132022c35b85650eea07d49eb806f0132007c011969280df042403b401f811602ac03780d5003e161c9c8809918d61cfc18e856a803f161c9c8809918d61cfc00f831d1a0219cc6bb40d58156035400f809900de0bcc05580d501ae0474460879124aa1a8497e82dd1a9216c4b018e90823b3aa43a387430a5626342f740d780de047200fc01f2b510356037813d01aa0474332809901ae051208ec0992d8d035604c969280df02ac04587f10b0e01b404c8cfd0d6e159475b869500de1dd4b5c85b7278e24cc109880c80df1614256866d0caa1a9c0378f7a8157029c04c92a681171c04045813f0132035405597af2b09035609f80990116035408e87370e7205040a2d6932cb633b4b6841418cae06ac3f6413f81aa0474045806d0e6e1ce43988bf318122ec409f8141028a195c272879e828b2ec45f68909110a1fac08c8a9d14c60a020a0c7310e6e2fcc5f68b750e360b9c055879f17160bec24c413f8e622e7c19c8b8b015659c209ec0992dc104763988bc11776022c04c80a70b0e1c049c896e081ab022c3808a148117035404580231775022e06a802301161cdc38d811d027a1b543a288c10f221fb4225923d175504f606a8023011604f404c8bd517320ce45c282072b4d04f6398871b0e8a22ec42e8bdf027a1a542a0413d8e721c240d98bc90d6e0f1a08ec0d501321a5c08e802301161ce438d813d0e8a22ec461884710ba21dcb1084e1074604fc5e4834d254d04fe06a802317a904f606a802317bd04be00b96b0823b1c2438586530eda4d8a06ac08b0e622f0406a8541023a1cc439b8bf3023255a400282e7062d047639c8731179e2a7439b8bf3023a2ec45f686030cba336a08ec731165a1cdc5f98a9d025e112c42f869b0e721cc45e787090d6e04fa06ac7310e6e2fcc54e8bc10e722f3c22587090cc20354596811d176204f442f88a50db61a8434b813f8ca61a2c99c8bda827b2a745f9812f90fe55ac5f6411d9d0a2fb206ac731153a1cdc5f9866108962f0439c8bcf16ea022c38d80ab17da2e2c17d84bf0c063a1445f86ff1762168c4518e8681571c24386935d0ede4d7a045c7390e620d7200bc0170e6e1b143bb837f1ce2005c39b86c50eee0dfc1b28099011608442d1408b8e6e1b143bb8365290204fca4f8f48802f035408e808b09ca1e7c00b8ee901322fcc08c8004802f02646d4812d01564e4400b8ed2825b093c14d408b823a035433d8eb705d6202c045836527f1022e0458564823b0c6c06ac73101aa0d94b5f8ed281e30c6473240d58e62521c769409981e202641058369061902a60e394b30395026604c80f10e7e02a42c6926119ea0c6c24340a9847a0266054809881571ce41c1808a813f5a9c3bc409981e2026434c809f01aa111c56186cb084a1ddc277877a813f03c4108869905be027c02795d70b1a02ac06f40a986ca4fe407880d5158602a4055c0cb272256bc3808703023902a607880ab014602a406a8ac301321d74095812c823b1dd423e811c825b019c09740ab81e20d9404c88950b1a04b40e180ab009d04be2128032825b03c404c8365112a1634bec812baaca013a078c0f1196a064496e409f87020e0c9778ed30e72022a04cc1910132027cac540f18322562a04fc581025617042df80f1013e1a64a1b82252b5e283c3bb409f8256027c11e40f18256027c172823c813f16042e085bf0b7601b407884230d2e4984366914d01be027c22b412b813204ac09780c7031e04ac096812f047a04e60638e97158504be0968e97141e372c3bd870b159e56ba096c4270e7a31f2095c1912b1602661b296bf2c561cfc18d80990fed04963bb934d0ee9044e0898a8a82332dd412f8a9c80eb01d47214117908a1cbc0a187fd10a25104b808508822b164425c4113ab862d8a088cb6904be2f2a004c0092b2d030600487b881630024060406380121ec2013c00910f100460088115022e0f6427e810b0032018c2888543004d018e02c86311e96103489b806280b302c46d24027822a045c1ec81490226042c01396452bc6151c02c86832bb240ac3ad8d7107664e7cb564059822e591400883d909fa044c01780190222432c7fd90bf218a435402c85591db6119c945842d311d04460048117022a040c00c802d080618ec31880051b3e368c6af8da104a6361407582488023195c1ec873b005a044400892c882230524013902a821f0e14a1880fd24bd041e34c824d09265ae2078caab04b5039ec378bf281ab4bbc18440d18ec2016a003c0071a45033e001831480b7016c5ec8bdd00b6033c94b8bda819f0354b0680cf01a2035c69340d18e7e48e4b6f80d7062e0342067c0cf2cd9034661a8d2503062bd2067c96917b102e61b296bf13d5016e5ee80b917b62a4c33580e3172a016c5d380e70896105c58280cf09122e9c5ed89510b0e56a418f80d1178a15342ff952b16d5039e24695612cda14e42998bb700522f1202dc0e317b62a4c335805b01ce1d1c4358539178a4b645db40e7972a2f6c549866b040a))) (q (ReplayFast.packedGroup 6 0x1c5c1d940599abe36043ad87190eb202540af81eb001e042c039403f9b021d6c3ac8d5f012a057c966800e806f1c5c01b9235006e027438b803b0e3202a406b803d842a1b441964037807a00dc04e87030eb204746d497df01be02fc06a87ec807b00dc38b803b00f600f418d80db01b21c6400f875b070a07d40f680a901563a44b9084a7025500de01f807b006e00f61c1820b015100de01b8135023a016201bc03f00f6027401e811d006e0e140f88094807f1c5c04e803f14c604d403182f500ca0c6c04f40bf813a00ec3ad87170e320f5cb328479090a5b3a04fc0371b0203046af4065826a1c5c032403f8e2e027404f813500c60bd401f806587064ef46d4403f813a018c06f871700761d6c38c803f0a561f5c1ae403f813e04d438b809d00761d6c38c80df017e2414ab292ab27b6340c0a6806523e600fa05fc03b0eb61c5c38c8d8f1b1a1e7c2aa83d7090a599204fc09d0e2e00ec3ad8719049e00f402c960905c612dc1c1898b2aa24bfc24285551b19027638b803b0eb61c6406480c7019603e407e810101e6554407282eb05ca027c05f8a631afe357404e815f259a35ba05fc7170eb61d640278459277a1d6c3ac8d611b0636dc0af815915de02fc6bc40e581fa03e4063803b0e2e0c7c6c098b702be025496698c081af01ec38187592fbe037c06a82f481571d6c382838503ea07b46d38573015500f638187010e2e50c4b5982f1028200f43cf40d581b6032c25140af8d0a008c3bf40ab8e2e261204fd2ef1586093a04ec71902be05646b586b31ae9025606b8d7680b31c5c12782a6807f35640ac8d6c807700ec127809f2d6650c404a87170e320c6c6c28a6303222eec29e8da5007e02746af82cd0886030407e8d80807f00fc38193c5015500ee01f84fd0eb61c0c38b871900760c6c05794e500b202ae20196ec807702ac22e80db007e0f6404a82e505be33d431084fd0eb61c0c38087170e321d64382831b1b3e357c05483cd10461f240608d810702366c06a8d77251a54540aa898f0e4e11f456f800f02f65814ab9803a81ab02a40cb875b2646052c8e28d7b020607240bb82af1b2d03063ad875902be056400791c51aed02ae04a82e505be33d438b8ac30636357c054820b070a3604980856c81531d6c38b87190eb204c406a409f807e19d401f870124dd025604f8095026a1d6403d8717062e00fc38187010e0a0b3caf0903702f661cc92d96ed0a460046008814a813f00fc38094af0e2e0c5c6cd8095026a1d64c51807b0eb61c0c38397df26ba1ed455a8c130046151c553409580f61c5c18b8719049e36145318a1d0842007cbca82bd069e366a03dd32b11c9019638b8719076635aa01fc71700f619ec01f40638e061d64bef403f80f61c5c3cf813f1b520e0c6c1837d1b5a074c38b80ab17e601ec381875902820a8c16f806301b661342f9964f05ae36ec13b9153139636546b48d8f00ca18a401f80e51b620e5c04a86a50d56355a04ac2c901b613f48f380c1085a21b421585570b7a23246dc4063827e02ac0a082df054636a41c18d8306fa36b40e9807b19ea1d6c38187010e0e1d64561845d013e593c9ae85b904ee454c4e58d951ad202a46c78065058a00fc072819300c635f43d2819b0129050638b8a66827f01ec38b879f3165035ec648d5e815701ec05580d70e32007c38187592fbe593c09f814516522a641228140828b1c6400f80ab00f6035c09f80231b521c0c3ac97df2c9e0ab414c8b8706722e6c1c19045009d04fe0558be881af01ec38b879e815701ec38b879f01561c0c38c801f00f61d64bef964f01ae09dc6ca8719003e1a1c6dd813f027905064e58d8e827f097c58586a3160d04f662586a31891035e38c801f00f602ac38f87030eb25f7c27e87010e0a152416b8db30d1611743508769090636d46d8851f071a14ac06b8741104622ec460882f108e1e4420c91772452345a055c7030e32007c03d87592fbe593c27e865b015636ec3b486d3090611fc6da845d1b6236cc1c680d7104620bc20a843122a635a206bc9f71b6102ae38c801f00f633d427e80ab01ae1a8c5e140ab8eb21c0c350868b0cb61c7c3ad8719015610b447b83a70d7e36bc57783912ae502ae32d8719003e02ac45d96d68157196c3ac87030d421a2c38f8719003e5f7cb27875b10fa02ac15182af055a35a46c7803f04ee365403282c70c5236c423d80d70d462c149d984892a9e0e8c0e6845b31be1b8456c40d78e2e1502055c87d0e2e150438c801f0d460af4abe407b8e06628409e80ab0e061d6403d813f01ae5f7cc6f40d781ba38cc06b9514827f02ac07c889b00f604f409f83ff0a3504fe03d813d015603e427e87010e2e1c1491983e90a3e38cc4c5831700b104f605580f92ad204d427e875b0e021c5c38c87050dde0fec373824f08060fbc292889b00b2471c18f975b070608f40778bf314c647cc78b407b81b60364055875b0e2e1c643ac811d19a2486c945800f00f60eca08ec717063503561d9800e815702ac06a40d79162120c97f40d58e2e04d43ad824f2c1262dc18f8a1d01aa03f40808d8102b205941028d771b4a274428885fa81ab1c0c3ac97df05d902ae09a9569013b1c5c127831b1abe36140028a6304f2064454b4093a4fe09ca023c53b008d0236091860e808f1654023407f8532) (q (ReplayFast.packedGroup 6 0x29cc02281732771016e011800d00ce1a840c880590cd6004c03d80f5242a22e4882805b13a656cca81858f0076108ca7a40678c16063202dc19100b219ac90a88b9220a1c7400683d90e76004c03b860b0ece443435092b123ad0166011800d07b21cec0d3801300f61f4c17380f50c16353469a819d19de443429c82d3017a3182006c1a7002601ec01187d301ea0b9c39f803700b622e48828059001a35340ce919a801b008c07a80130fa601ec39f803700b6230c43b80591172441407185dd091223043c888bb10ba0644335806700763374208800d02361a84ad98c7b1a2627745394067a9a2118c0c44059804603d40d382e700261f4c03d873f006e016c460879129a206443bf92b3031219ac231401381ea008c0d382e70d320644009814b00b253cc03392b3289a22e43fe802317de1a640a5802301ca165c6398c3d1c7e2e0a072c0231791019e01194f30322019c07280e703321d0c4618877033a06ac1a98c1f166e30aa0d5c02318ce2cdc637419d98ee0d4c6244199832219ac55883530339039e011934f1f0a19ac68740e580464a0c6398f8480cf008c6a68ccf1a2634e4246822280b31a640d380130296013c07a802305ce182c39d84d107b2039c07281b50ca261cc32b86a100b2163cad98d4d1896333c69c848d0e4614fc8ae40598c161cec26880e507b20c0c2944013834e013c01186990c1600ec03381b500b21cec1ec96ed30e6195c35086c703324434ad9858f0b2a31cc2a38013055a1a420ccc02301ea2fba02cc03b01ea008c0d382e70d320644a7980591a9a31ec689944d098e0cf453980bf035a14cc69c4059804653cc01d81a705ce1a6430581b9037606ac2ce8059033a1d0cad988bb0d4221740cc40598c420d4c19e80591f0906ee01d81b90046069c17380f5032202fc3bf81bb1a1e31bc33592748377069c05f803b0372008ca7982e70d32182c2638265033a2e0c25887428373008ca7981a705ce1a64305819118063124615944d098e0cf42588a3f017e30f20dac60b05a6475c364824c81eb1a643058099003e1cdc36280f506be1f4c3ef93cf05520f849cb82b2836308f4177412b81ca49c40ba839d02ea0a6409541ad918621dc45c910511762174011803b0efe156c2088f6726621a845008d39199e55c46a640778c1601dc06480d9052a10fa0d5c02313e629820d3c0232825069629c9195118621dc45d885d108e29320c8c023152d029e34c83950575008e0538191017e008a0cccfc921f104de29c8136832306440cc4141828200ea0ccc0232c7e161c0cc419d9582199455f419b8a8e37fa0ccc13505dd0656091947f0a62591a0c9c29902ea1a3c305983481130224319418f8a96000a0c0c0c1007505ee85990af0ab23fda0bbc0032c7d05c60019584801f003c123416f801e0e6a076c00f01d9055600793908297003ca054149801e158a0a3c00f0725051600784908283003c8b9413f801e54f209ac00f272904ae007856e823b003c705410b801e5eca083c00f2f59040600788dc81fb003ca9f40eb801e5312073c00f22910396007871481c72e0c61e91b91a71035e14e82a081ab003c7cb405f90d645fc02f40d18d3e02aa060c00f230d02ae007875e814315fc01d40739982050c610405ba32a316a01dc0ab01825ce401d854b0006326c64b805b0ec201cc607872901a2035434f80d719321a8c32c821b0746277c0508489181a0d1c1a98c590be6609206bc0d100e6035434f80ab0182152c00197390cee182c2b496ed2fbe23e206ac0ab0182152c001803b2e72326c64b80d5192a320c246805b01a200a45c883a70512326433b860b00ce09bcb7640d580e602fc068c0ab0182152c001966c818302ac068855300060302068c00f17aa016c3b080ab00e60304001852b0aa22f14225929d176e5cc45b58143097e14247cb885326ca2e9a060cb9500772f545b5966b00762f6454980d117ba0d3c535833901821a845eb89b517010306453960680772a4c007966b0d3a01cc01d86212ad2197412f80ab01a22f741a78379261e5ecc0608371188a0a645db8ba7020e0e9c350838e818319e483e403b97ae02ac01d974c817f003cbd740ab97aa003c5ed80ab00e6257c01140ab97aa02ac0078bdb0d3201ccbd680228157038c17740a9ae7a4e948df40a18936107204fc6a10d46039a04ec00f24250256050824280f7003c889407394620d045ca807317b603445ee80030aa2154c2a58bb7089602345e2407394620d045ea819117290196309802d053e0bfc03081472c3d018ec37860b19f101660538a6d142e19ac537971d0fc64a4c532403f801e1a7c3af858517bd00f632c81a680770de418a400f99ea003a01bcce719e1003e01f800f006e0e0c054403781fa01ec10c400f807e00dc01e8059032e03f401d871700f60c7cc5b8221040236ac0318d67120a58240078da507d60ff46cf8da301d63bf400282cd22f604d43da40638e2e0c7c031800f1b49018e2e983eb07fa0fdc2f6846f1b4611146ce400f8eb61d640ae81631aee54a4007403d80761c5c38c83830079016601d87170e320fec20183ef08024a2c02c83830da2369202cc717063e27646c98d891b4900fe3ad871900c600fc9458a1e807f1c5c18d803b00b200fa031c71902621d6c38b875900c60c6c00740638e32) (ReplayFast.packedGroup 6 0x38a01ec0550322002e0768299007a1504173800b00fa1824c12833308fe05f44df403d8d320a6407686d5007a01f44f580bd00be027c02780650c1605d42088045277a55b2032c6d5031a08d4494403d81da003401e82e513d62c9c040805f048204ec0c6403d8daa1a64032887d007a01b4208819280cb1b543f3806500be0d7c044818d0f3e02f412090f7009d0196451800d0d320a6404f9733009d00f6076803d007621f442e806d00be586403280e680db00341af8089305a0632032c02901764d2caee816d0896161c99e404590ba03b401e803b053201f4022844b0abe05b49be833303aa1c441b1927105ca037a022c07d10ba03b401e803b2c32039c41b829911da01ec05d80e326964c14022816d0b1e10e419984890a8e0e042fe403d813600f2022d34b2bba068c22580bf00a900f634c829900da18ccaeb80f3021200f402285172b5e0dac3be80de808b0db40c5403d80da18cc34c95d702121b5414c803d24e20114053403d81c603cc048800d05321a64388860b26ba063401e834704c2109c34786a108f2120c36d8ac9114622842959675220a56c4032406d80da0904006835f031a00f4abe887d114601bc116935e80df0a64388928f021201f2036c06f0daa01b2037c241001a1c44305935d031a0d1c86e805e80db1a64020829902ea49c4bef80450156159c199979d05e9004e0428679005601b4037801306f203d2009d29700260372036c0af2c7e004e03680132ebd02be0428679033102160368545002602bc1b691ad015e0db406380d9019a1bb437481250ef61c34042833719ae05e2057c0af0d861c24c5240af9d6e12da04ed28b07f20ffc229406da52e00ae0b982e7027d004e04e802b01c601b4015842d015e022c3f886950d6e004c1a285652d720b9c1b2811c815f1adc01593130d3a03d401593130d3a02bc3f887772176030c18d94cc815f4c4c34e870d2fc22c649b04013885a02bc0ce8012815f1adc67e842d00da18fc045936b0eee0514131836b06520a7c35e827102de06341278189062e4f7a009c06d12d23bac3f880128017002c173917100f90246b188a7c8017069417381a701220b9c03e8109053247f40c68101001a180c34e82e10576575c0d381a5068e0b9c05780a3109a5074bca852720ba0be4005805e8203069c0d282e70202024634e809112dd04060d38299034a0d1c02f91fd031a003412082e70c0604ac225861d00fa21ec0849105247e00ea057c3010ab9002e01d80af0202002c44941a7821606620d2c69d020e06620ced57901150666173807c83230cf406b400d801a2fb204fc00d013d04660068118825b0034096400b801a002a0c6c00d17e506260068a6282e70034be3414b801a12aa09fc00d0b3104f60068ec0826f00342d1412b801a356a093c00d19d5046e00692b482030034bba40f5801a59c2076c00d12d9039e0068bce81cb003461140e3801a2ec206ec00d173d035e0068b8a817b00345ba40bb801a2f02052c00d0ce102660068b14812b00346ab407f801a336203bc00d1a85019e0068c5280cb003467d405f801a2fea02dc00d18a101660068b2c80ab003451d404f801a2a72026c00d156500de18d812e80475ee401d401f899600ea009c699052a1aecb5c400d809a004c173800d0365004e011803728250036009804d017e007c00681910cd65b5c46087910046013c5f78055089647945f4405580462eaa027c0130216013601b80232961007e04c8037189e004c56d801e806f004c01b801f0b1604d40264037802600dc02780d5036100de0278013006e040411e4037806e013e009800d00461cfc14c9569009e04fc17082e705d2507418b9065021201fc3888005007649c40ba935f079202eca6585270d421b9c374817d00be1014199852b068e41746308d12809f004c0cb800d03221cfc3cf867b2dae23043f4804f164e090414c82a305be0ad414082870d720df43d5909c809f1cfc006879f004619ecab48191062e2fa4a44813d306a436201bc0232d25004e0098cc5048200340c8802317d200dc5b74013802600340c880230fa6007c0278be912ba2dbc5f7809b285e2e12027c0130076008c51a87d3003e2eec03d8bef034a112a01fc0dd01ad00de331825f2446482a006c00d006e00fcb8e81b0807f00dc006803f0fc606c201fc037001a064439f803f00aa013c66282ef062e47f41d5867505a616d4b8c4055801a093a01fc00d049e008c0068037003e331401f91fd0d6a0eac33a82d3241a49b438581df296100fe01b800d036100de06a800d0027008c96e400d80461cfca6880f5001a26d43508013007e1f4c04d8055024e00dc3bf879717dd015630580f5001a26d4364803f02ea025449d95650e261c3417f8e7b01da244402a403f801a182c28e8299007e008c1d68a5702124a9ca68860b075a295c14c9271008b0b945a38ac2802700344da86a10c16147407a80230e760f64009812b0ca2195c0d9969d17dd00fe02780a68027042c00694d1013600ec3058023136a1a8407a8065036a5bb432b8bef2b66165401f400d81ea008c0c880130fa601ec006805900b631ec6258d3919e64be429c88bb1186217443b80450bba1224033803b026e4fd40b98a7280cf53440528188808b21744238539085a008c2c788b70076164c09b9229245a)))) (q (q (ReplayFast.packedGroup 6 0xc40fb804f1fb237ac2ec83ff1fa1013e005805b145e000c3a6874b00ba112c0a78151265e5c54502956501b228f40758597105100c600580030e9a1d2c02d8031029e0544b8a8a052282559406c80eb131100c6005805b145e28940a180030e9a0174225852b008e25fc7ec80310b2e03fc51e40498246013a007c047151e199c005804700b62ed4516806316ce050c001874b0e9a017422581ff0a56003c5e18d0112fe45444b9803130b203fc02495090301003e005804700b62ed4516806316ce050c54780030e9a1d2c02e844b03fe14ac2cb93a900be392cac88347177a182c913800f1fb1018e005804700b62ed402e844b1ce22ef4030864d1785018600580471ce22ef45b380c5151d017e023966280b7063c0054059808e5c2202bc00b1cde4d143a68e6502b23f4202ac59f01510146312827b29c22244052404f808e04c433381ff009b002c001874d07063c52024c04702620e0ca1881511bd5011e053800a808b2f2c57f8535010d00de00580050c421b5433c8049006e4d1c1ef83e507da428c84f8075214900f600280d329fe14047b54037a156095c13d8a5b250e411a014ce4b0696305a010c5031795007e00580032faa002c33c858b0b060094001821d00421d4c3858029003e0fec13688e502a100a6005858b02ed0086067800a803f4e8c589801f0016033c0058003225e1bbcb78401f89e60194a6c8021006e094c014801e806f13dc01b8ccd081d00de005867909e6546c3ae8b1329b20084c4184f7004a000c16591af1062101c20983da8043002c0128003003a4c9c3ae951b077e13dc025805700a24a9415d8679059649144188d52803f05c4005401181b24662006c5970c89002e0068021001603442c6803c8017002c08d800b064204fc01b801f0ba6004c0088699028216442ed80bc803f007c0738045008e022c076804d0ef20da42f88ac2809b171407680450b862b0a023c00b0236162c005832102aa04fa022c00b064205ca01bc01f0186112a00fc01f0017002c06b803701e9002e00580d680832f2c2ce9414807f3b5c7fc819f1e8900a601682ff22aa08bcc538f6c804b00a4012800d801a04fa019c27b152d0036006813c803f0c8409f40118082112a006c0dd0066112c00880e701aa00fc00f859122e2003406a803f22e201060228540803f002c076801e801b14d42c5800b001a177443a87910082011c25c85db097a007c0478088808f0394026805b0cce48f2020c16d26ea01f201fc0d5002200cc006805906ba039c225812b0176038c8ab884b108e2204438803f00261a5402f963d009e195ca3e403f88961504742848d031a2824b4b805e8023035418d80110fc6063411b8119000900460198059025e0044006807700ce026403f8095048a199c023848d031a5cbca60814a8023002c008879f0cf604b2008c12f0066002c01f875d00da010403186c90d8e506c041943131be024400883d90b1601b439d800d21ce425c90c8529036e051c2ca9737024e05ea01fc00b0c16015401f96bf070a5acc108810f09cd00fe1c080550e7604bc019800b001a01ac06096b301f2071c0e5807d06564c8c0489193028e425c71c8595024d00ce019803f0636066a01fc587026a01ba019c587026a002c17781070d2e01ec0198587026a1d8410a8055018e0204305803f0e1a0bfc137806112ca1c9c04d40618b0e085400585eb28de0cac3db8060807f002c083869700f6161c3b0803300aa512c01f80df094a259206fc587026a5acc04d408181be17e203dc05f0026002c17780131412031a037c00b05dd01862c38215038e4e3c4b240338b0e002c03e814100665f9c1988335003e0b54340803b0112020403789ab2e4100ce03e80610b0e01ec09a800b0e260c04044808f00661edc10a82ee81bf1f5c04d40598016016200fc07d003e13e42c5807d00f6018496f96e480834194c4d80408107082c53b407b80f6020c04440dd801603d2054c0a9218500ee03e806d0075031e061879f0cf60c6c09640c3817e00f2060c0ab01e60ae403540af9f62054c81140a9a19215647fc40a78aa2000a04fc09f155e31343338c46813f027c330865d1891027e54d86591559026e2ab85d08123155c2e6403b8aea00ea044c577007502162bc803a810710a401d40818b5200ea03ec185007501ee26b803a80df136401d406d8b0200ea032c57d007501561058082807f032401f40478cc22baa015c14914bd00860108541001600aa010c00d00be008401d800b026e02fc2258595008e038c2468fe5031a1a6406b86d500aa104499886a100ca22849de85e880cb16548828ea706461daa02ac0e30896123401d8055005202ec095930526b6227a02ac44b0076039c29a96a0808f002c010803b00be04dc03d844b0fa6011c05d4021804203040714021801a017c076842d0042002c06b813702e6160405f844b00aa1a84c3892b10d320a549988429084e019462f80df01ce082c0bf87b7038a00cc05e8129015202ea032c427017e16049d895450271015605f844b091a10b402f86d5001a015405d812b00ca039c29d806d0b1e4424208889f107622ac9de86d880db55c4438886f108e38ba032c52d102d015601480e70a6a205a010c0e3001a017c0c6800b026e02fc225848d1fca0a242cb83a3025600840734045891a) (q (ReplayFast.packedGroup 6 0x55c8118e4923663ec2007c00306290036738800a800f002c47e86d30b3e014c6e680730165000e005800f000e000c7388bad16ca03ec54640038016001c007805d0896011c5d1804d001a2ecc0468a2b0c6a165c25f893900b6000c295874d16ca050c73684b922da534c5bd846510a6216442a835706b2211c42e87c510e605a401380b1107a475424b953100da50fc2ef92a10dae01f464e8f6e801b002c026800f008e001c5d184bf127e0174225805b0006004c39880171a022ebc5b28a8d001a45b4a1e88531456211ca1f811f00561fdcb9580ff0eee1d3416880311bd619843628bac80634a2cbf598de8057002c026800f008e001c5d184bf16ca0174225800d22da21643ca834706ca38fc5bd400d80160034026800f000e016c5b281430e62340400b805d0896000c023858f0bb203fc1be8f74801b002c00780070e622a3402e844b00262ebc5b2804d008e2e8c25f80030972163c07f96a30eea0d1c5bd86a11c7e200c3c886d90cce2eaa003c00b00b6001c3988d010055001e00580070d32013402e844b00621b542468033097e00e40068b77022a050201cc00b009a00cc25f805d089600c424680030a56165cab88871108e5cf402f4033801601742258031091a001c0268047000614ac5e188170c961a845de98710c160b4c1b94031800e011c01882e7177d00c600382e700a100ae0038013017200ac01d803300620e9c5f540338016000c007801700ba112c246805711fa00ac0268047097e0182015c00b00ba016c003802b0026112c0238b6700b22dca018c00b0026013402380030a562efc5c484bf13860bec08b40078016013402e844b001e016c001803100261cc400b8d01009e12fc0198b730286001c01c83a307ee0f7c4e1985d108a1e2c0ed88511ee617648b6403995362cac1278beb186e0e9c7c54007801600c4009803312ce003c02e8007001600c4001800f002e016c3988d01002600cc0268b730286018c02e844b008e00e494583f901de3a4c1f1806c8073002c001800f002e016c3988d0100ae00e2019c00b00b600c43988d01001e005c02e844b0006123401980578cae100c1fe80568067002c018805d08960134027848d097e011c00188fd00660f94c2e805900c312e42c7837d01fd00ce005803100ba112c246804d0e62013c030824f00b63404001803925160fb4c2e878b00b2050cb298fc31f1a3e741d3803280b3002c0098b6f013e06a201cc00b00c21cc402d8d01001e005c02384090072581402c945b04de453a030c00b00b61cc4680800f002e011c00183f907e24a549f48038809f00c401dc04700c22eea018c00b009a01742258047000614ac027803117862efc2cb957110ea1e44547923d0cce2eea018c00b009a12fc018805d009e112c001852b00a2123402f83a72c5241ec423841110e255c42c785970b2200ec830405f97de2dbc2cb84b880a3002c02684bf00ba112c001852b17f22fac5b9859729d258a2018c04f00be0036005804d097e01742258065006228f40068a38809f011c02896630016013c34a8679009a017422580030a5658a401888472c7a28f2032c00b009a0174225804716ce00c45124051801619e434a816b2ad21b54026805d0896003c02d80030a56011c074814115421644263805102862d9c5b78421150e2b1c5b840518016093c02680030a563e447ec8fa1057a0144bc2406380160174225804702620f3c2828a3880c3002c0238945009a0174225800f00b6000c009873100c234045df8b670e9a123454781430cce3f44003d703000d0136005805b009a018c0b58bca80c7002c023805b176a003c5d2804d17922a4402e844b000614ac301865d09d2113c34a812300c50136023805b176a003c5d2804d074e2f22026c00b00ba112c02d800f174a2f342468047176a000c2958067152201341ff83f12e0605445e48667270e39647e3887102b2627a026c00b00b6000c02e844b001e2e94246806700ca2a447388733008e01ac1fc83df0ca24a540a38bc9029e379433380f1009901ae005805b00060174225800f174a12340338a9121c2199c5e44067801614ac1fb83fd21bd0196005805b17962a44330805d0896003c5d2848d00062da40888065046e1e2c5bf835117a1019684683f12101018e0a08a2e801f002c465800f009f002c02e844b00b6011c5e48bbb146a07fc0ca8b6e8093002c009878b03b60012007c00b001e004c023805d05ce44ac22581310d42598c02d8049145e18d451e4049849e016c0ff81230062038478d83831e0500c60ff808d032a2dda007c00b00b6011c02e844b001e2f345df8a3903fe06545b9400f8016011c098805d0896016c001852b001e00c40248667009e07fc0918f071e960d0cb1d915107d60fdc1fe8f431e823d140318b212552243400080a1135a16ac4b98bd080c7048c0ff947f109e46443e2850702cd013e0058e7100ba112c02d8a2f146e585c51e878b03062892024ca110016017422581ff00b62a440ca8a868063002c02e844b00b600c45488a11150e07fc0ca40318016000c3a6805d0896011c098842d00b614ac3338049145e289425f81430062163c416916d1de2214c42a81210bca21cc2ef81f71bd64a2c04e8e9d08220a3c1f181cf1edd00c6005805b145e28940a180030e9a011c098805d0896) (ReplayFast.packedGroup 5 0x42010c13100a2178c0418f06803f01ac001400ba05a08ec1a780c10246016a001c00b007601bc001800b003b027c0a84003804201dc001809900ea0164032826d139a015414581af00520cd2001c0210016009403b8003003a028c136401d817e00e4386935d011d000e010802500de000c01e801f07b600bc00e8133051500f600180210196036c01e805704d900f624084750bfa17dc2c3808a8007030c0129825000500860058025018601dc04f80a5010203e405789e3018a0084001832f00531c3401c402187de019a001c00b000a01bc01480770042024404380a1007a097c2c78003011100860378fa9215a428401090a6818b4a2c07c800b014a027c03b80af00de4b2c9e491b3029a070c0c3808e818700941399687256101960f381f104d900a603b8025153e55a40028bf504be2dda008c01105b242a2012c0650071006e03a801a803f007c01283db256e13342794003800600a2060c003145102f6001811280173cb400540bb80065a3205cc0030cfd02ceba6800a8163000cba2800a815f000cbca40ab80064bb2054c0030b49029e001881e814b000c41840a38006251a050c00310d1027e00188e4813b1e2c005409b8c0a002a04cc0031889025600183488123000c360408f80065612046c0031495022e001910e8113000c609408780063052041c00314250206001983480ff000c524407d8006294203dc003231901e6001983680ef44b4005407580065e72039d641001501c6acc800a80df3be4005406b8aa6002a033d12f00150196399800a80c7154400540618cf2002a02fc003159501760018b9280b7000c5c8405980060dc202bc00304410156001821880a3000c10e404f80062e6a026c0031515011e0018ba0807f000c5b1403b80060bba01cc753001500d60018b78806734245b740318216072c05580a3278500ae0018c30804f152c005401b80064c6a00bc0032d95002600480271c9100260049023002e431c0ad81611f62610c7a240178016005c945800907f21544201854b11fa006c0578f45009660e4b028131226a0434a1c80cb06264f4c02a80228037002c001854b002e4a2c004902325964f240e1803f0896081451440098016000c07b928b244246cc944913503ae3d147d8904d003600d48588157020a431c2a9840307da0874b469837219642e48eb8079070e0014852950704f60022013c00300e2009c8118017043a5a340158003001645ec07e988b03ca06f41ad402b8006009c8118017103d009e005807102ca057c9a290c71e8a152cb7440178016154c0059471218e005c7a296e91f62056c0ae8e492442408a00bc16102c6))) (q (ReplayFast.packedGroup 4 0x425f94eb1ca9000600f8011000200542258003004e39544388847138650fc19f83a3023e2c5c873947500f600ac00489df009212345b24015803e112c2c78003004e004400a801b002f2a7c00980b115360ff4004848d002e042c546401b8036008605e8047013a001200dc021040a006c5fa8183067208dc5c6401b813a01c40398049000a0d1c350801b006500861028b7700e201cc0248b6f068e1a8400dc8132e6500562cb80ac800f03ec5b440018022007c9458001000e4a1c05380f9014a027c01d81c313c6180401840078002000c1ff800925160fe4008801f00964884013806308060fb489a98392e12581405880c901964f4c081810d004609cca1c8377000d00066668011250e004c36a800307fe002494583f9032e007c000809301f2100c002802707da006c37880ab0546010c0368aa100d2412413d904b002a3b1200dc75d017100060089287003e0004009800300f202ec00d80270136078c13a870d0662028401b804480031b5400183ff00124a2c1fc819708060fb40008021203a407c00a8eb480033d0c00080151e8100862258153040a47bc02f40118006018c006801f00060144098802100223c1c054808d0cba3d2c20180b48023000c0108051004e1f7411d844b04be001404e8ee904ea40b4005901b00fe) (q (ReplayFast.packedGroup 3 0x20b4030806b002600dc04b800b0342008c2c880948017001c009800300d6000499180b7105a009cb178151019a053c00c802f001200b405980d904e200dc06d83db00c2014c0028097001a4504b748063001601f4783400d8b2e167404a80850d0e291a004c003004e00040a880070166053c017802d01b209c400c962f00262f2c01b90330121001e0018027003a0006006801f0006009c225800100ba00fc026804f0042060c73682370069000600f8011002a112c0008a87000614ac10285df10de4414abd80168003000c0318001000e03ec5de40078006018c5b340018006009c00080071795000600f80150896) (ReplayFast.packedGroup 2 0x1e000c0008027029e4504b74882d00c601ac00380b300260014004804100461f740548f06801300140018001004e053c017801902a203348a0962f105a01ac00380b3002642a48138087034202a2002c0030002009c0a7802d000e02cc0a880d904e2001400480db005e0f6c00c80cd2c5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39884 : (runProg 6 (evenMask 217) (s39884,get4 s39884 0) p39884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h64 h76 h84 h88 h90 h91 h100 h114 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39884 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,Z7402,(R u1 Z4 1)⟩,⟨Z773,Z4698,Z773,Z773⟩,⟨(R u100 Z1863 100),(R Z5424 u91 91),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2507,Z6760,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3780,Z7610,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z992 u24 24) u28 28),(R Z5070 u84 84),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u71 Z2021 71),Z5598,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2755 117),Z6894,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R (R Z4132 u84 84) u91 91),(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R u121 Z1280 121),(R Z5175 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,Z5793,Z2196,Z2196⟩,⟨(R u121 Z2949 121),Z7064,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z631,(R Z4335 u91 91),Z631,Z631⟩,⟨(R u88 Z1640 88),(R (R Z5332 u26 26) u90 90),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u126 Z2384 126),(R Z6310 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3318,Z7199,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,(R Z7447 u28 28),(R u65 Z25 65)⟩,⟨(R Z809 u76 76),Z4927,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u117 Z1903 117),(R Z5459 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2613,Z6791,Z2613,Z2613⟩⟩,⟨⟨Z289,Z3826,(R Z7734 u28 28),Z289⟩,⟨Z1070,(R (R Z5088 u84 84) u91 91),Z1070,Z1070⟩,⟨(R u100 Z2061 100),Z5635,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2825,Z6919,Z2825,Z2825⟩⟩,⟨⟨(R u12 Z444 12),(R (R Z4191 u26 26) u90 90),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1447,(R (R Z5199 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2237,Z5820,Z2237,Z2237⟩,⟨(R u57 Z3021 57),Z7088,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u30 Z658 30),Z4390,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1706,(R (R Z5351 u26 26) u90 90),Z1706,Z1706⟩,⟨Z2425,(R Z6546 u28 28),Z2425,Z2425⟩,⟨Z3359,Z7224,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,Z7497,(R u1 Z42 1)⟩,⟨Z864,(R Z4961 u91 91),Z864,Z864⟩,⟨Z1955,(R Z5491 u91 91),Z1955,Z1955⟩,⟨Z2649,Z6828,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z317 7),Z3862,(R Z7753 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R Z5112 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z5720,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2859,Z6942,Z2859,Z2859⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4274 u26 26) u90 90),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5258,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2269,Z5851,Z2269,Z2269⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7129 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z696,Z4466,Z696,Z696⟩,⟨(R Z1763 u114 114),(R (R Z5380 u26 26) u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2443,Z6715,Z2443,Z2443⟩,⟨Z3428,Z7266,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3738,Z7563,(R u7 (R u1 Z89 1) 7)⟩,⟨Z932,(R Z5023 u114 114),Z932,Z932⟩,⟨(R u7 Z1984 7),Z5519,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2673,Z6870,Z2673,Z2673⟩⟩,⟨⟨Z334,Z4054,Z7810,Z334⟩,⟨(R u88 Z1212 88),(R (R Z5151 u84 84) u114 114),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5758,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2905,Z7038,Z2905,Z2905⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4295 u26 26) u90 90),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1581,(R (R (R Z5313 u26 26) u90 90) u91 91),Z1581,Z1581⟩,⟨(R (R Z2320 u46 46) u61 61),Z6022,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3211,Z7163,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z725 7),Z4595,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1847 100),(R (R Z5398 u26 26) u90 90),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6738 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3505,Z7295,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3602,Z7407,(R u1 Z13 1)⟩,⟨Z782,Z4724,Z782,Z782⟩,⟨(R u100 Z1867 100),(R Z5429 u91 91),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u57 Z2522 57),Z6765,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3786,Z7623,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R (R (R Z5074 u26 26) u84 84) u90 90),Z1023,Z1023⟩,⟨Z2030,Z5605,Z2030,Z2030⟩,⟨(R u117 Z2764 117),Z6898,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4154 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1361,(R (R Z5181 u84 84) u114 114),Z1361,Z1361⟩,⟨Z2212,Z5799,Z2212,Z2212⟩,⟨(R u121 Z2955 121),Z7073,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z638,(R (R Z4346 u91 91) u114 114),Z638,Z638⟩,⟨(R u1 Z1666 1),(R (R Z5337 u26 26) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2391 126),Z6374,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3326,(R Z7205 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R Z7451 u28 28),(R u65 Z29 65)⟩,⟨(R u1 Z817 1),(R (R Z4939 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1914 117),(R Z5473 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2632,Z6800,Z2632,Z2632⟩⟩,⟨⟨Z293,Z3830,(R Z7738 u28 28),Z293⟩,⟨(R u30 Z1093 30),(R (R Z5093 u84 84) u91 91),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u100 Z2068 100),(R Z5642 u114 114),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2834,Z6925,Z2834,Z2834⟩⟩,⟨⟨Z473,Z4248,Z473,Z473⟩,⟨Z1484,(R (R Z5203 u26 26) u90 90),Z1484,Z1484⟩,⟨Z2241,(R Z5827 u114 114),Z2241,Z2241⟩,⟨(R u57 Z3031 57),Z7092,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u30 Z666 30),Z4411,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1730,(R (R Z5366 u26 26) u90 90),Z1730,Z1730⟩,⟨Z2429,(R Z6562 u28 28),Z2429,Z2429⟩,⟨Z3376,(R Z7248 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,(R Z7523 u28 28),(R u65 Z62 65)⟩,⟨(R Z888 u26 26),Z4982,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1965,(R (R Z5496 u91 91) u114 114),Z1965,Z1965⟩,⟨Z2658,(R Z6843 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z321 71),Z3868,(R Z7760 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R Z5120 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),(R Z5738 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2864 117),Z6957,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z532,(R (R Z4279 u26 26) u90 90),Z532,Z532⟩,⟨Z1554,Z5267,Z1554,Z1554⟩,⟨Z2274,(R Z5856 u114 114),Z2274,Z2274⟩,⟨Z3106,(R Z7134 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R Z703 u94 94),Z4527,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1788 u36 36),(R (R (R Z5384 u26 26) u90 90) u114 114),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2449,(R Z6721 u28 28),Z2449,Z2449⟩,⟨Z3443,Z7275,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3754,(R Z7588 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z941,Z5040,Z941,Z941⟩,⟨(R u7 Z1992 7),Z5544,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2681,Z6880,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4059 u26 26) u90 90),Z7827,(R u7 Z339 7)⟩,⟨(R u88 Z1224 88),(R Z5156 u84 84),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5769,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u88 Z2914 88),Z7046,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z4306 u26 26) u90 90),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1589,(R (R (R Z5318 u26 26) u90 90) u91 91),Z1589,Z1589⟩,⟨Z2332,Z6094,Z2332,Z2332⟩,⟨(R (R Z3234 u61 61) u64 64),Z7172,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),Z4623,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1851 100),(R (R (R Z5403 u26 26) u90 90) u114 114),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2484,Z6745,Z2484,Z2484⟩,⟨Z3512,Z7302,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3615,Z7417,(R u1 Z17 1)⟩,⟨Z798,(R (R (R Z4905 u26 26) u84 84) u90 90),Z798,Z798⟩,⟨Z1871,(R Z5436 u91 91),Z1871,Z1871⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6783 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z247,Z3800,Z7628,Z247⟩,⟨(R Z1049 u53 53),(R (R (R Z5079 u26 26) u84 84) u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2050,Z5616,Z2050,Z2050⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6907 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4170 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),(R Z5186 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2222,(R Z5805 u114 114),Z2222,Z2222⟩,⟨(R u121 Z2962 121),Z7078,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z647,(R Z4359 u91 91),Z647,Z647⟩,⟨(R u65 Z1692 65),(R (R Z5342 u26 26) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2402,(R Z6410 u28 28),Z2402,Z2402⟩,⟨Z3335,Z7212,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3665,Z7470,(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R (R Z4944 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,(R Z5480 u91 91),Z1928,Z1928⟩,⟨Z2640,(R Z6808 u28 28),Z2640,Z2640⟩⟩,⟨⟨Z297,Z3837,(R Z7743 u28 28),Z297⟩,⟨(R u88 Z1106 88),(R (R Z5099 u84 84) u91 91),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2072,Z5708,Z2072,Z2072⟩,⟨Z2850,Z6932,Z2850,Z2850⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4259 u26 26) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5209 u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u12 Z2246 12),Z5837,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u121 Z3045 121),Z7098,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z680,Z4430,Z680,Z680⟩,⟨(R Z1735 u36 36),(R (R Z5371 u26 26) u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2433,Z6646,Z2433,Z2433⟩,⟨Z3384,(R Z7252 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R Z7528 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z913 u84 84) u114 114),Z4990,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1971,(R Z5506 u91 91),Z1971,Z1971⟩,⟨Z2663,(R Z6847 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z326 71),Z3882,(R Z7764 u28 28),(R u71 Z326 71)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5139 u84 84),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R u121 Z2121 121),Z5744,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2869,Z6976,Z2869,Z2869⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R Z4284 u26 26) u90 90),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1564,Z5275,Z1564,Z1564⟩,⟨(R u100 Z2282 100),Z5866,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R Z3119 u128 128),Z7146,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4566 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1792 100),(R (R Z5389 u26 26) u90 90),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2453,Z6727,Z2453,Z2453⟩,⟨Z3472,Z7285,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z141,Z3759,(R Z7592 u28 28),Z141⟩,⟨(R Z966 u84 84),(R Z5045 u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),Z5558,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2691 u36 36),Z6885,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u71 Z362 71),Z4086,Z7849,(R u71 Z362 71)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5163 u84 84),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2180,(R Z5777 u114 114),Z2180,Z2180⟩,⟨(R Z2925 u128 128),Z7051,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z606,(R (R Z4311 u26 26) u90 90),Z606,Z606⟩,⟨(R Z1601 u91 91),(R (R (R Z5322 u26 26) u90 90) u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2342 u125 125),(R Z6130 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3256,Z7188,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z748 71),Z4646,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1855 100),(R (R Z5409 u26 26) u90 90),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2493,Z6750,Z2493,Z2493⟩,⟨Z3521,Z7328,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,Z7422,(R u65 Z21 65)⟩,⟨(R Z805 u76 76),(R Z4918 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1897 u53 53),(R Z5441 u91 91),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6787,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z270,Z3822,Z7632,Z270⟩,⟨(R u117 Z1058 117),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2055 u36 36),Z5627,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6913,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4184 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5194 u26 26) u90 90),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2233,Z5815,Z2233,Z2233⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7083,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z653,Z4379,Z653,Z653⟩,⟨(R u65 Z1700 65),(R (R (R Z5346 u26 26) u90 90) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2409,Z6474,Z2409,Z2409⟩,⟨Z3351,Z7219,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,Z7481,(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R (R Z4949 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5486 u91 91),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2645,Z6815,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z310 7),Z3858,(R Z7749 u28 28),(R u7 Z310 7)⟩,⟨(R u88 Z1118 88),(R Z5104 u84 84),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2076,Z5714,Z2076,Z2076⟩,⟨(R u117 Z2854 117),Z6938,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z493,(R (R Z4269 u26 26) u90 90),Z493,Z493⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5224,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2254,(R Z5842 u114 114),Z2254,Z2254⟩,⟨(R u121 Z3056 121),Z7103,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z687,Z4443,Z687,Z687⟩,⟨(R u100 Z1740 100),(R (R Z5375 u26 26) u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2438,Z6702,Z2438,Z2438⟩,⟨Z3390,(R Z7256 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3724,Z7557,(R u65 Z70 65)⟩,⟨Z921,Z5012,Z921,Z921⟩,⟨Z1975,Z5513,Z1975,Z1975⟩,⟨Z2667,Z6861,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z330 71),(R Z3903 u84 84),(R Z7768 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R Z5147 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z5752,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6997 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z551 12),(R (R (R Z4290 u26 26) u90 90) u114 114),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1572,Z5283,Z1572,Z1572⟩,⟨Z2310,Z5958,Z2310,Z2310⟩,⟨(R u126 Z3204 126),Z7155,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4584,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1799 100),(R (R Z5394 u26 26) u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2463,Z6733,Z2463,Z2463⟩,⟨Z3498,Z7290,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3763,(R Z7596 u28 28),(R Z164 u36 36)⟩,⟨Z973,(R Z5063 u84 84),Z973,Z973⟩,⟨(R u71 Z2013 71),(R Z5575 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u100 Z2709 100),Z6889,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1235,(R Z5169 u84 84),Z1235,Z1235⟩,⟨Z2187,Z5786,Z2187,Z2187⟩,⟨(R u57 Z2945 57),Z7059,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z621,(R Z4327 u91 91),Z621,Z621⟩,⟨Z1606,(R (R Z5327 u26 26) u90 90),Z1606,Z1606⟩,⟨(R Z2347 u125 125),Z6226,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7194,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z764 12),(R Z4674 u114 114),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u100 Z1859 100),(R (R Z5416 u26 26) u90 90),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2503 u128 128),Z6755,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3528,(R Z7357 u28 28),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3577,Z7403,(R u1 Z6 1)⟩,⟨Z774,Z4702,Z774,Z774⟩,⟨(R u100 Z1864 100),(R (R Z5425 u91 91) u114 114),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u57 Z2509 57),Z6761,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3782,Z7614,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z994 u28 28),(R Z5071 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u71 Z2022 71),Z5600,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u117 Z2757 117),Z6895,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z387,(R Z4138 u84 84),Z387,Z387⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5176 u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2198,Z5794,Z2198,Z2198⟩,⟨(R u121 Z2951 121),Z7068,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z632,(R Z4338 u91 91),Z632,Z632⟩,⟨(R u88 Z1649 88),(R (R Z5333 u26 26) u90 90),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u126 Z2386 126),Z6342,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3319,Z7200,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R Z7448 u28 28),(R u65 Z26 65)⟩,⟨(R Z810 u76 76),(R Z4931 u114 114),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u117 Z1905 117),(R Z5462 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2619,(R Z6796 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z290,Z3827,(R Z7735 u28 28),Z290⟩,⟨Z1076,(R (R Z5089 u84 84) u91 91),Z1076,Z1076⟩,⟨(R u100 Z2062 100),Z5636,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2830,Z6920,Z2830,Z2830⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4192 u26 26) u90 90),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u30 Z1450 30),(R (R Z5200 u26 26) u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2238,Z5821,Z2238,Z2238⟩,⟨(R u57 Z3022 57),Z7089,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u30 Z660 30),Z4391,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1712,(R (R Z5363 u26 26) u90 90),Z1712,Z1712⟩,⟨Z2426,(R Z6550 u28 28),Z2426,Z2426⟩,⟨Z3372,Z7225,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3696,Z7499,(R u1 Z43 1)⟩,⟨Z871,Z4969,Z871,Z871⟩,⟨Z1956,(R Z5492 u91 91),Z1956,Z1956⟩,⟨Z2651,(R Z6839 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z318 71),Z3863,(R Z7754 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R Z5114 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2091 57),Z5730,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2860,Z6946,Z2860,Z2860⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4275 u26 26) u90 90),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5260,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u100 Z2270 100),Z5852,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7130 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),Z4514,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1765,(R (R Z5381 u26 26) u90 90),Z1765,Z1765⟩,⟨Z2444,Z6716,Z2444,Z2444⟩,⟨Z3437,Z7267,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3739,Z7564,(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z5031,Z935,Z935⟩,⟨(R u7 Z1986 7),Z5532,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2675,Z6874,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z335 7),Z4056,Z7820,(R u7 Z335 7)⟩,⟨(R u88 Z1217 88),(R Z5152 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5759,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u88 Z2908 88),Z7039,(R u88 Z2908 88),(R u88 Z2908 88)⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4296 u26 26) u90 90),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1582,(R (R (R Z5314 u26 26) u90 90) u91 91),Z1582,Z1582⟩,⟨Z2323,Z6030,Z2323,Z2323⟩,⟨Z3231,Z7167,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z733 71),Z4602,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1848 100),(R (R Z5400 u26 26) u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6739,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3506,Z7298,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3609,Z7409,(R u1 Z14 1)⟩,⟨Z787,Z4726,Z787,Z787⟩,⟨(R u100 Z1868 100),(R Z5432 u91 91),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6775,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3787,Z7624,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R (R (R Z5075 u26 26) u84 84) u90 90),Z1044,Z1044⟩,⟨Z2038,Z5607,Z2038,Z2038⟩,⟨(R (R u117 Z2766 117) u125 125),Z6899,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4162 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1362 u28 28),(R (R Z5182 u84 84) u114 114),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2213,Z5800,Z2213,Z2213⟩,⟨(R u121 Z2956 121),Z7074,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z641,(R Z4350 u91 91),Z641,Z641⟩,⟨(R u1 Z1669 1),(R (R Z5338 u26 26) u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 Z2393 126),Z6382,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3327,Z7207,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z7457,(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R (R Z4941 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1919,(R (R Z5475 u91 91) u114 114),Z1919,Z1919⟩,⟨Z2634,Z6801,Z2634,Z2634⟩⟩,⟨⟨Z294,Z3831,(R Z7739 u28 28),Z294⟩,⟨(R (R Z1099 u24 24) u54 54),(R (R Z5095 u84 84) u91 91),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨(R u100 Z2069 100),Z5646,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2842,Z6926,Z2842,Z2842⟩⟩,⟨⟨Z484,(R (R (R Z4254 u26 26) u90 90) u91 91),Z484,Z484⟩,⟨Z1485,(R (R Z5205 u26 26) u90 90),Z1485,Z1485⟩,⟨Z2242,Z5830,Z2242,Z2242⟩,⟨(R u57 Z3032 57),Z7093,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u30 Z669 30),Z4414,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1731,(R (R (R Z5367 u26 26) u90 90) u114 114),Z1731,Z1731⟩,⟨Z2430,(R Z6566 u28 28),Z2430,Z2430⟩,⟨Z3378,(R Z7249 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,(R Z7524 u28 28),(R u65 Z63 65)⟩,⟨(R Z889 u26 26),(R Z4985 u114 114),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1966,(R (R Z5498 u91 91) u114 114),Z1966,Z1966⟩,⟨Z2660,(R Z6844 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z322 71),Z3875,(R Z7761 u28 28),(R u71 Z322 71)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R Z5121 u84 84) u114 114),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u121 Z2115 121),(R Z5740 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2865 117),(R Z6961 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4280 u26 26) u90 90),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1557,Z5268,Z1557,Z1557⟩,⟨(R u100 Z2276 100),(R Z5860 u114 114),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3107,(R Z7135 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R Z704 u94 94),Z4546,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1789 u36 36),(R (R Z5385 u26 26) u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2450,Z6723,Z2450,Z2450⟩,⟨Z3446,Z7278,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,(R Z7589 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,Z5041,Z942,Z942⟩,⟨(R u7 Z1993 7),(R Z5545 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2684,Z6881,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4060 u26 26) u90 90),Z7830,(R u7 Z341 7)⟩,⟨(R u88 Z1228 88),(R Z5158 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2164,Z5772,Z2164,Z2164⟩,⟨(R u88 Z2917 88),Z7048,(R u88 Z2917 88),(R u88 Z2917 88)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z4307 u26 26) u90 90),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1594,(R (R (R Z5319 u26 26) u90 90) u91 91),Z1594,Z1594⟩,⟨Z2334,Z6102,Z2334,Z2334⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7178 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4630,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1852 100),(R (R (R Z5405 u26 26) u90 90) u114 114),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2485,Z6746,Z2485,Z2485⟩,⟨Z3515,Z7303,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,Z7419,(R u1 Z18 1)⟩,⟨Z799,(R Z4908 u84 84),Z799,Z799⟩,⟨Z1893,(R (R Z5437 u91 91) u114 114),Z1893,Z1893⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6784,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z267,Z3818,Z7629,Z267⟩,⟨Z1051,(R (R (R Z5080 u26 26) u84 84) u90 90),Z1051,Z1051⟩,⟨(R Z2051 u36 36),Z5624,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6909,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4172 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1366 u28 28),(R Z5190 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2224,(R Z5806 u114 114),Z2224,Z2224⟩,⟨(R u121 Z2963 121),Z7079,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z649,(R Z4362 u91 91),Z649,Z649⟩,⟨(R u65 Z1694 65),(R (R Z5343 u26 26) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2403,Z6430,Z2403,Z2403⟩,⟨Z3337,Z7213,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,Z7471,(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R (R Z4945 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R Z5481 u91 91),Z1931,Z1931⟩,⟨Z2642,Z6809,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z304 7),Z3839,(R Z7745 u28 28),(R u7 Z304 7)⟩,⟨Z1108,(R (R Z5100 u84 84) u91 91),Z1108,Z1108⟩,⟨(R u100 Z2073 100),Z5709,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2851 u53 53),Z6933,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4260 u26 26) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5211 u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2248,(R Z5838 u114 114),Z2248,Z2248⟩,⟨(R u121 Z3046 121),Z7099,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z682,Z4431,Z682,Z682⟩,⟨(R Z1736 u36 36),(R (R Z5372 u26 26) u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2434,Z6666,Z2434,Z2434⟩,⟨Z3385,(R Z7253 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R Z7529 u28 28),(R u65 Z67 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z5005,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1972,(R Z5508 u91 91),Z1972,Z1972⟩,⟨Z2664,Z6852,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z327 71),Z3883,(R Z7765 u28 28),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R Z5141 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z5745,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2876,(R Z6993 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4285 u26 26) u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1566,Z5276,Z1566,Z1566⟩,⟨(R u100 Z2285 100),Z5867,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R Z3120 u128 128),Z7147,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4568 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1793 100),(R (R Z5390 u26 26) u90 90),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2454,Z6729,Z2454,Z2454⟩,⟨Z3475,Z7287,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z153,Z3760,(R Z7593 u28 28),Z153⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5046 u114 114),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u71 Z2007 71),(R Z5566 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2697,Z6886,Z2697,Z2697⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4114,Z7851,(R u88 (R u71 Z363 71) 88)⟩,⟨(R u88 Z1232 88),(R Z5165 u84 84),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2183,(R Z5778 u114 114),Z2183,Z2183⟩,⟨(R u57 Z2939 57),Z7053,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z609,(R (R Z4312 u26 26) u90 90),Z609,Z609⟩,⟨(R Z1602 u91 91),(R (R (R Z5324 u26 26) u90 90) u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2344 u125 125),Z6162,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3257,Z7189,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z749 71),Z4654,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1856 100),(R (R Z5410 u26 26) u90 90),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2495,Z6751,Z2495,Z2495⟩,⟨Z3522,Z7338,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R Z7444 u28 28),(R u65 Z22 65)⟩,⟨(R Z806 u76 76),(R Z4919 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1899,(R Z5454 u91 91),Z1899,Z1899⟩,⟨(R (R Z2582 u54 54) u58 58),Z6788,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z286,Z3823,(R Z7647 u28 28),Z286⟩,⟨(R u117 Z1062 117),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u100 Z2057 100),Z5629,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 Z2812 126),Z6914,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4186 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5195 u26 26) u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2234,Z5816,Z2234,Z2234⟩,⟨Z3018,(R Z7085 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z654,Z4380,Z654,Z654⟩,⟨(R u65 Z1701 65),(R (R Z5347 u26 26) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2411,(R Z6534 u28 28),Z2411,Z2411⟩,⟨Z3352,Z7220,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,Z7483,(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R (R Z4950 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5487 u91 91),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2646,Z6816,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z314 7),Z3859,(R Z7750 u28 28),(R u7 Z314 7)⟩,⟨(R Z1127 u94 94),(R Z5105 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2080,Z5715,Z2080,Z2080⟩,⟨(R u117 Z2855 117),Z6939,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4270 u26 26) u90 90),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5236,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u12 Z2255 12),Z5844,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u121 Z3058 121),Z7104,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z689,Z4450,Z689,Z689⟩,⟨(R u100 Z1749 100),(R (R (R Z5376 u26 26) u90 90) u114 114),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2439,Z6710,Z2439,Z2439⟩,⟨Z3415,Z7258,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,Z7559,(R u65 Z71 65)⟩,⟨Z922,Z5013,Z922,Z922⟩,⟨Z1976,Z5514,Z1976,Z1976⟩,⟨Z2668,Z6865,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z3911 u26 26) u90 90),Z7778,(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R Z5148 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z5754,Z2136,Z2136⟩,⟨(R (R (R Z2900 u24 24) u54 54) u64 64),(R Z6999 u28 28),(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R (R Z2900 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z553 12),(R (R (R Z4291 u26 26) u90 90) u114 114),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1574,Z5293,Z1574,Z1574⟩,⟨(R (R Z2316 u46 46) u61 61),Z5970,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3205 126),Z7156,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4586,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1817,(R (R Z5395 u26 26) u90 90),Z1817,Z1817⟩,⟨Z2472,Z6734,Z2472,Z2472⟩,⟨Z3500,Z7292,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3775,Z7601,(R u100 Z180 100)⟩,⟨Z974,(R Z5064 u84 84),Z974,Z974⟩,⟨(R u71 Z2016 71),(R Z5576 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2714 u84 84) u114 114),(R Z6891 u28 28),(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),(R Z5170 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2188,Z5788,Z2188,Z2188⟩,⟨(R u57 Z2946 57),Z7060,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z625,(R Z4330 u91 91),Z625,Z625⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R Z5329 u26 26) u90 90),(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨(R u126 Z2377 126),(R Z6254 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7195,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z769 12),(R Z4688 u114 114),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u100 Z1860 100),(R (R Z5417 u26 26) u90 90),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2504 u128 128),Z6756,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3530,(R Z7360 u28 28),Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3579,Z7405,(R u1 Z7 1)⟩,⟨(R u12 Z777 12),Z4704,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u100 Z1865 100),(R Z5426 u91 91),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u57 Z2515 57),Z6762,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3783,Z7615,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z995 u24 24) u28 28),(R Z5072 u84 84),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u71 Z2023 71),Z5601,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u117 Z2758 117),Z6896,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4150 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1352,(R (R Z5178 u84 84) u114 114),Z1352,Z1352⟩,⟨Z2204,(R Z5796 u114 114),Z2204,Z2204⟩,⟨(R u121 Z2952 121),Z7069,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z635,(R Z4342 u91 91),Z635,Z635⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R (R Z5334 u26 26) u90 90) u114 114),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2388 126),(R Z6362 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3321,Z7201,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R Z7449 u28 28),(R u65 Z27 65)⟩,⟨Z811,(R (R (R Z4937 u26 26) u90 90) u91 91),Z811,Z811⟩,⟨(R u117 Z1909 117),(R (R Z5467 u91 91) u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2620,Z6798,Z2620,Z2620⟩⟩,⟨⟨Z291,Z3828,(R Z7736 u28 28),Z291⟩,⟨Z1082,(R (R Z5091 u84 84) u91 91),Z1082,Z1082⟩,⟨Z2064,Z5637,Z2064,Z2064⟩,⟨Z2831,Z6923,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z455 12),Z4215,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R u30 Z1455 30),(R (R Z5201 u26 26) u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2239,(R Z5823 u114 114),Z2239,Z2239⟩,⟨(R u57 Z3029 57),Z7090,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z663,Z4394,Z663,Z663⟩,⟨Z1720,(R (R Z5364 u26 26) u90 90),Z1720,Z1720⟩,⟨Z2427,(R Z6554 u28 28),Z2427,Z2427⟩,⟨Z3373,(R Z7228 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,Z7500,(R u1 Z44 1)⟩,⟨Z877,Z4970,Z877,Z877⟩,⟨Z1959,(R Z5493 u91 91),Z1959,Z1959⟩,⟨Z2656,(R Z6840 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z319 71),Z3864,(R Z7757 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R Z5116 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2093 57),Z5733,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2862 117),(R Z6949 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z509,(R (R Z4276 u26 26) u90 90),Z509,Z509⟩,⟨(R u30 (R Z1521 u26 26) 30),Z5261,(R u30 (R Z1521 u26 26) 30),(R u30 (R Z1521 u26 26) 30)⟩,⟨Z2271,(R Z5854 u114 114),Z2271,Z2271⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7132 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z701 u94 94),Z4518,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1779,(R (R Z5382 u26 26) u90 90),Z1779,Z1779⟩,⟨Z2446,Z6717,Z2446,Z2446⟩,⟨Z3439,Z7268,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3750,Z7566,(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,(R Z5036 u114 114),Z938,Z938⟩,⟨(R u7 Z1987 7),Z5534,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2677,Z6876,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4057 u26 26) u90 90),Z7822,(R u7 Z336 7)⟩,⟨(R u88 Z1222 88),(R Z5154 u84 84),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R Z2160 u58 58),Z5766,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2910,Z7040,Z2910,Z2910⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4303 u26 26) u90 90),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1583,(R (R (R Z5316 u26 26) u90 90) u91 91),Z1583,Z1583⟩,⟨Z2325,Z6046,Z2325,Z2325⟩,⟨(R (R Z3232 u61 61) u64 64),Z7169,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4614,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1849 100),(R (R Z5401 u26 26) u90 90),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2481,Z6743,Z2481,Z2481⟩,⟨Z3508,Z7299,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3610,(R Z7413 u28 28),(R u1 Z15 1)⟩,⟨Z788,Z4727,Z788,Z788⟩,⟨(R u100 Z1869 100),(R Z5434 u91 91),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u121 Z2547 121),Z6779,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3789,Z7625,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1046 u53 53),(R (R (R Z5077 u26 26) u84 84) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2044,Z5612,Z2044,Z2044⟩,⟨(R (R u117 Z2767 117) u125 125),Z6900,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4166 u84 84) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),(R Z5184 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2219,(R Z5802 u114 114),Z2219,Z2219⟩,⟨(R u121 Z2957 121),Z7075,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z644,(R Z4352 u91 91),Z644,Z644⟩,⟨(R u1 Z1672 1),(R (R Z5339 u26 26) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2394 126),Z6386,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3328,Z7210,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,Z7459,(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R (R Z4942 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,(R Z5476 u91 91),Z1924,Z1924⟩,⟨Z2635,Z6802,Z2635,Z2635⟩⟩,⟨⟨Z295,Z3833,(R Z7740 u28 28),Z295⟩,⟨(R u88 Z1103 88),(R (R (R Z5096 u84 84) u91 91) u114 114),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2070,Z5651,Z2070,Z2070⟩,⟨Z2843,Z6927,Z2843,Z2843⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4255 u26 26) u90 90) u91 91),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1487,(R (R Z5206 u26 26) u90 90),Z1487,Z1487⟩,⟨Z2243,Z5831,Z2243,Z2243⟩,⟨(R u57 Z3033 57),Z7094,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z674 u46 46),Z4418,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1732,(R (R Z5368 u26 26) u90 90),Z1732,Z1732⟩,⟨Z2431,Z6594,Z2431,Z2431⟩,⟨Z3380,(R Z7250 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,(R Z7526 u28 28),(R u65 Z64 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4986,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1968,(R Z5500 u91 91),Z1968,Z1968⟩,⟨Z2661,(R Z6845 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z324 71),Z3880,(R Z7762 u28 28),(R u71 Z324 71)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5122 u84 84),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u121 Z2117 121),(R Z5741 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2866 117),Z6967,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4282 u26 26) u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1559,Z5270,Z1559,Z1559⟩,⟨(R u100 Z2279 100),(R Z5861 u114 114),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3117,(R Z7136 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z705,Z4554,Z705,Z705⟩,⟨(R Z1790 u36 36),(R (R Z5387 u26 26) u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2451,Z6725,Z2451,Z2451⟩,⟨Z3449,Z7279,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3757,(R Z7590 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R Z5042 u114 114),Z943,Z943⟩,⟨(R u7 Z1995 7),Z5546,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2687 u36 36),Z6883,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u7 Z343 7),Z4078,Z7831,(R u7 Z343 7)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5160 u84 84),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2175,(R Z5774 u114 114),Z2175,Z2175⟩,⟨(R u88 Z2920 88),Z7049,(R u88 Z2920 88),(R u88 Z2920 88)⟩⟩,⟨⟨Z599,(R (R Z4308 u26 26) u90 90),Z599,Z599⟩,⟨Z1595,(R (R (R Z5320 u26 26) u90 90) u91 91),Z1595,Z1595⟩,⟨Z2336,Z6110,Z2336,Z2336⟩,⟨Z3254,Z7184,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z745 71),Z4639,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1853 100),(R (R (R Z5406 u26 26) u90 90) u114 114),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2487,Z6748,Z2487,Z2487⟩,⟨Z3517,Z7316,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,Z7420,(R u65 Z19 65)⟩,⟨Z800,(R Z4914 u84 84),Z800,Z800⟩,⟨(R Z1894 u53 53),(R Z5438 u91 91),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2563,Z6785,Z2563,Z2563⟩⟩,⟨⟨Z268,Z3820,Z7630,Z268⟩,⟨(R u117 Z1053 117),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2052 u36 36),Z5625,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6911,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4178 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5192 u84 84),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2225,Z5808,Z2225,Z2225⟩,⟨(R (R u121 Z2964 121) u125 125),Z7080,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z651,(R Z4366 u91 91),Z651,Z651⟩,⟨(R u65 Z1695 65),(R (R Z5344 u26 26) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2404,Z6442,Z2404,Z2404⟩,⟨Z3339,(R Z7217 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3671,Z7475,Z35⟩,⟨(R u65 Z849 65),(R (R (R Z4946 u26 26) u90 90) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,(R (R Z5482 u91 91) u114 114),Z1937,Z1937⟩,⟨Z2643,Z6813,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z306 7),Z3840,(R Z7746 u28 28),(R u7 Z306 7)⟩,⟨(R u88 Z1114 88),(R (R Z5101 u84 84) u91 91),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u100 Z2074 100),Z5710,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u117 Z2852 117),(R Z6936 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4262 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5212 u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u12 Z2249 12),(R Z5840 u114 114),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u121 Z3047 121),Z7100,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z683,Z4434,Z683,Z683⟩,⟨(R Z1738 u36 36),(R (R Z5373 u26 26) u90 90),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2435,Z6682,Z2435,Z2435⟩,⟨Z3386,(R Z7254 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R Z7530 u28 28),(R u65 Z68 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5006 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1973,Z5510,Z1973,Z1973⟩,⟨Z2665,Z6857,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z328 71),Z3884,(R Z7766 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R (R Z5142 u84 84) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),Z5746,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2878,(R Z6995 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4286 u26 26) u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1569,Z5278,Z1569,Z1569⟩,⟨(R Z2291 u76 76),Z5868,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3121,Z7148,Z3121,Z3121⟩⟩,⟨⟨(R u7 Z714 7),Z4570,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1796 100),(R (R (R Z5391 u26 26) u90 90) u114 114),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2459,Z6731,Z2459,Z2459⟩,⟨Z3491,Z7288,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3761,(R Z7594 u28 28),(R u12 Z155 12)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5057 u26 26) u84 84) u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2010 71),Z5571,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u100 Z2698 100),Z6887,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4122 u84 84),Z7852,(R u71 Z364 71)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5166 u84 84) u114 114),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2185,Z5781,Z2185,Z2185⟩,⟨(R u57 Z2940 57),Z7054,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z615,(R Z4318 u91 91),Z615,Z615⟩,⟨(R Z1604 u91 91),(R (R (R Z5325 u26 26) u90 90) u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2345 u125 125),Z6178,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7192 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),Z4663,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1857 100),(R (R Z5411 u26 26) u90 90),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2498,Z6752,Z2498,Z2498⟩,⟨Z3524,Z7340,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R Z7445 u28 28),(R u65 Z23 65)⟩,⟨(R Z807 u76 76),(R (R Z4921 u26 26) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u117 Z1900 117),(R Z5456 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6789,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z287,Z3824,(R Z7650 u28 28),Z287⟩,⟨(R u117 Z1064 117),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2058,(R Z5632 u114 114),Z2058,Z2058⟩,⟨(R u126 Z2813 126),Z6915,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z436,(R Z4187 u84 84),Z436,Z436⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5197 u26 26) u90 90),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2235,(R Z5817 u114 114),Z2235,Z2235⟩,⟨(R u57 Z3019 57),Z7086,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u30 Z655 30),Z4383,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1703 65),(R (R Z5349 u26 26) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2413,(R Z6538 u28 28),Z2413,Z2413⟩,⟨Z3353,Z7222,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R Z7491 u28 28),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),(R (R Z4951 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1952,(R (R Z5488 u91 91) u114 114),Z1952,Z1952⟩,⟨Z2647,Z6817,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z315 7),Z3860,(R Z7751 u28 28),(R u7 Z315 7)⟩,⟨Z1129,(R Z5106 u84 84),Z1129,Z1129⟩,⟨Z2083,Z5717,Z2083,Z2083⟩,⟨Z2856,Z6940,Z2856,Z2856⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4271 u26 26) u90 90),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5239,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u12 Z2258 12),Z5845,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R Z3069 u91 91),Z7105,(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨Z691,Z4459,Z691,Z691⟩,⟨(R u100 Z1751 100),(R (R Z5377 u26 26) u90 90),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2440,Z6713,Z2440,Z2440⟩,⟨Z3425,Z7261,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z87,Z3735,Z7561,Z87⟩,⟨Z924,Z5014,Z924,Z924⟩,⟨Z1977,(R Z5515 u114 114),Z1977,Z1977⟩,⟨Z2670,Z6866,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z332 71),(R Z3915 u91 91),Z7792,(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R Z5149 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,(R Z5755 u114 114),Z2145,Z2145⟩,⟨(R (R Z2903 u24 24) u64 64),(R Z7000 u28 28),(R (R Z2903 u24 24) u64 64),(R (R Z2903 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z555 12),(R (R (R Z4292 u26 26) u90 90) u114 114),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1578,Z5296,Z1578,Z1578⟩,⟨(R (R Z2318 u46 46) u61 61),Z5974,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 Z3207 126),Z7158,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4590,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1845 100),(R (R Z5396 u26 26) u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6735,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3501,Z7293,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3776,Z7603,(R (R Z188 u76 76) u84 84)⟩,⟨Z980,(R (R Z5067 u84 84) u114 114),Z980,Z980⟩,⟨(R u71 Z2018 71),Z5580,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2748 117),Z6892,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R (R Z4130 u84 84) u91 91),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R u57 Z1251 57),(R (R Z5172 u84 84) u114 114),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2189,(R Z5790 u114 114),Z2189,Z2189⟩,⟨(R u57 Z2947 57),Z7061,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z628,(R Z4331 u91 91),Z628,Z628⟩,⟨(R u88 Z1637 88),(R (R Z5330 u26 26) u90 90),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u126 Z2380 126),Z6286,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R Z3263 u125 125),Z7197,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u12 Z770 12),(R Z4690 u114 114),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u100 Z1861 100),(R Z5420 u91 91),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R Z2505 u128 128),Z6757,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3572,Z7398,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3601,Z7406,(R u1 Z12 1)⟩,⟨Z778,Z4706,Z778,Z778⟩,⟨(R u100 Z1866 100),(R Z5428 u91 91),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u57 Z2516 57),Z6764,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3784,Z7619,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z996 u24 24) u28 28),(R (R (R (R Z5073 u26 26) u84 84) u90 90) u91 91),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z2024,Z5603,Z2024,Z2024⟩,⟨(R u117 Z2761 117),Z6897,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4152 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R (R Z5180 u84 84) u114 114),Z1358,Z1358⟩,⟨Z2207,Z5797,Z2207,Z2207⟩,⟨(R u121 Z2953 121),(R Z7072 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z637,(R Z4343 u91 91),Z637,Z637⟩,⟨(R u1 Z1663 1),(R (R Z5335 u26 26) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2390 126),Z6370,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3325,Z7202,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R Z7450 u28 28),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R (R Z4938 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1911 117),(R Z5468 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2623,Z6799,Z2623,Z2623⟩⟩,⟨⟨Z292,Z3829,(R Z7737 u28 28),Z292⟩,⟨(R u30 Z1084 30),(R (R Z5092 u84 84) u91 91),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u100 Z2067 100),(R Z5638 u114 114),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2832,Z6924,Z2832,Z2832⟩⟩,⟨⟨(R Z465 u26 26),(R Z4231 u114 114),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1461,(R (R (R Z5202 u26 26) u90 90) u114 114),Z1461,Z1461⟩,⟨Z2240,(R Z5825 u114 114),Z2240,Z2240⟩,⟨(R u57 Z3030 57),Z7091,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u30 Z664 30),Z4402,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1729,(R (R Z5365 u26 26) u90 90),Z1729,Z1729⟩,⟨Z2428,(R Z6558 u28 28),Z2428,Z2428⟩,⟨Z3375,Z7234,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R Z7522 u28 28),(R u1 Z45 1)⟩,⟨(R Z885 u26 26),Z4974,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1963,(R (R Z5494 u91 91) u114 114),Z1963,Z1963⟩,⟨Z2657,(R Z6841 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z320 71),Z3866,(R Z7759 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z5117 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z5736,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2863 117),Z6955,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z519,(R (R Z4278 u26 26) u90 90),Z519,Z519⟩,⟨Z1553,Z5263,Z1553,Z1553⟩,⟨(R u100 Z2273 100),(R Z5855 u114 114),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7133 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4523,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1787 u36 36),(R (R Z5383 u26 26) u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2448,Z6718,Z2448,Z2448⟩,⟨Z3441,Z7270,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3753,(R Z7568 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,Z5037,Z940,Z940⟩,⟨(R u7 Z1990 7),(R Z5536 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2679,Z6878,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4058 u26 26) u90 90),Z7824,(R u7 Z338 7)⟩,⟨(R u88 Z1223 88),(R Z5155 u84 84),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5768 u114 114),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u88 Z2911 88),(R Z7043 u28 28),(R u88 Z2911 88),(R u88 Z2911 88)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4304 u26 26) u90 90),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1588,(R (R (R Z5317 u26 26) u90 90) u91 91),Z1588,Z1588⟩,⟨Z2330,(R Z6062 u28 28),Z2330,Z2330⟩,⟨(R (R Z3233 u61 61) u64 64),Z7170,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4618,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1850 100),(R (R Z5402 u26 26) u90 90),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2482,Z6744,Z2482,Z2482⟩,⟨Z3509,Z7300,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,Z7415,(R u1 Z16 1)⟩,⟨Z794,Z4730,Z794,Z794⟩,⟨(R u100 Z1870 100),(R Z5435 u91 91),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u121 Z2548 121),Z6780,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3799,Z7627,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1047 u53 53),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z2045,Z5614,Z2045,Z2045⟩,⟨(R (R u117 Z2769 117) u125 125),Z6904,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4167 u84 84) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),(R Z5185 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2221,(R Z5804 u114 114),Z2221,Z2221⟩,⟨(R u121 Z2961 121),Z7077,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z646,(R Z4358 u91 91),Z646,Z646⟩,⟨(R u65 Z1689 65),(R (R Z5341 u26 26) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2401,Z6394,Z2401,Z2401⟩,⟨Z3333,Z7211,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,Z7464,(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R (R Z4943 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,(R Z5479 u91 91),Z1925,Z1925⟩,⟨Z2638,Z6805,Z2638,Z2638⟩⟩,⟨⟨Z296,Z3835,(R Z7742 u28 28),Z296⟩,⟨(R u88 Z1105 88),(R (R Z5097 u84 84) u91 91),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2071,Z5652,Z2071,Z2071⟩,⟨(R Z2848 u53 53),Z6928,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4258 u26 26) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5207 u26 26) u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2245,Z5836,Z2245,Z2245⟩,⟨(R u57 Z3034 57),(R Z7097 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z679,Z4427,Z679,Z679⟩,⟨(R Z1734 u36 36),(R (R Z5370 u26 26) u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2432,Z6622,Z2432,Z2432⟩,⟨Z3382,(R Z7251 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,(R Z7527 u28 28),(R u65 Z65 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4989,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1969,(R Z5502 u91 91),Z1969,Z1969⟩,⟨Z2662,(R Z6846 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z325 71),Z3881,(R Z7763 u28 28),(R u71 Z325 71)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5126 u84 84),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u121 Z2119 121),(R Z5742 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2868,Z6969,Z2868,Z2868⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R Z4283 u26 26) u90 90),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1560,Z5274,Z1560,Z1560⟩,⟨Z2280,(R Z5862 u114 114),Z2280,Z2280⟩,⟨(R Z3118 u128 128),Z7141,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4562,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1791,(R (R Z5388 u26 26) u90 90),Z1791,Z1791⟩,⟨Z2452,Z6726,Z2452,Z2452⟩,⟨Z3454,Z7283,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3758,(R Z7591 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5044 u114 114),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1996 7),(R Z5553 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2689 u36 36),Z6884,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u71 Z361 71),Z4083,Z7846,(R u71 Z361 71)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R Z5162 u84 84),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2177,(R Z5776 u114 114),Z2177,Z2177⟩,⟨(R u88 Z2923 88),Z7050,(R u88 Z2923 88),(R u88 Z2923 88)⟩⟩,⟨⟨Z603,(R (R Z4310 u26 26) u90 90),Z603,Z603⟩,⟨(R Z1600 u91 91),(R (R (R (R Z5321 u26 26) u90 90) u91 91) u114 114),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2339,Z6114,Z2339,Z2339⟩,⟨Z3255,Z7186,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z746 71),Z4642,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1854 100),(R (R (R Z5407 u26 26) u90 90) u114 114),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2489,Z6749,Z2489,Z2489⟩,⟨Z3519,(R Z7322 u28 28),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z7421,(R u65 Z20 65)⟩,⟨Z804,(R (R Z4915 u84 84) u114 114),Z804,Z804⟩,⟨(R Z1895 u53 53),(R Z5440 u91 91),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2576,Z6786,Z2576,Z2576⟩⟩,⟨⟨Z269,Z3821,Z7631,Z269⟩,⟨(R u117 Z1056 117),(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2053 u36 36),(R Z5626 u114 114),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6912,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4182 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5193 u26 26) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2226,Z5810,Z2226,Z2226⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7082,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z652,(R Z4367 u91 91),Z652,Z652⟩,⟨(R u65 Z1698 65),(R (R Z5345 u26 26) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2407,(R Z6454 u28 28),Z2407,Z2407⟩,⟨Z3341,Z7218,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,Z7479,(R u1 Z36 1)⟩,⟨(R u65 Z851 65),(R (R Z4947 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5483 u91 91),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2644,Z6814,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z309 7),Z3854,(R Z7747 u28 28),(R u7 Z309 7)⟩,⟨(R u88 Z1115 88),(R Z5102 u84 84),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R u100 Z2075 100),Z5712,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u117 Z2853 117),Z6937,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4263 u26 26) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1499 u125 125),(R Z5221 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u12 Z2252 12),(R Z5841 u114 114),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u121 Z3055 121),Z7102,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z685,Z4439,Z685,Z685⟩,⟨(R u100 Z1739 100),(R (R Z5374 u26 26) u90 90),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2437,Z6694,Z2437,Z2437⟩,⟨Z3388,(R Z7255 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,Z7542,(R u65 Z69 65)⟩,⟨Z917,Z5007,Z917,Z917⟩,⟨Z1974,Z5512,Z1974,Z1974⟩,⟨Z2666,Z6858,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z329 71),Z3885,(R Z7767 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R Z5146 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z5750,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2884,(R Z6996 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4288 u26 26) u90 90),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1571,Z5282,Z1571,Z1571⟩,⟨Z2295,Z5872,Z2295,Z2295⟩,⟨(R Z3123 u128 128),Z7154,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4582,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1797 100),(R (R Z5392 u26 26) u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2461,Z6732,Z2461,Z2461⟩,⟨Z3493,Z7289,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3762,(R Z7595 u28 28),(R u12 Z158 12)⟩,⟨(R Z969 u91 91),(R Z5062 u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2012 71),(R Z5574 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u100 Z2700 100),Z6888,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R Z5167 u84 84),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2186,Z5782,Z2186,Z2186⟩,⟨(R u57 Z2941 57),Z7055,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z620,(R Z4325 u91 91),Z620,Z620⟩,⟨(R Z1605 u91 91),(R (R (R Z5326 u26 26) u90 90) u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2346 u125 125),(R Z6194 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7193,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z758,Z4670,Z758,Z758⟩,⟨(R u100 Z1858 100),(R (R Z5415 u26 26) u90 90),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2501 u128 128),(R Z6754 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3525,(R Z7354 u28 28),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R Z7446 u28 28),(R u65 Z24 65)⟩,⟨Z808,Z4926,Z808,Z808⟩,⟨Z1902,(R (R Z5458 u91 91) u114 114),Z1902,Z1902⟩,⟨(R (R Z2586 u54 54) u58 58),Z6790,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z288,Z3825,(R Z7733 u28 28),Z288⟩,⟨(R u117 Z1067 117),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2059,Z5633,Z2059,Z2059⟩,⟨(R u126 Z2818 126),Z6918,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z440,(R (R Z4190 u26 26) u90 90),Z440,Z440⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5198 u26 26) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2236,Z5818,Z2236,Z2236⟩,⟨(R u57 Z3020 57),Z7087,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z657,Z4386,Z657,Z657⟩,⟨(R u65 Z1704 65),(R (R Z5350 u26 26) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2423,(R Z6542 u28 28),Z2423,Z2423⟩,⟨Z3355,Z7223,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,Z7496,(R u1 Z41 1)⟩,⟨Z859,(R (R Z4960 u91 91) u114 114),Z859,Z859⟩,⟨Z1954,(R Z5489 u91 91),Z1954,Z1954⟩,⟨Z2648,Z6825,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z316 7),Z3861,(R Z7752 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R (R Z5109 u84 84) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),Z5718,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2858,Z6941,Z2858,Z2858⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4272 u26 26) u90 90),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5242,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u12 Z2261 12),Z5846,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3071,(R Z7128 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z693,Z4462,Z693,Z693⟩,⟨(R u100 Z1753 100),(R (R Z5379 u26 26) u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2441,Z6714,Z2441,Z2441⟩,⟨Z3427,Z7264,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3737,Z7562,Z88⟩,⟨Z926,Z5021,Z926,Z926⟩,⟨(R u7 Z1981 7),Z5516,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2671,Z6869,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z333 71),Z3971,Z7808,(R u71 Z333 71)⟩,⟨(R u88 Z1210 88),(R Z5150 u84 84),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2151,Z5756,Z2151,Z2151⟩,⟨(R (R (R Z2904 u24 24) u54 54) u64 64),Z7023,(R (R (R Z2904 u24 24) u54 54) u64 64),(R (R (R Z2904 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4294 u26 26) u90 90),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1579,(R Z5300 u114 114),Z1579,Z1579⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5990 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7159,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4594,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1846 100),(R (R (R Z5397 u26 26) u90 90) u114 114),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6736,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3503,Z7294,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z194,Z3778,Z7608,Z194⟩,⟨Z986,(R Z5068 u84 84),Z986,Z986⟩,⟨(R u71 Z2019 71),Z5586,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2749 117),Z6893,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4131 u84 84) u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1279 121),(R Z5173 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,Z5791,Z2194,Z2194⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7063,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z629,(R Z4334 u91 91),Z629,Z629⟩,⟨Z1638,(R (R Z5331 u26 26) u90 90),Z1638,Z1638⟩,⟨(R u126 Z2382 126),Z6294,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3317,Z7198,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z771 12),(R Z4691 u114 114),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u100 Z1862 100),(R Z5422 u91 91),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2506 u128 128),Z6759,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3574,(R Z7401 u28 28),Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39884 ok39884)
