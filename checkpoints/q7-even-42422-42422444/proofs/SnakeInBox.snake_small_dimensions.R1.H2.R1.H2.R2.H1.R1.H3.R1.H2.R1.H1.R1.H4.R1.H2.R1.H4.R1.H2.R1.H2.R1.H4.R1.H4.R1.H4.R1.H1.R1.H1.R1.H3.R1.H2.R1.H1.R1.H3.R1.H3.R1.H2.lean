import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s22267 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1053936877918584839) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 900818889037381684) (lf 2885984291) (lf 2885984291)) (node (lf 118210990497987) (lf 8560181045397803286550) (lf 118210990497987) (lf 118210990497987)) (lf 925741)) (node (node (lf 1155085) (lf 900825487650652224) (lf 1155085) (lf 1155085)) (node (lf 102816082649251) (lf 864793390553235514) (lf 102816082649251) (lf 102816082649251)) (node (lf 13893198023) (lf 1044943977549987910) (lf 13893198023) (lf 13893198023)) (lf 17248936159)) (node (node (lf 46732801155093) (lf 128650377510923) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 9150593976835685220424) (lf 12282388627) (lf 12282388627)) (lf 12618104422856248573974) (lf 3162407)) (node (node (lf 12550627475) (lf 7084387488397454164012) (lf 12550627475) (lf 12550627475)) (node (lf 12685058221) (lf 90169080578056) (lf 12685058221) (lf 12685058221)) (lf 1153045214430625952) (lf 3440993))) (node (node (node (lf 1335435) (lf 864790093830291508) (lf 1335435) (lf 1335435)) (node (lf 1315075282931302404) (lf 1008905280094470196) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 44535120437257) (lf 999900283084193824) (lf 44535120437257) (lf 44535120437257)) (lf 7584161841)) (node (node (lf 1695889) (lf 109960491827272) (lf 1695889) (lf 1695889)) (node (lf 3020201997) (lf 8634112156672061128762) (lf 3020201997) (lf 3020201997)) (node (lf 123709085573321) (lf 15570108484) (lf 123709085573321) (lf 123709085573321)) (lf 17249018049)) (node (node (lf 14295408773) (lf 8633895965198249279512) (lf 14295408773) (lf 14295408773)) (node (lf 30239992635415) (lf 9150593979034708475980) (lf 30239992635415) (lf 30239992635415)) (lf 999920078253801626) (lf 3522869)) (node (node (lf 846764701211852940) (lf 7527172396562072010796) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12819325103) (lf 111059801817096) (lf 12819325103) (lf 12819325103)) (lf 15571108004) (lf 3539315))) (node (node (node (lf 10000343173) (lf 98965375549492) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 8265042165009354391606) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410416455883) (lf 891813892429758502) (lf 120410416455883) (lf 120410416455883)) (lf 135255098540210)) (node (node (lf 5435957257) (lf 1035944469373550603) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 8265096213702441074752) (lf 16040468655) (lf 16040468655)) (lf 5839151171) (lf 3227913)) (node (node (lf 100615985504407) (lf 918817894384107544) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639129) (lf 1117009263874408532) (lf 12416639129) (lf 12416639129)) (lf 53332690001999) (lf 3547567)) (node (node (lf 10805829787) (lf 9150539918246993887276) (lf 10805829787) (lf 10805829787)) (node (lf 106115288670369) (lf 87970862596116) (lf 106115288670369) (lf 106115288670369)) (lf 9076870068535266394278) (lf 116557292929035))) (node (node (node (lf 79791760533807327459983364) (lf 100064887177270) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637717129) (lf 8043744286519220420662) (lf 15637717129) (lf 15637717129)) (node (lf 114362968260748) (lf 891813893100847152) (lf 114362968260748) (lf 114362968260748)) (lf 16577650871)) (node (node (lf 5570256915) (lf 1053962166686400523) (lf 5570256915) (lf 5570256915)) (node (lf 12953460911) (lf 1116998268758130752) (lf 12953460911) (lf 12953460911)) (lf 186922681647124) (lf 3227927)) (node (node (lf 101715094462613) (lf 8043591158634331406380) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911276715) (lf 1117015860944175200) (lf 105015911276715) (lf 105015911276715)) (lf 1843297) (lf 3490133)) (node (node (lf 10625756950164884619280) (lf 9150638997438796218412) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161600707) (lf 7305658333195195957270) (lf 14161600707) (lf 14161600707)) (lf 7181459531) (lf 1008889888475185176)))) (node (node (node (node (lf 548883) (lf 94567060602924) (lf 548883) (lf 548883)) (node (lf 6644097059) (lf 9150503893848021368884) (lf 6644097059) (lf 6644097059)) (node (lf 7896134315035445444742) (lf 127553416003606) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 62129856897103)) (node (node (lf 9887797121270128132100) (lf 1053947873035026443) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 6862972516324592599178) (lf 8265060181606887161914) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714439) (lf 13960151120) (lf 16040714439) (lf 16040714439)) (lf 16577847487)) (node (node (lf 10268876947) (lf 136348502524016) (lf 10268876947) (lf 10268876947)) (node (lf 1482805) (lf 1117002666804641864) (lf 1482805) (lf 1482805)) (lf 1108003719927611542) (lf 3326247)) (node (node (lf 8043618172539877081226) (lf 7896044227642150830124) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244535) (lf 828755799051681800) (lf 35738356244535) (lf 35738356244535)) (lf 6913024035) (lf 3309923))) (node (node (node (lf 1597603) (lf 963869285364187188) (lf 1597603) (lf 1597603)) (node (lf 12148056227) (lf 9150639001836842729524) (lf 12148056227) (lf 12148056227)) (node (lf 12101532530700077023240) (lf 114359947362336) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 974931)) (node (node (lf 1302663) (lf 981896874993221643) (lf 1302663) (lf 1302663)) (node (lf 846773498580123812) (lf 7822320312737077985344) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 123709085524113) (lf 127556637229126) (lf 123709085524113) (lf 123709085524113)) (lf 3195139)) (node (node (lf 30238247673875) (lf 837753101091291160) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578646) (lf 9150639015030982262860) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 14832853197) (lf 3359035)) (node (node (lf 990895282450497676) (lf 8633977040986658373676) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 7084410014100092207262) (lf 8781650052977196253192) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1892455) (lf 3424633))) (node (node (node (lf 1105927) (lf 864791193073483830) (lf 1105927) (lf 1105927)) (node (lf 15503646887) (lf 7822338321638029361206) (lf 15503646887) (lf 15503646887)) (node (lf 129207314784459) (lf 1071957877524906022) (lf 129207314784459) (lf 129207314784459)) (lf 8121147447)) (node (node (lf 9731940489) (lf 981902375571374166) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 8265105220901695832128) (lf 12819226791) (lf 12819226791)) (lf 14698586323) (lf 3195149)) (node (node (lf 7896026202252887867526) (lf 8634040080386325397528) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622837) (lf 8634085150467459645526) (lf 16711622837) (lf 16711622837)) (lf 12913153249393756454942) (lf 3227975)) (node (node (lf 10671579287) (lf 963864885774172204) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595545776) (lf 104463537258516) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 66528037642343) (lf 126452897726475))) (node (node (node (lf 10268844169) (lf 918836583665713163) (lf 10268844169) (lf 10268844169)) (node (lf 828759099600830600) (lf 981884781841825846) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1695823) (lf 114361021104176) (lf 1695823) (lf 1695823)) (lf 25233924214)) (node (node (lf 14161191059) (lf 1035951068658057312) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544912) (lf 9150503904843137646664) (lf 864788446912544912) (lf 864788446912544912)) (lf 14295908500) (lf 3490073)) (node (node (lf 828750302635278484) (lf 810742498443296812) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 855787295844221098) (lf 1117021358502314090) (lf 855787295844221098) (lf 855787295844221098)) (lf 1585320401457250336) (lf 3424599)) (node (node (lf 123705863954585) (lf 837768494254080052) (lf 123705863954585) (lf 123705863954585)) (node (lf 46734143692867) (lf 855785094336987158) (lf 46734143692867) (lf 46734143692867)) (lf 131407411962027) (lf 810742494416699403)))) (node (node (node (node (lf 1204357) (lf 1116987274648551468) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 8634031088580233429044) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489704943750) (lf 828752501724708890) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 110620845065368920025317422)) (node (node (lf 13758472325) (lf 918844284206678088) (lf 13758472325) (lf 13758472325)) (node (lf 8633913991695749628042) (lf 8634031091878768312378) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750395977) (lf 15973417070) (lf 53331750395977) (lf 53331750395977)) (lf 140753999085758)) (node (node (lf 14295408787) (lf 7379472332187444281368) (lf 14295408787) (lf 14295408787)) (node (lf 169328347742228) (lf 8634040108973627719756) (lf 169328347742228) (lf 169328347742228)) (lf 52232909840411) (lf 3211569)) (node (node (lf 14832378011) (lf 837764096207568940) (lf 14832378011) (lf 14832378011)) (node (lf 96111964126363120197550110) (lf 891813890416492552) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1925347) (lf 3342703))) (node (node (node (lf 2483101701) (lf 1008905281637974068) (lf 2483101701) (lf 2483101701)) (node (lf 1482917) (lf 837769593765707830) (lf 1482917) (lf 1482917)) (node (lf 1044949476249747592) (lf 828753601907441700) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 679987)) (node (node (lf 1695903) (lf 112159246647372) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 8486403099391829803072) (lf 3288719403) (lf 3288719403)) (lf 1008921229322190992) (lf 3318163)) (node (node (lf 47832447000599) (lf 8486367048604578218008) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 9150548947436481200212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843421) (lf 3244351)) (node (node (lf 4228128799) (lf 8633995055385167888428) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028256) (lf 9395798028) (lf 175926223028256) (lf 175926223028256)) (lf 61029808365607) (lf 3539321))) (node (node (node (lf 581639) (lf 981884783385329718) (lf 581639) (lf 581639)) (node (lf 15637733541) (lf 8633995060882726027318) (lf 15637733541) (lf 15637733541)) (node (lf 8634004080183119200394) (lf 122056931524646) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2040055)) (node (node (lf 14026940553) (lf 1053959967663112203) (lf 14026940553) (lf 14026940553)) (node (lf 35737416622125) (lf 8634058116775067467840) (lf 35737416622125) (lf 35737416622125)) (lf 14430134467) (lf 3244303)) (node (node (lf 18143619768341) (lf 1053925883205468184) (lf 18143619768341) (lf 18143619768341)) (node (lf 9150449853405433594008) (lf 1053959968065929302) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 15101321431) (lf 3457353)) (node (node (lf 14966579351) (lf 9150566939844758159404) (lf 14966579351) (lf 14966579351)) (node (lf 9445602263833815416992) (lf 122055723565076) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 15638257865) (lf 819738704125280280))) (node (node (node (lf 106507) (lf 1008908580172857402) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 9150593966940080570422) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 12752191550) (lf 5302214727) (lf 5302214727)) (lf 1153058410315186360)) (node (node (lf 12013756563) (lf 1117015861950873696) (lf 12013756563) (lf 12013756563)) (node (lf 3557187619) (lf 9150539933640156676168) (lf 3557187619) (lf 3557187619)) (lf 52232641470535) (lf 3178785)) (node (node (lf 1269787) (lf 7527091331768779194412) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 81372987424776) (lf 855786745484361882) (lf 855786745484361882)) (lf 141302345490641) (lf 3391835)) (node (node (lf 12953329809) (lf 8043645206227906461748) (lf 12953329809) (lf 12953329809)) (node (lf 56629748359235) (lf 999900282413105174) (lf 56629748359235) (lf 56629748359235)) (lf 130857656139946) (lf 864785690750451723)))) (node (node (node (node (lf 1204359) (lf 837768495797583924) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 963869283820683316) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 828752502127362080) (lf 40136939708425) (lf 40136939708425)) (lf 16040911055)) (node (node (lf 1187979) (lf 1008916276754251848) (lf 1187979) (lf 1187979)) (node (lf 3020251173) (lf 981886980865081402) (lf 3020251173) (lf 3020251173)) (node (lf 101553310987325458780586000) (lf 114361960628286) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2105593)) (node (node (lf 99516071190661) (lf 9150359763266782461976) (lf 99516071190661) (lf 99516071190661)) (node (lf 846776247694688404) (lf 981896876469731404) (lf 846776247694688404) (lf 846776247694688404)) (lf 122610245066955) (lf 3391797)) (node (node (lf 14832378005) (lf 8486367059599694495788) (lf 14832378005) (lf 14832378005)) (node (lf 12953575611) (lf 104462731952136) (lf 12953575611) (lf 12953575611)) (lf 15504007363) (lf 3391859))) (node (node (node (lf 2483200005) (lf 1053941275965161483) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 8633941017687197483062) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 11006410788) (lf 1663051) (lf 1663051)) (lf 2023603)) (node (node (lf 2214731789) (lf 963886877550231636) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 8486421113790339317824) (lf 7449468971) (lf 7449468971)) (lf 5839167571) (lf 3547567)) (node (node (lf 84023517438318590189256710) (lf 8486403077401597247512) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 1008922872280514644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1826911) (lf 3375425)) (node (node (lf 6375596059) (lf 8043735273822407524396) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 122055186694156) (lf 106115691389105) (lf 106115691389105)) (lf 108203214782563847118798918) (lf 3383707))) (node (node (node (lf 1630343) (lf 1053942377423388726) (lf 1630343) (lf 1630343)) (node (lf 11879620745) (lf 8486457137089800208438) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921925) (lf 12349423658) (lf 44535388921925) (lf 44535388921925)) (lf 2023639)) (node (node (lf 1812111379) (lf 1117010364392734806) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446929) (lf 8634085138372831739968) (lf 62126769446929) (lf 62126769446929)) (lf 8043744303020015894674) (lf 3227925)) (node (node (lf 1261025489527685140) (lf 7379508371979579588652) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1414164371814629402) (lf 9150639022727563657306) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 14967070935) (lf 3178833)) (node (node (lf 35736342700049) (lf 8634112148975479734316) (lf 35736342700049) (lf 35736342700049)) (node (lf 5570617411) (lf 87970996813846) (lf 5570617411) (lf 5570617411)) (lf 2040041) (lf 918817895927611416))) (node (node (node (lf 1155211) (lf 102263641997370) (lf 1155211) (lf 1155211)) (node (lf 129204361732267) (lf 9150639002936354357302) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448523) (lf 1507396) (lf 14027448523) (lf 14027448523)) (lf 1810621)) (node (node (lf 29138736029715) (lf 126453166243942) (lf 29138736029715) (lf 29138736029715)) (node (lf 12148170915) (lf 8265123239698251857992) (lf 12148170915) (lf 12148170915)) (lf 65426780905495) (lf 3195173)) (node (node (lf 10404368998033136959498) (lf 8486322023603420708908) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1548475) (lf 828750301493461000) (lf 1548475) (lf 1548475)) (lf 1153045214564942032) (lf 3277151)) (node (node (lf 123708011454617) (lf 864790092018352180) (lf 123708011454617) (lf 123708011454617)) (node (lf 56630687883331) (lf 8560145016600784257046) (lf 56630687883331) (lf 56630687883331)) (lf 925803) (lf 963864887317676076))))) (node (node (node (node (node (lf 286725) (lf 1053936879865249836) (lf 286725) (lf 286725)) (node (lf 6644080675) (lf 7822338320538517733428) (lf 6644080675) (lf 6644080675)) (node (lf 127007083520195) (lf 8781541974282720559126) (lf 127007083520195) (lf 127007083520195)) (lf 630829)) (node (node (lf 9887652990688889487364) (lf 963875882433953856) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 129204361715875) (lf 8633977048683239768122) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966972619) (lf 1071965575314260038) (lf 14966972619) (lf 14966972619)) (lf 17248936127)) (node (node (lf 46732801122309) (lf 128652189499498) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550824099) (lf 1035937872975020104) (lf 12550824099) (lf 12550824099)) (lf 1108007568553951430) (lf 3211559)) (node (node (lf 14698111123) (lf 7379535393577343860780) (lf 14698111123) (lf 14698111123)) (node (lf 1548469) (lf 828753600028393480) (lf 1548469) (lf 1548469)) (lf 1859683) (lf 3490145))) (node (node (node (lf 1597579) (lf 900818890580885556) (lf 1597579) (lf 1597579)) (node (lf 11611185315) (lf 8634112153373526245428) (lf 11611185315) (lf 11611185315)) (node (lf 57729259970569) (lf 1044936279357980704) (lf 57729259970569) (lf 57729259970569)) (lf 7583965233)) (node (node (lf 1302667) (lf 1117002667811340360) (lf 1302667) (lf 1302667)) (node (lf 11068262641749675245580) (lf 1035930176393625658) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 123709085556937) (lf 15972810820) (lf 123709085556937) (lf 123709085556937)) (lf 17248821441)) (node (node (lf 14295670933) (lf 819738702581776408) (lf 14295670933) (lf 14295670933)) (node (lf 34638307581975) (lf 8634112166567665778764) (lf 34638307581975) (lf 34638307581975)) (lf 990912328639266970) (lf 3359031)) (node (node (lf 990879889287708812) (lf 7822320301741961707564) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12819325087) (lf 114358336749576) (lf 12819325087) (lf 12819325087)) (lf 15571108004) (lf 3252619))) (node (node (node (lf 10000375941) (lf 1116991672695062580) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 8633977046484216512566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206509478091) (lf 936849888703545382) (lf 129206509478091) (lf 129206509478091)) (lf 2023543)) (node (node (lf 3288604689) (lf 1053958868151468043) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 8486457142587358347328) (lf 11745452199) (lf 11745452199)) (lf 5839151123) (lf 3260681)) (node (node (lf 118209782161559) (lf 9150503878454858579992) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622839) (lf 8634058128869695373398) (lf 16711622839) (lf 16711622839)) (lf 53332690001951) (lf 3178821)) (node (node (lf 10805829783) (lf 8043744281021662281772) (lf 10805829783) (lf 10805829783)) (node (lf 141300197695649) (lf 90169885884436) (lf 141300197695649) (lf 141300197695649)) (lf 9076843046387410583718) (lf 117656804573195))) (node (node (node (lf 9740205138888510980100) (lf 1116992772206690358) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637881009) (lf 8486466144289054965814) (lf 15637881009) (lf 15637881009)) (node (lf 990906280989769868) (lf 12349472816) (lf 990906280989769868) (lf 990906280989769868)) (lf 2039929)) (node (node (lf 10134659219) (lf 1053962168901124186) (lf 10134659219) (lf 10134659219)) (node (lf 12953460909) (lf 8043699260418551283784) (lf 12953460909) (lf 12953460909)) (lf 1531270608053633044) (lf 3277079)) (node (node (lf 101715631349909) (lf 8264952087519248678956) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015911276699) (lf 1053968764158951526) (lf 105015911276699) (lf 105015911276699)) (lf 53332689952801) (lf 3539285)) (node (node (lf 10625756967207516225552) (lf 1116987273641852972) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235342531) (lf 91269531746326) (lf 15235342531) (lf 15235342531)) (lf 7181459499) (lf 1035911486239457304)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94565516541963) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 7896161325630509187124) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 130851950936086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129856897071)) (node (node (lf 13758505101) (lf 1053947875249963072) (lf 13758505101) (lf 13758505101)) (node (lf 8633859947400709554314) (lf 8633995063081749282874) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845519) (lf 1071971072872398928) (lf 16040845519) (lf 16040845519)) (lf 16577716415)) (node (node (lf 99516071190675) (lf 136347495825419) (lf 99516071190675) (lf 99516071190675)) (node (lf 169328347856932) (lf 8634031101774372962380) (lf 169328347856932) (lf 169328347856932)) (lf 1108007568553853078) (lf 3195179)) (node (node (lf 10805797013) (lf 8043618180232095678508) (lf 10805797013) (lf 10805797013)) (node (lf 35738356244527) (lf 828759097586614280) (lf 35738356244527) (lf 35738356244527)) (lf 7181459523) (lf 3359079))) (node (node (node (lf 7158066364012550996100) (lf 963869282075574283) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 1116991671688364084) (lf 12148121765) (lf 12148121765)) (node (lf 12101532530700077006856) (lf 122056528871456) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 974899)) (node (node (lf 1433735) (lf 1035940071326973963) (lf 1433735) (lf 1433735)) (node (lf 846773498580123788) (lf 7896107289032050409536) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1008921229322191048) (lf 122059750096976) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3227907)) (node (node (lf 47830433718291) (lf 7379562404179991855128) (lf 47830433718291) (lf 47830433718291)) (node (lf 11437512780695877238806) (lf 1117004865827897420) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1810651) (lf 3391803)) (node (node (lf 990895282853150860) (lf 900814490990870572) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1581121) (lf 81373255860236) (lf 1581121) (lf 1581121)) (lf 57731273482279) (lf 3449251))) (node (node (node (lf 73735) (lf 900819990092513334) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 7896125297933001785398) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509461699) (lf 11140628518) (lf 129206509461699) (lf 129206509461699)) (lf 7986798679)) (node (node (lf 10805715085) (lf 1008923973335646294) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 8486466149786613104704) (lf 16040452263) (lf 16040452263)) (lf 14295916739) (lf 3244301)) (node (node (lf 7896026205551489900678) (lf 981868289167409176) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526425) (lf 9150593984532266614870) (lf 12953526425) (lf 12953526425)) (lf 12913148743045081579550) (lf 3260743)) (node (node (lf 12819095707) (lf 9150548925446248644652) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595545760) (lf 9932668948) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 62129454243913) (lf 136348502523915))) (node (node (node (lf 13490135177) (lf 954865384644313146) (lf 13490135177) (lf 13490135177)) (node (lf 1044931881714614408) (lf 9150566945342316298294) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5436465227) (lf 127555160834096) (lf 5436465227) (lf 5436465227)) (lf 25233924200)) (node (node (lf 10403111059) (lf 1035951066443415563) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 8043735289215570313288) (lf 1466419) (lf 1466419)) (lf 120960574963860) (lf 3162395)) (node (node (lf 828746454143238280) (lf 9150395803058917769260) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 855787295844221082) (lf 5903588682303826657288) (lf 855787295844221082) (lf 855787295844221082)) (lf 1585320401457250336) (lf 3473751)) (node (node (lf 10805780625) (lf 7379562419573154644020) (lf 10805780625) (lf 10805780625)) (node (lf 46734412161093) (lf 891813891356016662) (lf 46734412161093) (lf 46734412161093)) (lf 131407411765419) (lf 819749693805658123)))) (node (node (node (node (lf 1335429) (lf 1116987273641295883) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 954862084565925940) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 12349292570) (lf 1646665) (lf 1646665)) (lf 16040943847)) (node (node (lf 13758734477) (lf 954873081225707592) (lf 13758734477) (lf 13758734477)) (node (lf 1417261) (lf 954865383100809274) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 1071984267011932264) (lf 62128917192781) (lf 62128917192781)) (lf 140753998954686)) (node (node (lf 10268876933) (lf 8486276976612030644248) (lf 10268876933) (lf 10268876933)) (node (lf 101716973625493) (lf 963882477960216652) (lf 101716973625493) (lf 101716973625493)) (lf 1558297154224275530) (lf 3244337)) (node (node (lf 10403094669) (lf 9150422824656682041388) (lf 10403094669) (lf 10403094669)) (node (lf 11732417495893935505438) (lf 936849886690279432) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1859779) (lf 3457393))) (node (node (node (lf 4630585349) (lf 1035926879402246196) (lf 4630585349) (lf 4630585349)) (node (lf 1351813) (lf 7379562420672666271798) (lf 1351813) (lf 1351813)) (node (lf 127556839325832) (lf 828755800930730020) (lf 127556839325832) (lf 127556839325832)) (lf 1666396739890462770)) (node (node (lf 1695919) (lf 112157702848523) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 8633977051981774651456) (lf 3288719399) (lf 3288719399)) (lf 1008921229322158224) (lf 3449251)) (node (node (lf 47832446984211) (lf 8633941001194523066392) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651925142) (lf 981901274516242516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832804045) (lf 3277119)) (node (node (lf 6375612447) (lf 918828889500385324) (lf 6375612447) (lf 6375612447)) (node (lf 1441187619047604256) (lf 108861046964236) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 56631493189671) (lf 3187075))) (node (node (node (lf 1122439) (lf 1008906381149601846) (lf 1122439) (lf 1122439)) (node (lf 15637815463) (lf 918834387058524214) (lf 15637815463) (lf 15637815463)) (node (lf 8634058124478226456714) (lf 828759099868315690) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16712130775)) (node (node (lf 11879587985) (lf 1053959969877868630) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446959) (lf 981890279399964736) (lf 62126769446959) (lf 62126769446959)) (lf 14430134419) (lf 3260687)) (node (node (lf 13745439023113) (lf 9150638986443679940632) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 9150639020528540401750) (lf 1531963) (lf 1531963)) (lf 15101321423) (lf 3490121)) (node (node (lf 1318945) (lf 8634085127377715462188) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 127553281785876) (lf 5033730115) (lf 5033730115)) (lf 1908967) (lf 837753102634795032))) (node (node (node (lf 221195) (lf 1035930177937129530) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 8634112154473037873206) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1071961177267748926) (lf 6375989323) (lf 6375989323)) (lf 140754200477880)) (node (node (lf 14161240211) (lf 1053968763756265483) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 8486466154184659615816) (lf 3959873587) (lf 3959873587)) (lf 52232641470487) (lf 3244321)) (node (node (lf 50031738740763) (lf 7822239236948668891180) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559227) (lf 828744803935240200) (lf 12953559227) (lf 12953559227)) (lf 123710025113761) (lf 3440987)) (node (node (lf 15100813457) (lf 8265006135112823734324) (lf 15100813457) (lf 15100813457)) (node (lf 47834058006599) (lf 1044936278686892054) (lf 47834058006599) (lf 47834058006599)) (lf 130857655943338) (lf 900814492534374444)))) (node (node (node (node (lf 1335431) (lf 837768490630152203) (lf 1335431) (lf 1335431)) (node (lf 29140078338083) (lf 8634058110177997701172) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729796874311) (lf 828753601639006240) (lf 57729796874311) (lf 57729796874311)) (lf 16040911023)) (node (node (lf 1187975) (lf 1035937874518523976) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 9150566947541339553850) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901283135817486237712) (lf 13288128580) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2105569)) (node (node (lf 117108257235077) (lf 7084360455804573614104) (lf 117108257235077) (lf 117108257235077)) (node (lf 846777897163456660) (lf 9150566957436944203852) (lf 846777897163456660) (lf 846777897163456660)) (lf 122610245066907) (lf 3424565)) (node (node (lf 12684894349) (lf 8633941012189639344172) (lf 12684894349) (lf 12684894349)) (node (lf 12953575607) (lf 9127362568) (lf 12953575607) (lf 12953575607)) (lf 15772442819) (lf 3424627))) (node (node (node (lf 4630683653) (lf 98963563118599) (lf 4630683653) (lf 4630683653)) (node (lf 12148056197) (lf 864791191529979958) (lf 12148056197) (lf 12148056197)) (node (lf 58829979623499) (lf 108862657576996) (lf 58829979623499) (lf 58829979623499)) (lf 1859795)) (node (node (lf 3288473613) (lf 981901276059746388) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 8633995066380284166208) (lf 4228243495) (lf 4228243495)) (lf 6107603027) (lf 3383707)) (node (node (lf 84023517546408279781031942) (lf 900803495874592792) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416639157) (lf 9150621005030519259220) (lf 12416639157) (lf 12416639157)) (lf 53332690034775) (lf 3408193)) (node (node (lf 4228112407) (lf 8265096202707324796972) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389089) (lf 828744804740546580) (lf 106115691389089) (lf 106115691389089)) (lf 108203214782563847118798886) (lf 83571943604235))) (node (node (node (lf 1122313) (lf 1053942377691824182) (lf 1122313) (lf 1122313)) (node (lf 15637815461) (lf 8634031089679745056822) (lf 15637815461) (lf 15637815461)) (node (lf 5436448837) (lf 1044936280029069354) (lf 5436448837) (lf 5436448837)) (lf 2023607)) (node (node (lf 1812127763) (lf 1008926172358901850) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 1008911877164236864) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1744981) (lf 3277077)) (node (node (lf 1261021641035644936) (lf 7527082324569524437036) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1414162721943142426) (lf 1117012562409291866) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 14967070927) (lf 3375445)) (node (node (lf 53330676293657) (lf 1035922479812231212) (lf 53330676293657) (lf 53330676293657)) (node (lf 6644359235) (lf 6272631657866327261206) (lf 6644359235) (lf 6644359235)) (lf 1908937) (lf 954846692946640920))) (node (node (node (lf 1269899) (lf 102262098051083) (lf 1269899) (lf 1269899)) (node (lf 102815948431523) (lf 1116992771199991862) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 936857586492899398) (lf 14027448519) (lf 14027448519)) (lf 17181671612)) (node (node (lf 46730922074131) (lf 1117019160485757030) (lf 46730922074131) (lf 46730922074131)) (node (lf 12148170899) (lf 981894677446475848) (lf 12148170899) (lf 12148170899)) (lf 12618104422856248672326) (lf 3227941)) (node (node (lf 85232590957989897410068490) (lf 8633895976193365557292) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559221) (lf 87970057289736) (lf 12953559221) (lf 12953559221)) (lf 1013431976714698912) (lf 3318163)) (node (node (lf 123708011454609) (lf 8043681235024925491252) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687948871) (lf 10066886678) (lf 56630687948871) (lf 56630687948871)) (lf 876621) (lf 981879282806915083))))) (node (node (node (node (node (lf 548869) (lf 1053936877918584843) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 8633995059783214399540) (lf 2886000675) (lf 2886000675)) (node (lf 127008023060679) (lf 114359276273686) (lf 127008023060679) (lf 127008023060679)) (lf 1957999)) (node (node (lf 9887797105876965343236) (lf 981890280943468608) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 129205167055019) (lf 900822187572265018) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714443) (lf 13557497930) (lf 16040714443) (lf 16040714443)) (lf 17248805055)) (node (node (lf 10182836929063844724740) (lf 1117021358502264843) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550824083) (lf 1053952271484534856) (lf 12550824083) (lf 12550824083)) (lf 999917328870719638) (lf 3227943)) (node (node (lf 14698373275) (lf 7527109346167288709164) (lf 14698373275) (lf 14698373275)) (node (lf 1548461) (lf 91268592222216) (lf 1548461) (lf 1548461)) (lf 7181492323) (lf 3514795))) (node (node (node (lf 1335443) (lf 918833285130780683) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 1035926877858742324) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 10737975328) (lf 57729796874249) (lf 57729796874249)) (lf 13577312605488242360368)) (node (node (lf 1433739) (lf 954875276826345483) (lf 1433739) (lf 1433739)) (node (lf 97318390292621) (lf 1053944574903140410) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724066449) (lf 114362497499206) (lf 114912724066449) (lf 114912724066449)) (lf 3162371)) (node (node (lf 7822230218758660702340) (lf 7527109335172172431384) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437260579116744491030) (lf 1035940071998275660) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15101305051) (lf 3408183)) (node (node (lf 990895282853200020) (lf 7896107278036934131756) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12819292335) (lf 122054918258696) (lf 12819292335) (lf 12819292335)) (lf 1851556) (lf 3375481))) (node (node (node (lf 11074117765) (lf 837769595309211702) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 900819988549009462) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410282221763) (lf 12349390886) (lf 120410282221763) (lf 120410282221763)) (lf 8121147495)) (node (node (lf 5436088337) (lf 116555749425163) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 8634031095177303195712) (lf 12819226795) (lf 12819226795)) (lf 6107586579) (lf 3293449)) (node (node (lf 118209782145171) (lf 8634031073187070640152) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526453) (lf 981902374027870294) (lf 12953526453) (lf 12953526453)) (lf 52232909938767) (lf 3227973)) (node (node (lf 12819112095) (lf 8486466138791496826924) (lf 12819112095) (lf 12819112095)) (node (lf 141300197630113) (lf 96766955749396) (lf 141300197630113) (lf 141300197630113)) (lf 9076870067985174806694) (lf 119855827861515))) (node (node (node (lf 9740205143286557491204) (lf 864793392096739386) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637815433) (lf 8634040096878999814198) (lf 15637815433) (lf 15637815433)) (node (lf 120960038027404) (lf 11811717168) (lf 120960038027404) (lf 120960038027404)) (lf 206716307161192)) (node (node (lf 10403094675) (lf 119854284357643) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 8633995070778330677320) (lf 11879686289) (lf 11879686289)) (lf 14765695186) (lf 3293463)) (node (node (lf 6789122479188201341064) (lf 8486313016404165951532) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015911211163) (lf 9150639029324633423974) (lf 105015911211163) (lf 105015911211163)) (lf 193520556818512) (lf 3359063)) (node (node (lf 10805829785) (lf 819754095744565300) (lf 10805829785) (lf 10805829785)) (node (lf 14161633475) (lf 93468555034646) (lf 14161633475) (lf 14161633475)) (lf 61030076604459) (lf 83571944325144)))) (node (node (node (node (lf 1106053) (lf 94567329038380) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 8043735278220454035508) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 8560289131788860375062) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 61030076833871)) (node (node (lf 112711552868493) (lf 105560632983563) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913991695816810634) (lf 918836586081779770) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1712209) (lf 14899675230) (lf 1712209) (lf 1712209)) (lf 16040845503)) (node (node (lf 117108257235091) (lf 136348770959472) (lf 117108257235091) (lf 117108257235091)) (node (lf 169328347856916) (lf 954875278705459276) (lf 169328347856916) (lf 169328347856916)) (lf 9076798001593970114710) (lf 3244331)) (node (node (lf 10805797005) (lf 8264979109117012951084) (lf 10805797005) (lf 10805797005)) (node (lf 35738356211759) (lf 96766150443016) (lf 35738356211759) (lf 35738356211759)) (lf 13060772241828601151522) (lf 3457383))) (node (node (node (lf 872488965) (lf 981883683873701940) (lf 872488965) (lf 872488965)) (node (lf 11611185285) (lf 7527109351664846848054) (lf 11611185285) (lf 11611185285)) (node (lf 127557309112518) (lf 127554087092256) (lf 127557309112518) (lf 127557309112518)) (lf 811091)) (node (node (lf 1695879) (lf 1053954470104891403) (lf 1695879) (lf 1695879)) (node (lf 846771849111306380) (lf 8043681241621995257920) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8265082710607389065360) (lf 127557308317776) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3252619)) (node (node (lf 30238650343447) (lf 7822284261949826400280) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512784544503480342) (lf 8634040113371674230868) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 15101305045) (lf 3440955)) (node (node (lf 2214846491) (lf 9150485875051465343020) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 82472767504396) (lf 35738356162593) (lf 35738356162593)) (lf 61029942616103) (lf 3473785))) (node (node (node (lf 188423) (lf 954863185621057590) (lf 188423) (lf 188423)) (node (lf 12416508069) (lf 8265060179407863906358) (lf 12416508069) (lf 12416508069)) (node (lf 129207314768067) (lf 108862791794726) (lf 129207314768067) (lf 129207314768067)) (lf 7986798647)) (node (node (lf 14026940557) (lf 1035945571099918422) (lf 14026940557) (lf 14026940557)) (node (lf 16040583343) (lf 8634040102376557953088) (lf 16040583343) (lf 16040583343)) (lf 14295916691) (lf 3162383)) (node (node (lf 7896026205551422750854) (lf 8634112137980363456536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711688377) (lf 8634112172065223917654) (lf 16711688377) (lf 16711688377)) (lf 123710025195735) (lf 3293511)) (node (node (lf 14966579355) (lf 8634058105779951190060) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595480224) (lf 108861583835156) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 66527500755017) (lf 774702707851493400))) (node (node (node (lf 7379382255801213173892) (lf 963872583899070522) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044936279761125512) (lf 8634085132875273601078) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5436465223) (lf 891817192172601406) (lf 5436465223) (lf 5436465223)) (lf 141303956185273)) (node (node (lf 12013723795) (lf 1053965467167572064) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 8634031099575349706824) (lf 3691421747) (lf 3691421747)) (lf 14765695124) (lf 3244315)) (node (node (lf 828750302635278472) (lf 6863008545114027376684) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 855787295844155546) (lf 76974940848136) (lf 855787295844155546) (lf 855787295844155546)) (lf 193520556703776) (lf 3490135)) (node (node (lf 12953329817) (lf 7822284277342989189172) (lf 12953329817) (lf 12953329817)) (node (lf 46734143692805) (lf 936849887629803542) (lf 46734143692805) (lf 46734143692805)) (lf 129207851638955) (lf 837764092583575559)))) (node (node (node (node (lf 1597573) (lf 819754097288069172) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 8043744285419708792884) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 10335322138) (lf 44535120453701) (lf 44535120453701)) (lf 16040943823)) (node (node (lf 7527046280383705464964) (lf 963880280480464968) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 8634040099078023069754) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 12751241278) (lf 62128917192777) (lf 62128917192777)) (lf 140753462083774)) (node (node (lf 12147957909) (lf 8633850929201975492632) (lf 12147957909) (lf 12147957909)) (node (lf 846777897163571364) (lf 9150548943038434689100) (lf 846777897163571364) (lf 846777897163571364)) (lf 1558297154224275482) (lf 3309873)) (node (node (lf 10805747853) (lf 7822284272944942678060) (lf 10805747853) (lf 10805747853)) (node (lf 11732412989545260630046) (lf 12349145096) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1859747) (lf 3482023))) (node (node (node (lf 2483134469) (lf 1035926877187244043) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 7896071254737473241142) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044949476249747592) (lf 855785095276511268) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 2023651)) (node (node (lf 7600842271574581133446) (lf 112159515082828) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 900825486107148352) (lf 3154468903) (lf 3154468903)) (lf 1008921229187940496) (lf 3482023)) (node (node (lf 47832447049751) (lf 864774698855563288) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 9150566961834990714964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1810645) (lf 3309887)) (node (node (lf 2080595991) (lf 9150503889449974857772) (lf 2080595991) (lf 2080595991)) (node (lf 175926222913568) (lf 111060070252556) (lf 175926222913568) (lf 175926222913568)) (lf 61029808136231) (lf 3219847))) (node (node (node (lf 1237127) (lf 1035927978913873974) (lf 1237127) (lf 1237127)) (node (lf 15637880999) (lf 9150503894947532996662) (lf 15637880999) (lf 15637880999)) (node (lf 8634058124478159274122) (lf 101166478819370) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16712130743)) (node (node (lf 14027071633) (lf 117656804786262) (lf 14027071633) (lf 14027071633)) (node (lf 62126769446957) (lf 9150566950839874437184) (lf 62126769446957) (lf 62126769446957)) (lf 14698569923) (lf 3293455)) (node (node (lf 18143619768329) (lf 1116976278525575192) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576050203) (lf 1117010363386036310) (lf 34638576050203) (lf 34638576050203)) (lf 15101321375) (lf 3244363)) (node (node (lf 35736342749209) (lf 1008900882047959084) (lf 35736342749209) (lf 35736342749209)) (node (lf 6644342851) (lf 7305604289999667413014) (lf 6644342851) (lf 6644342851)) (lf 15638257865) (lf 864774700399067160))) (node (node (node (lf 352267) (lf 1035930175722176523) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 1035927977370370102) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 108863999754308) (lf 6375989319) (lf 6375989319)) (lf 2105565)) (node (node (lf 7748434236364146507923) (lf 126452897808486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 8634040106774604464200) (lf 12282405043) (lf 12282405043)) (lf 47834326425623) (lf 3277089)) (node (node (lf 50031738707987) (lf 7896026213243641315372) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685107381) (lf 82472499068936) (lf 12685107381) (lf 12685107381)) (lf 123709890896033) (lf 3490139)) (node (node (lf 15101075617) (lf 8486367063997741006900) (lf 15101075617) (lf 15101075617)) (node (lf 56630151028807) (lf 1071957876451164182) (lf 56630151028807) (lf 56630151028807)) (lf 129207784521898) (lf 918828887084204043)))) (node (node (node (node (lf 1597575) (lf 864790093561856052) (lf 1597575) (lf 1597575)) (node (lf 29140078338053) (lf 981883682330198068) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120453641) (lf 891813892027105312) (lf 44535120453641) (lf 44535120453641)) (lf 1076488969238724782)) (node (node (lf 1302673) (lf 1053952273028038728) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 8634085135074296856634) (lf 3288703013) (lf 3288703013)) (node (lf 114912858317001) (lf 13959299140) (lf 114912858317001) (lf 114912858317001)) (lf 2105537)) (node (node (lf 117110136316053) (lf 7896017195049270280216) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 8634085144969901506636) (lf 1499191) (lf 1499191)) (lf 999920078253867210) (lf 3473717)) (node (node (lf 14832377997) (lf 864785693971841068) (lf 14832377997) (lf 14832377997)) (node (lf 12953575599) (lf 108860778528776) (lf 12953575599) (lf 12953575599)) (lf 15772442787) (lf 3473779))) (node (node (node (lf 4630814725) (lf 98965107114036) (lf 4630814725) (lf 4630814725)) (node (lf 56628540137507) (lf 7822320307239519846454) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291179273090748661770) (lf 114360215797796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1859763)) (node (node (lf 2214731785) (lf 1008922873824018516) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 918839884616663104) (lf 7449468967) (lf 7449468967)) (lf 5704933443) (lf 3178761)) (node (node (lf 100615582834835) (lf 9150485864056349065240) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107974297) (lf 1053958868554301524) (lf 101717107974297) (lf 101717107974297)) (lf 53332690034767) (lf 3440961)) (node (node (lf 6375596055) (lf 8634031084182186917932) (lf 6375596055) (lf 6375596055)) (node (lf 106115691323553) (lf 82473304375316) (lf 106115691323553) (lf 106115691323553)) (lf 108203214755541699262988326) (lf 102263641554955))) (node (node (node (lf 40133852209157) (lf 100064618741814) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416491657) (lf 954863184077553718) (lf 12416491657) (lf 12416491657)) (node (lf 114912724082829) (lf 11409063978) (lf 114912724082829) (lf 114912724082829)) (lf 16577781975)) (node (node (lf 3422740499) (lf 1035947770123173978) (lf 3422740499) (lf 3422740499)) (node (lf 11216124826914795126800) (lf 8634112159970596012096) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 46734814781461) (lf 3162391)) (node (node (lf 1261025489527685128) (lf 7822230229749414133804) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105016045559979) (lf 1053965465624068192) (lf 105016045559979) (lf 105016045559979)) (lf 14967038159) (lf 3391829)) (node (node (lf 53330676293649) (lf 9150620983040286703660) (lf 53330676293649) (lf 53330676293649)) (node (lf 6644392003) (lf 828752501456273430) (lf 6644392003) (lf 6644392003)) (lf 16712016073) (lf 963853892201398296))) (node (node (node (lf 1400971) (lf 102263910432826) (lf 1400971) (lf 1400971)) (node (lf 129204227498147) (lf 8265006138411358617658) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966989007) (lf 13289062470) (lf 14966989007) (lf 14966989007)) (lf 17249001695)) (node (node (lf 46732801122323) (lf 1117019159478976523) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550856883) (lf 9150566955237920948296) (lf 12550856883) (lf 12550856883)) (lf 12618104422856248672278) (lf 3260709)) (node (node (lf 12550660251) (lf 819749697698054188) (lf 12550660251) (lf 12550660251)) (node (lf 12953559213) (lf 8560009900915381501960) (lf 12953559213) (lf 12953559213)) (lf 1153045214564941984) (lf 3375457)) (node (node (lf 8265006124671624741008) (lf 8486403092794760036404) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 98530627489893313900199942) (lf 108861718052886) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 876589) (lf 1008900883591462956))))) (node (node (node (node (node (lf 286739) (lf 1053936880133685292) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 918833287546896436) (lf 3422871587) (lf 3422871587)) (node (lf 127008023044291) (lf 122055857782806) (lf 127008023044291) (lf 127008023044291)) (lf 62129856929895)) (node (node (lf 81000834017446539126980612) (lf 1008911878707740736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167022243) (lf 7896125300132025040954) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972615) (lf 1044946176573243466) (lf 14966972615) (lf 14966972615)) (lf 16577847519)) (node (node (lf 10182981044251920580612) (lf 1117021359777448042) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 6863008549520194945170) (lf 9150639012831959007304) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1108007568553951382) (lf 3309863)) (node (node (lf 120409073868947) (lf 7822257251347178405932) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 8191102041038283653128) (lf 1564735) (lf 1564735)) (lf 6913024067) (lf 3539297))) (node (node (node (lf 1597587) (lf 954862086109429812) (lf 1597587) (lf 1597587)) (node (lf 11611185315) (lf 1053941276368257076) (lf 11611185315) (lf 11611185315)) (node (lf 12101532530700077023300) (lf 108862389141536) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 974947)) (node (node (lf 1695883) (lf 963882479503720524) (lf 1695883) (lf 1695883)) (node (lf 103915460059301) (lf 1116994970223247418) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085556881) (lf 122059079008326) (lf 123709085556881) (lf 123709085556881)) (lf 3187075)) (node (node (lf 1237015) (lf 8633913979596758794264) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 1053954470507790412) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 14832853205) (lf 3522871)) (node (node (lf 990895282853200012) (lf 8043681230626878980140) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12819292319) (lf 127552476479496) (lf 12819292319) (lf 12819292319)) (lf 1900708) (lf 3408249))) (node (node (node (lf 11074183301) (lf 837769590141796363) (lf 11074183301) (lf 11074183301)) (node (lf 12282355879) (lf 9150485880549023481910) (lf 12282355879) (lf 12282355879)) (node (lf 129206375243971) (lf 999900283486847014) (lf 129206375243971) (lf 129206375243971)) (lf 8121147479)) (node (node (lf 5436219409) (lf 1117009264881107028) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 954868681635692608) (lf 16040452267) (lf 16040452267)) (lf 14430150867) (lf 3178765)) (node (node (lf 7895918115861830975622) (lf 954846691403137048) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 9150566962934502342742) (lf 12416622745) (lf 12416622745)) (lf 52232909938719) (lf 3211591)) (node (node (lf 14966595743) (lf 8634040091381441675308) (lf 14966595743) (lf 14966595743)) (node (lf 7121298999747529801888) (lf 12349243412) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1908841) (lf 123154362793995))) (node (node (node (lf 9740205143287027277830) (lf 864793387331960843) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15637880969) (lf 963870383332311094) (lf 15637880969) (lf 15637880969)) (node (lf 120960239378572) (lf 108863462883376) (lf 120960239378572) (lf 120960239378572)) (lf 206716307161192)) (node (node (lf 12013707411) (lf 1117012563415990362) (lf 12013707411) (lf 12013707411)) (node (lf 12953460881) (lf 918844282663174216) (lf 12953460881) (lf 12953460881)) (lf 120960574963860) (lf 3408153)) (node (node (lf 720660063086346376) (lf 8633886968994110799916) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 102816351084699) (lf 1117019159479058534) (lf 102816351084699) (lf 102816351084699)) (lf 193520556818464) (lf 3408215)) (node (node (lf 15100813471) (lf 7084387492795500675124) (lf 15100813471) (lf 15100813471)) (node (lf 15235375299) (lf 96767089967126) (lf 15235375299) (lf 15235375299)) (lf 58830516477995) (lf 1116976279532273688)))) (node (node (node (node (lf 1138821) (lf 1116987273641295879) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 8486457135990288580660) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 8781695096670051434518) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 61030076833839)) (node (node (lf 11610988677) (lf 1116998269764829248) (lf 11610988677) (lf 11610988677)) (node (lf 8633913990596238000266) (lf 8486457139288823463994) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192783) (lf 15570763880) (lf 62128917192783) (lf 62128917192783)) (lf 140753999085790)) (node (node (lf 12147925139) (lf 6862963498122637312024) (lf 12147925139) (lf 12147925139)) (node (lf 1387137825643986964) (lf 9150539935839179931724) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1794139) (lf 3457325)) (node (node (lf 12684894363) (lf 8633913990591875072044) (lf 12684894363) (lf 12684894363)) (node (lf 35738356211743) (lf 101164197117960) (lf 35738356211743) (lf 35738356211743)) (lf 1892579) (lf 3285391))) (node (node (node (lf 1409359877) (lf 981883680853491723) (lf 1409359877) (lf 1409359877)) (node (lf 1417381) (lf 8043618185729653817398) (lf 1417381) (lf 1417381)) (node (lf 114362699792520) (lf 6272640672762163413028) (lf 114362699792520) (lf 114362699792520)) (lf 811059)) (node (node (lf 1433759) (lf 1053954472319729740) (lf 1433759) (lf 1433759)) (node (lf 846773498580074636) (lf 8265042170506912530496) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 941365585509941392) (lf 130855843250256) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293443)) (node (node (lf 47830836387863) (lf 7896071238244798824472) (lf 47830836387863) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 963886876006727764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101305037) (lf 3506491)) (node (node (lf 2214846487) (lf 8043699245025388494892) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028272) (lf 12349177868) (lf 175926223028272) (lf 175926223028272)) (lf 57731273252903) (lf 3506553))) (node (node (node (lf 319495) (lf 963870384875814966) (lf 319495) (lf 319495)) (node (lf 11208532105) (lf 8486421108292781178934) (lf 11208532105) (lf 11208532105)) (node (lf 8043708269824413548682) (lf 114360350015526) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7986667575)) (node (node (lf 10805715081) (lf 1035945568885194763) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 963875880890449984) (lf 1450033) (lf 1450033)) (lf 14698602707) (lf 3211535)) (node (node (lf 1253401) (lf 1035911484695953432) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 1035945569556414550) (lf 16711622809) (lf 16711622809)) (lf 15101321435) (lf 3408201)) (node (node (lf 12819095703) (lf 981879284283686956) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933327044768) (lf 114359142055956) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 66528037642313) (lf 810731504870522904))) (node (node (node (lf 1138699) (lf 981886982408585274) (lf 1138699) (lf 1138699)) (node (lf 1044936280432230536) (lf 1008906379606097974) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 6376005711) (lf 936853188446388286) (lf 6376005711) (lf 6376005711)) (lf 140754200477928)) (node (node (lf 14161207443) (lf 123154362925152) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 954873079682203720) (lf 3959857203) (lf 3959857203)) (lf 1761367) (lf 3293467)) (node (node (lf 828750302635262088) (lf 7379517379178834346028) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 846779546229620890) (lf 828743704423596040) (lf 846779546229620890) (lf 846779546229620890)) (lf 123710025212113) (lf 3359067)) (node (node (lf 15100813465) (lf 7896071253637961613364) (lf 15100813465) (lf 15100813465)) (node (lf 11953832472922519257092) (lf 12349259798) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 130857656139978) (lf 837764092583575563)))) (node (node (node (node (lf 1138823) (lf 819754091852234763) (lf 1138823) (lf 1138823)) (node (lf 15235113123) (lf 8634040095779488186420) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 108861986488346) (lf 57729259987013) (lf 57729259987013)) (lf 16040943791)) (node (node (lf 81605370723245044590002182) (lf 981894678989979720) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288703019) (lf 963872582355566650) (lf 3288703019) (lf 3288703019)) (node (lf 62128917192721) (lf 108864402407486) (lf 62128917192721) (lf 62128917192721)) (lf 135255903944894)) (node (node (lf 14295441557) (lf 774702706307989528) (lf 14295441557) (lf 14295441557)) (node (lf 846777897163571348) (lf 8634058123372137234508) (lf 846777897163571348) (lf 846777897163571348)) (lf 1558295504352788506) (lf 3375413)) (node (node (lf 12684894357) (lf 7896071249239915102252) (lf 12684894357) (lf 12684894357)) (node (lf 106115691405495) (lf 999900281473581064) (lf 106115691405495) (lf 106115691405495)) (lf 15772475619) (lf 3359091))) (node (node (node (lf 4630618117) (lf 1053941275965161479) (lf 4630618117) (lf 4630618117)) (node (lf 12148121765) (lf 8486367065097252634678) (lf 12148121765) (lf 12148121765)) (node (lf 127557309112456) (lf 12349374500) (lf 127557309112456) (lf 127557309112456)) (lf 2023635)) (node (node (lf 1140957193) (lf 1117004866834595916) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 9150485886046581620800) (lf 4228243499) (lf 4228243499)) (lf 1728595) (lf 3514795)) (node (node (lf 84022336846697872777953286) (lf 8043681219631762702360) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 8634085149367948017748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810637) (lf 3350935)) (node (node (lf 4228112411) (lf 7896161321232462676012) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421881) (lf 114358605185036) (lf 106115691421881) (lf 106115691421881)) (lf 65427854647335) (lf 3416479))) (node (node (node (lf 1368199) (lf 1035927976698888203) (lf 1368199) (lf 1368199)) (node (lf 12416589989) (lf 7896161326730020814902) (lf 12416589989) (lf 12416589989)) (node (lf 1679437) (lf 891813892698193962) (lf 1679437) (lf 1679437)) (lf 2023655)) (node (node (lf 1543675923) (lf 117657073221718) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672337) (lf 8486511185782886891584) (lf 62125695672337) (lf 62125695672337)) (lf 14698569875) (lf 3326223)) (node (node (lf 18143619751945) (lf 6862999537914772619308) (lf 18143619751945) (lf 18143619751945)) (node (lf 1414164371814629418) (lf 1053962167089184858) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 122610245099727) (lf 3342667)) (node (node (lf 53330676293663) (lf 9150593961442522431532) (lf 53330676293663) (lf 53330676293663)) (node (lf 5033746499) (lf 828750302432985110) (lf 5033746499) (lf 5033746499)) (lf 16712016073) (lf 900803497418096664))) (node (node (node (lf 614411) (lf 1053944574500093963) (lf 614411) (lf 614411)) (node (lf 102816082665643) (lf 1053942375879884854) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 114361557975108) (lf 7449731143) (lf 7449731143)) (lf 2105533)) (node (node (lf 1220629) (lf 126451354222603) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 963880278936961096) (lf 12550840499) (lf 12550840499)) (lf 52232641372183) (lf 3178789)) (node (node (lf 10404224882845061103626) (lf 8043600165833586163756) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12685107373) (lf 6125039683181291503624) (lf 12685107373) (lf 12685107373)) (lf 141302345375905) (lf 3162463)) (node (node (lf 123705863905425) (lf 8633941016587685855284) (lf 123705863905425) (lf 123705863905425)) (node (lf 56630687899719) (lf 104463671476246) (lf 56630687899719) (lf 56630687899719)) (lf 1071985919098699946) (lf 954857684640038923)))) (node (node (node (node (lf 1204363) (lf 864790088797028363) (lf 1204363) (lf 1204363)) (node (lf 10773132750418740527108) (lf 8634085131775761973300) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259986953) (lf 12349341728) (lf 57729259986953) (lf 57729259986953)) (lf 7584210993)) (node (node (lf 1433745) (lf 109960223391816) (lf 1433745) (lf 1433745)) (node (lf 3288702989) (lf 1008908578629353530) (lf 3288702989) (lf 3288702989)) (node (lf 123709085573325) (lf 14898937924) (lf 123709085573325) (lf 123709085573325)) (lf 17249018081)) (node (node (lf 12147925125) (lf 810731503327019032) (lf 12147925125) (lf 12147925125)) (node (lf 34638307680295) (lf 1008918474234003532) (lf 34638307680295) (lf 34638307680295)) (lf 999920078253867162) (lf 3506485)) (node (node (lf 12684796045) (lf 9150449846254446313516) (lf 12684796045) (lf 12684796045)) (node (lf 12819325111) (lf 8191246156226359771144) (lf 12819325111) (lf 12819325111)) (lf 1900770) (lf 3506547))) (node (node (node (lf 9463472261) (lf 98963563118603) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 8043681236124437119030) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813212455107) (lf 8781442903887011250214) (lf 113813212455107) (lf 113813212455107)) (lf 1728691)) (node (node (lf 3288473609) (lf 1035944471588290644) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 7896161332227578953792) (lf 11879702699) (lf 11879702699)) (lf 6107619411) (lf 3211529)) (node (node (lf 118207768879251) (lf 8633995044390051610648) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526455) (lf 9150639019429028773972) (lf 12953526455) (lf 12953526455)) (lf 53332690034719) (lf 3522881)) (node (node (lf 6375858207) (lf 954857686519414828) (lf 6375858207) (lf 6375858207)) (node (lf 106115557171361) (lf 828750302298767380) (lf 106115557171361) (lf 106115557171361)) (lf 131407277777095) (lf 109960223064075))) (node (node (node (lf 9739988966106397196292) (lf 100063074762763) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637880997) (lf 9150539923744552026166) (lf 15637880997) (lf 15637880997)) (node (lf 120960239378634) (lf 101166881472560) (lf 120960239378634) (lf 120960239378634)) (lf 16577781943)) (node (node (lf 5570224147) (lf 1035947767908483083) (lf 5570224147) (lf 5570224147)) (node (lf 11879702701) (lf 1053947873438023744) (lf 11879702701) (lf 11879702701)) (lf 186922681647172) (lf 3211543)) (node (node (lf 1261025489527668744) (lf 7896017206044386557996) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105016045559963) (lf 9150639026026098540640) (lf 105016045559963) (lf 105016045559963)) (lf 8265145767599913156766) (lf 3424597)) (node (node (lf 10625612834976808763408) (lf 1053936878321745964) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13624729795) (lf 90170020102166) (lf 13624729795) (lf 13624729795)) (lf 1925227) (lf 981868290710913048))) (node (node (node (lf 1663115) (lf 1116994971229945914) (lf 1663115) (lf 1663115)) (node (lf 129205167038635) (lf 8486367067296275890234) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040730831) (lf 999907981276201030) (lf 16040730831) (lf 16040730831)) (lf 17249001663)) (node (node (lf 46730922074117) (lf 128651921064042) (lf 46730922074117) (lf 46730922074117)) (node (lf 12282388643) (lf 1008916275210747976) (lf 12282388643) (lf 12282388643)) (lf 12618104419007622332438) (lf 3309861)) (node (node (lf 14698143899) (lf 9150404810258172526636) (lf 14698143899) (lf 14698143899)) (node (lf 1581245) (lf 828752500516749320) (lf 1581245) (lf 1581245)) (lf 9445746397716005126304) (lf 3408225)) (node (node (lf 2617548835) (lf 8633977045384704884788) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 8191246163922941165590) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 925773) (lf 1035922479140667403))))))
set_option maxRecDepth 524288 in
private def p22267 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e86328866e8f3f0b34347479d88f6104224cc75909311e6e3b687968f2b1b0402f4731835a00bc39847918d32335a3a6c69b0cb21544347470d8df61c32388c2b3006b02ec01a829b0e210cde66984b2865f0cbc31c833687ff1d341ff471180e21c42356c0710d591e3e02787b6800b0acc002478d835e352a3c2c0711ac51b960d786e48da30ad436840638096018a02fc04b00bd0196025806480c3012c030417780e605da120c04f0481021e0388086811301c4044427580ea09d20bcc07302f105ee039817a87ff01441ff408380e2020a21ec07708790ff602883fc848b013c122413b809a04ea09cc04d027104de0268136810b01c404247698f561e6a3a0c7ab0ed11aae3d186aa8df71e8c37d46d98f461b62366c7b30d991a963d986a48e7f1d0439f47218e821c823c1c7850f051dd63c287748edb1e143b647618f0a1d823a9c7850ea51e2e3ca878c8ea31e543a846af8f721aba3bdc7b90f151cde39b87908b1b1dec2c646ff8ef61bfa3bcc78f0ef11bd63c786f48d531ed435446f98f6a1be2319c7a10c651e5e3cf86328f131e7431946af8f2e18ca2c6c7890b19002e357800a8d571aac00546a98d52002a352c6a500151cc605e804b0e6134b606d804d1a9133f603e8cfc99ff01f467f42a780fa0a9a227c07f089d025603c809488a301fc228424b80ae092a148c07d05210a2603e8288851701f4145428d80fa0a32661c07d19850a3e03e828e88170164205414b80aa052a0a6c055029901b6029806c829301540a4414780aa051a206c0590819103e02c840e881301642044ce187be338265ac0571969331634d867a8e63359402f471d8b3600aa387c71d0f2a1c3a0d1c0bf1a5906860d1867903411c16329866e8823016420843cf81aa12ba1c8c2bb009e06dc1c88d390e0a1e8c39843c7879e19dc1e340078376001a3abc7370ead1bae3d986ea81eb04f407a46d380fa3312121c04f0485025e36980968d5b1ab404342e185c202d236dc78f0db5353e1a0833088a701fc2294715812e1c5409c445580fe11526a1c323000d001605f84750b5e001269ec6ad01051b5e36b8096800b107c02580048d9b1b3404b47b79a7a090a3ccc7b70f3218ca383c04b0e0d0e461aa839080cf012c03347078062017a372c155017a0acc003c04b0dca1dec3838241000e000c6a146e580961b143728d4e8e671e3c3994d458dc21bb23a2c00b012e351435447358f461d12377c7350ef61bba356c6ad012d1b3e36780969acf35741da4d659aaa077a6b1c04b016e020c0308d618d821b2a6afc4bf0a761452395c7b70e5535763d4873c9a6712ec69946b78d6e1d8225ac4b50acd1dc63db87708f531eac3d446d58daa025a3aec7b70eb91ca6177830c8d770ebc35d87289a5734ac1854d5b85de0c2a6acc47f01691c2e13a80971a8a1c2a6abc7a30e09355637986c18f461b02696c04f1a59354e3dc87289aa334ac3334d2d805e017a3a4cd2d0ccd1b263da86c88da301d402782051aa209d438187b50e151b1e0fa83d08d5b1b343d986c6808300fc02081a88d4f1b4404b4005812e1b3436886a70d5a1af43a4800500c51d36383877b0e99354610282429a9f017c00081368e23020c16d86c90f6a1c426a6c47901691b863d186e08e2b1b843d186d08d631ac438a4005800a0ffa36ec7b30db9352e0268031017a05546a0c05f0f27025c3c986bc8e0335043804d49836a04da6a3c7b30e0135163da86ce9a8704dc02f86dd1a831ecc35e4d3b80fa34ea66fc07f19bd34fe35887069a7b1c1c04b86b10da934ee162828c9a73081412047938f661b3235ac6b50f2534de2fc89e2831301ec0c44d35892a173c67b47278a66139235cc6b90e4d34ce27087610cd21ade35b87ae9a63022c2334d2f8ec20bbc35b871f0619343668687289a5b0c34695c7a70e331edc38c4d298f4e19a2359c7a90d661cf41d74d2789721382692c64b07ee13ea691c0f706193486318830c8e73084401546bb8d761ce268fc4bb0a2934760ed83b09a371ce4391c7b90e45346625f85149a2f131c68ac535022e139a689c2ed06193446294867a9a1f04c4194479b8f3618ca3afc7ab0ebd1ba635b86e88edf1ee43b74d0d8f721e92685c4fb1a131d6c3b2c7b90ec9341e1b5836d06060a2a38dc7ab0e3534163278d03826213f2680c37f0cf533fe162828899fb0b0c1454cfb8a66117a67cc5290892117a67bc66519eb159425ac7a90f561e02255c4ab014212d2679c4b909bd33c6107820d06dd33be1b5836f00fa0834162828a854f0834153828899db0e641b5450b87be142a675c07f09020f7c22a441b9746106c5ce4ce986ee0dba673c69d06fa19ea371c78f0dc533961ba82f70629338e05380ad0055084610782110c81338602c84810811337e241845499bb14bc2314cdb8c6a18ec28347778f661dda66cc52f08cd335e328867299ab11f4259450b80fe120422745058a1618dc2824cd38aee15d433d45718ae215bc33d4cd18462169a667c23b045200aa666c53719970e1433d4cc986fe331e29b867a998b0b1c1464cc384260a22254c52f0cf5128625084a9016933063238668997f19243344cbd899613340154cbb8cd218ac1854cb9997217f41188a26997308bc1188968996f0bcc1c48356996b084c161824a996714ec658c4bf0a25) (ReplayFast.packedGroup 6 0xd5a66ec8d711aa3372718c8d711aa1a6c321868f0c3238c23d9c1e706c90d5e6c885f1087209c43d983569c67191c3218645169e235c46a869b0d261a442aa85530c3638c63098cdd816a2d442fd8b13094e2d4428785fd1392023466c8cdc9c5f05c41ac4dd786e6375a716c3730cf538ae32b868e9c531914332479d898e1984320467388661e7421b46558caa0d0c3394e0b8c5218ac70543658a6215fa19ec33d06c922be32d839b115d1a861a686a09b9716443d18dcb0bdd38962c78e2484f3164413c85f085570e1404982aa8d431a843384e278e320c3a702c07900fa3812712c5d10b3d388e03f807b0a561482700c0a7013201fc03c8e009c43128c2c04e1f80fe01f43d14e1d8f2e1d8426f44638a6e118a709c5251c25386e0808e19861a385e39087b10cd11cbe397856691e714b44794e158f4e1c646ad4e1380fe01ec2a78520985f171c2d04bdb97b60c8c6174e1189761382707c07f00f6149c7044d0f8c9e343a706c71f0ec2349a705c4e11af30c343908762801f01e400f800f00f635e40d04e098992148a703c07900fa0ab2457c69d0d25203603f807d0bf217fc3d188ae900f20344818601100d20362fc85fd1019381611582ac8d73192419486690d721ec2701c5510af9380625984629bff01fc03d84cf0a451ade35b84e087a319e41e846278c4e18b427d42a18e320a841884215842a085c3204dfd8cee0c0c320821706dd37161c28dc49bf7013c0ff86a488e701dc23986cc96d70aec0df86a6817702ec0618b6a843f07fc10f4df9838a02d2069c0d31bef071c05a4df58912103a6f9c20d051137c61d88cbb8e761cf438c87a9197537be34d857897c301545f04775899e1dd26f5cdeb016a01ec1b746538ca60d440e2838303fa37b62988cc49ac3357465f4653838a07f429886530d3e3584601c3790cf52f8602c8504865b300460185ad17c10c96192862b0659379602381249ac307141d48de5013e07f2041cd61010537ae03e82c5016937a607881889bcf1aa435f4715809a1c526f2c3a9059a15446f1c69b0d1d37860e480eb0299377e243840e9b9312046e4436585ea0e0c18b41cb83960d9416283a89bbb0d9467f4ddb8e361cf26ecc3cb033219ea6ebc39705fa0da26eac537012606aa6e9c22b06293746296867a9b9f133c28f4dcd899213926e5c2c7054d37261ef840a8cdf17643374dc781260aba6e2c0cd0129370e1768721061536ee31e85a49b6b149c6d7c4c909d536b611b831899f306140d44bb58cc2143247ec4c709d123de1bd8231063523ce26384e691d70dec33d48df84fe33a2467c5910bdd230629484490a3922ae2958774906b1dfc2b247ff8cc2050c2834775830a147a397c77f0f021d743d484e10c5219a22f4c8f71b6a36bc47b86750c0217e43ff88f3012617a446f844908c917a66d785e90e5e1dd4396871b0cea01cc03b8dc30a2e366431888c109d603dc091883490eb371c1864835861a20d242bc12109d51f262ca8593005517a66d7869b11d6215c3d787830bd21f2446f853911ee15942468493115633e46dd48579b5e1a6447e85e90f92237c2ac8cc1119d1f266d785e90cfa1a0447b807300ea370c30085f90ffe23cc2c886410be20bac13f8dac8bd32ed446f87c90f4e17a23e4cdc31b5e1a6c47588f70cea1f24037807300ee01d43b885171abe17fc30085f90c62233c45587ff11e6024c1ad86590b2221d42d284650c820c141818239088e00aa2f4cbb511be370c6d7869911fa23dc33b8cbf10ae196c6e286411b9221d41cf869706d217a46dd4dc980e601d41ad8dc78c5619a26e2c07300ea0bac17e8dac9b8736bc34d88eb11ee19dc33a807300ee12dc28b87730ee21d7c3bf85ff0c0222ac3ff80931b72230426388cf08ce14ec24685649b73138407b81ab08ce36ce0e9848d0ad92ed66d786750f9201bc03b80711b8623cc6dc863b1b6622ac22485210bea17bc163861502fe02d40458bb49b7336bc47b86751b7214726e1c5f911ed370632386691abb35741d841e783e6079c05a4dbf82460c626dec2cd0c3936ee2fc88f29b7311246dac5ff115536be6d785371b6936de1c383b09b6b22ac6d9c5ff11ed36c613f85f09b5f19ec1c287ff0c0223da6d6c35b10e936ae2c885a09b5309fc1b44da785de0d6a6d2c20d0515368e17183c89b431a2c1b54d9f9abe1dcc6cec7a90cd1366e242861c9b3312ec28b4d978cb21a5a6cac079019602d26c9c5290a451e263c58788872b0d541ca4cd999b2114a6c8c5970bdd363e29881aa9b1b319c632c41918c9362e23f861c8aaf155c267851c9b1306ec19181368a9b133c292854d0a39361e35e80629b0b066c33d471d8b3a1c726c1c5350cf5360629b80949aff196c34743e387c60f843204d7d87060c52380c41f0b5e019438082429af70ffc1214d79824a14d40d34d77898e13923b4c7690ee6144a6bac4bb0a2535ce0ff87070e0209026b8c6350ce135be17a83149adb121c2084d6b8cb21a6c2a886929ad30b041744d638c2a1a3a6a5c5910b3d352634e86909a8b14cc33d470d86aa06dc0bb4275840209d438682209a73131c3934cd781c605323dcc2ef06ad1ede29984e68f6b0c2c38c873b075d0cde06583368f671cbc3ba85128f57074c0b34179827235140bc479f8f3e0ea23d1c5910be9)) (q (ReplayFast.packedGroup 6 0x2b404d869b0965108e64d842319511e3e20c841f19411b3e29c8be100aa014c5bd8ba316ea158c27b88ca8b6f0b3c13183b704123a421dbc05900a6106c5d34209883a107c656419f8b6e067c367841d08320edc104841d08320edc34d80ab013619ec1c2837f05d115be63c826319410ede64f856f1939082610485b7033e1b3c66284190d3602ac054805700aa065c2be8c2518f22fec6258c65017a05540d786e50566350c18e8c95076e0ea4346835f06ba328c60a8c5d08ee16d403982050f1d1b3e0cf86cf00b23a4e652842119351b3e0cf805500b22ff42db8e930ae6309c0aa80bd0d9e326c019805f00aa01645fe8573184e06bc0aa80bd0d861bd40f04e958c263642749c059194d3a4602c842504c6319a0cfc05900a6067c5ce80530d5b2e8c20a8b9a833f014c5ca8413015a026c25785b70412396c2b9805900ae0154029804908ae3a445ce8b75170a2dec5c08b9b035e00f420b8ba704c62e340618571010e067c5b64087856607fc14d86ad010e0fd43658d5704853a4612f856f015a00742b8819f08ca167c2c8854f08a93a3e3248e8d9aa2344a745c18505fa0daa723c65b1c8d189e31385b89c2f385c39447118152026c02c816303fa06541d5871117653a263d387191a252f3e02c80571899109665284251951082602c820917992f2e20e8bce8413396420c8bca840f082410386ae9d0b1994734c6af0f4939660298b708dab014c02a87aa8d9f15842dbce691cb2104c056809b00a612cc5d141298c7618d428440dd8566012436786d51c621aa469f85b70b66037406f82410d5e04a43d286650fcd3a0615d8d429cfb098c6344e599d0a3a0473e8e69082602b404d80571cb212cc627825f187a00c40ff826318d202fc1598bb700be35cc35e8c991a8e090a5dbc057189e0acc02a8c050152026c0a78155185207f40ca83ab006a2eda743c65d1cb93a167348413015a026c02c8e8509663292742c41f1cd2104c056809b096632b2741c71906213a0673484131c6e2f3a73ece69082602b404d8e7c9cff2fbc0aa8c1e9cfb12cc6444e7b99ea19aa73cc7cf0e521f4a63bc41918ed39de2098e369ceb01645e64e7382aa2ef2738c4c70f6d39be22485ee9cd339bc2108e6900b2326a737ce691cdb014c02c8b9c9cd7024c2334e69882a10740298b9a9ccf0eec0fe4e658cb23972731c0a90136053c0fe8bbe9cc332bc5c84e5386f2394a72fc4b91a492efe02a8053177d04b61bf8d82825304b40948744995f10742108c748cdf194434c866e8e0f1c1c35e823f0d991ed617687b49933016402a8c05194a0c8c2da8c990d1a32ba72ec05900aa131c2844e5b80a62e9272cc0ad013612cc6554e5780a62e525dfcbbb177e2dbc02a805316e705445b94bbf80aa2eec0298b7897772efc0aa815717752efe5df815317ad3446056809b1a2212b272ac05918fd37561c28dd49ca714ac0c281a49ca31c641864e4f8706331a726c7cf1ab61f4a725c7830ad53926295867a9c8f015c02a839f05fa0ce2722c05900aa014c5f58b9102aa3072721c2371c8336ec18a4e3f80ae015417a83349c7b016402b8e3b8b1e170a71cc64b0f3634923bec4b91a4a15943b2877c9c6f02b404d84b29c6b015c02a839b065d342625c8e331a123412719c1011a4d38c6159878e9a37346c1d840f181e2039c0d24d8f86ee0daa15ec2bd048533660928b258a6a139201fc03f019201b23aac7350ea92a8e244840a91f3196c348451b8a36062246bc0950e6f0de4663413b836a036c09d4709809a06f436a46d187ce19022abc5290882155a308c1b501b605440bc42d78b6a01dc2f282050f1e090c368870905ae1cdc3084629808e16922a6c1db1aba19aa1abc6450c921a6c1ab8d6b0e9a1544166854d0c52235c551887d10f228c430c8613074e02d455285fb151a129c0f3857e91af0d5c6b5874d059a19241cf8861074621743228a750c3202d42a685510c521a6c0f3857f11ae129c52948d78e9a17ec46b46298a5e18a41cf88d711eb17ec529462995462a3430985fb154915361a983571ad61d3416685510d361914324854d0c52235c1d38cd911f223d45b18615016a14c40f3857f094e363c592860313b533661ab8d6b0c9219143a6862911ae0e9c2a683531ad61d3416686190c2623fc48180b50aa21a6c29881e70afe129c6c78b27964e180c4ef462986a60d5c6b5874d059a154434d86450c9218a453a886110ba18642fd8a530a5e33640e2857c99b314bc1d480b503f6129c2bf46298a6218a2458c5fb164918a61ab874d0aa21a6c314847f0af118a61ab8d6b074e177c2a6874d059a154434d8629116201e42fd8465116922c634d83571ad615443a682cd074e33642bc83571ad61d3416688b1016a154434d8dff81aa15f2458c5fb1161363e05a81e7019a363a6cac5fb1619363e1c281a71b1e03940c44cdd8bf6250266cc579094e2f8405a462980fe1154229801d016a129c2bf8d9519b115361ab874d0a4a37fc2a684850c51235e53a861314ed18a66b5874d059a154434d8e0317c2079a1abc69b0c8a191c324864314ce235446b8b4f06ae2d142a786930d1e0e941d386190c2602d45a885250c8e17ec58984a70af10d5e3228647169e19245338e33070e0e941d3839f152e38c429c85530d1a33742cb862b0c52) (q (ReplayFast.packedGroup 6 0x73407941bb858a06ea3d0c6990f41229e1c08e04867b045419e42c38586330a229cdaf08a51fe60c2851f0c7e0dba3cac07300ea369a3c9c2c701691bd60e982e307991b760c282128d930bf419846ad873623e2329c6591a91179631f83348aef0eec329457585ee0dd41b5456f8296335c0b7451b890a0b1c2f5861c8a07196426785590a0513e62ac8dce895b1a6c349446d990e324c2f28c5a884b26f43008b3c883f12e427f441b8a5a139a1fac93d0b9224e2104c20908350fce5d3820984121092041c02d010503ce079851a848307fc15d82408427132428f40b7842633f2041c0b70106017a1dfcd7f07510af61c08e428497166c22385ee8417082c12541b580e6036c0da874481bb16d415e4087813600346c0405d80aa017404380dd00aa014c5ba43b78a6e06aa1aec4bb09bd0cde359866a85d3143c2af42a784c61e4a0ddc35d054d068e0d780c30e29058e055809b06960ba2042c82907ee20ca02ec05d01ae058c0438057010a10740a98337076e313c1318c69017e068c15986bd0dba351c12f8c3d1ae607fc12181bb193232aa19bc3bf00ba02140a9808701ee015402983f502ce11b425683370aa21f7219bc05d010a054c043805301ee01541fa81670f76107c20c805700920fcc625856f184a319405e81af066d12b60438419193d11b629c84f717c21f721fac3bf0ae62f8402e808502a6021c20f841900ae312c64f856f1a8631921dfc05d010a054c043816307ea11b429c84f717c20efc3ee446d810e0fd4236808500ba054c20e80d702c603dc02b805500a619bc3f3816703a615ac3c3873f1cee0edc627834b111e098c63481a30d7a1b746c483b088db19bc47843f5882602b404d84b300ba02140a98087083e10740b1805900aa0edc1fa85050a7239ec3f08057189e0d042e98853193223a21fac087010a10741db841f07ea0fdc27b84f90cca1ebc3c185650ba623a21fac05d010a054c043841f083a03dc02a805311961f7433581670f5e074c3c1856c877f0d3c46c408580ba035c04380f700aa014c1df84ad16f6059c0d7857508da0fd41f9847117461f8c3ee813917423a1c36f87db0d922e6c1f5803b0fb2021422e8b6c8aeb0efc029805d01ee015425681670f762dec0b18087082615dc2ba8ba7082e2e6a2bbc0530d5a021a2bac1af00ae014c5c280ad013601241318b8d0566030c04b86f5096615840f044ad810e014c35683bf010e104c056809b0966014c2b98be1174a13dc0f787dc877f014c0b1808700ba03dc20980a90136053c0a88b7b173610545d183bf03fa15dc2ba857309da2f845d284f711720fac08088a71c9e20a21dfc3c3077e07d4056809b198e12b2375c05517dd06ee0de84f70271021e02c808718f905ee02c805517f904de0de8136810f021c736805d00b205ec74941b985aa0ed20bdce770ae615d460a81bb00b2104c05580a900ae01540248d8d017e2ff4626815301ae068c15986bd0dba1bac6c48c971c6e334c2b9818f194e305c0dc80731a5a1b3409c831d0a8a0ea41a9817a8f27095c2d041bb80b2098c2114087810e016461340b983763a02043c0b900b2021a19bc1a305661e4a05cc413015a026c02c8055017206bc0d681b317aa2ffc3ca83370a9e12ca3cac0b9035e015402c81b317fe15c473b40b9882602b404d84b31cda01740ab80bd005e02e43ca86f281731584736805d02ae02f40f04085817202123c6cbe111b11c462cf87098c7613aa367c58f0b3d16de0ff82408af709cc65b43f180b2015431d86350a190cde054801906f206220cfc63f0c7214320b1c05900a601c663c8b9480bb0174298805d082601c4056809b0a6e12b206ec41917f501c602e819f00b231745e58071010f3a4c73640718a6206641db853917c2015c02a86cf083a313c6028c2902aa350c73e405d833e14e45f0805700aa014c2db808718ba2f2c02e8e6d08ea0edc5c68ba316ea2e1406382b309ee1f0c12f8709170234fc0ff824106462e646f780a901361b3c0b18e6680bb317402e8059084a2f3c29c8055194a319c5fe80c108de0acc0de825f187600c40388711184e158c3e3878c80e30164024857b032a2ecc038829b1a79017662e853917c2015c02a84750412107c20e8c4f180a31a412f81bd09ee02fc6a18c3d0f86053c02e81ff176e38c42bc83f10cda0372043c05519462f3420c8bfb033e16dc6518e77179a106420f8ca10a722f840438bd318d632546a18cd302aa30b2043c19f179a13dc2db8ca3195a39dc20c8ca10a722f840438bc51a86055412f8bc11786334c1c2819b0ff20a6c5d54087837a104c20c853917c202b404d8049192a12bc22b8c65017e350c02e815504be309461c8337010e2ec2650c05718952f360cf8e770a7201646508bcc9a8711d402481bd09ee1f0c000c0bf05661b3438a86bd0002017a656cca300b231e663e841918f1328e73b819f0a723964650ccc5192b19dc64a4c158d4619ec1df857c8b6f014c2db8b710b6e39d420f8bd304c62f1a5e5c0591cb22f2c5e645b7833e305465085b718b9328633b8539082602b404d84b3192b065c2be4c15833e014c60a8b9518ba104c056809b00b212cc63e8c5d0a722f8402a805317de13dc669816d1cfe1f7262ec0591cae31f420e8c88982b30542db43b784120eda60ac67b0826) (ReplayFast.packedGroup 6 0x334c29b8e010046007477d8ee10b2613442d28def05d6167c2e38d371cd308646348ef49a9f19142c28e691931341e29b8ea699a714dc00a80911b1119f61768649064d18a631e85951d49008e39b853706f2008c0c28e830d0a0dac1b6863f0c7a0c1403e85230cfa024431481a8992316143038e86985301743eb49b380a605b2234cedd06d110fe59c85f9166d0d8e03d80211d490b5e06a8d30804737340118ef91366014c77c8e251e05008e39b869d0a6e373400e89b30046009c00a85931d5604940a4859f0b4a0d44128825b04c20b5c003cbef188a2e546318bc718e20aec1918153017e001a16bceab004e05242c987370d3a0de429b83a1074619fc342868318523acc1b1864107c60f94232845f011612cc2348c8d19222fbc63e8c4518c6316464281bd05ad007604d801c80470de429b8dcd1a9e26cc01180270b26167c2d2825f04c210fc669816b02da06540f58eff1de6119a669cde1029a02bc683443f802a009c011853706f20e841d1814d02d605b40c5819508ca119c21f8cd293671cdc29b83791b1226cc03c80910c7219fc14083689e07176c3394f01869605b277cc5931ce926ce29b8d891df201e404889b31dc13bfe29b837908ca117c0c684b30166341a77ec5f912a90076056801d0966117a77dc595044a1692140cc2901560a047704ef986f218ec31f84d90b4a06046774ef7897e341277accb90bf237f630089669b9b14d46e68dfc9de710fc2594ef18796095c1e64eef86f23acc1b581c503493bb62e789fc9dd7289c2e789fe9dd314d42764ee784be0592772c36b06da01f476e4ee380f601f41b6400f8132028c0fe800e9dc30de476e802b03023a92755c3791d7e06041bc8ebf1d5605f40a34edf8142157a6a7c3791a9d3b76181830500553b6e03d8079035103260f581ab0192059a6a7c2fd073e196c6a783689db319243238a349daf07f40d34e599cb23ada76ac399079537f629a8dfd09c93ace0d281a9019607f26fecdfd136129e62fd8a789bfb132c31f863b06f214d42d28cef1d6636266c48464982f11e422a467d830a0de439b84450cfa1a146fe8c171a0d3aae17e839f0cb63aac19c4eb78d3a0e643494e758bb6167a4d9c3030b2a19024d8c9b10bf617f42fc89b2939b27345ab85fd139d27362fc89cc9a6f3adc2fe8d369ccf39d47334ed384b61692768c5fd0bf225f2767c60112f53b3629a8eac9a4712dc3188d229d970bac1854ec99d863ac2633c58f18cd3b1e2e185c109121022762c0f71c31348e69184ea9d8717f42fc89d49d8305c428b4ebf85fa0e7c1b54ebd85fa0e7c1b44ebb8e760ed275ccadf133718044cd4b278a4e37324d8cb270bfe18044d84eb796d218044f04eb589f61d043b94e7b8d3239ea4e6c60113993ace0c984ec9a9f02dc6a74eb193a618045ae4eaf8b8e167a756c11709d93aae05b83689d5314cc753c09108cd3a961b7836b058a0a2a751c2ed1c3112d625a86689d4303dc6894e9f8b2a08942d04e9d8cba1902614cc2905153a6e25f89b68d671acc3334e9985fa0dc273ec2cf1cf92d1e25c8b469a6314dc6984dcf9b9e199274bc10109c13a4e0808c64985316546144e9185da1e646944e8982022daa743c3f70b9a19a43d6878b0b7136de0e98db69d0b1614326c2ed0c9a1aba741c3790a52061428f863b0c7e3a0667785a49c0b381465f4d2b85da34ac3344e7f9af238ca73ec1d3076939ee328868e9cef0bb418547f98a560de43fc46d187ca1b4273ac5fb0bfa26d2736c37305fa0e5c1b54e6b81ee2daa733c9e10c062ca2705c2cf05512dae7058b6a9cb318e43564e57873e196c3494e4f87be12042284e43845e0aa2718c05d113138161768d2a9c0714cc23c84e50996132422a4def8cb219026e7c7a70ee232ca6dcc479096536be32e85c4984b0df46124c6598ca19a26c6c1110055362622a847908cd215e29988569b030cfc1974d7f871235825b6c69916d935262fc8d489acf0174451488180ba22026a4c05d1139328e05780b1194520d63b888349a87009c00a81249a7f12ec69ec093070a34b6656866a998717e451244a5894a02d25d0c38501262e8200ec01d198534860e983b099fb13440154ced9ace19a266bc1011a65334e0d481a7024a03540f2c1e50169330e0568454995b14dc3d387af0eba1e0c6dc4cab8b0a191474243e787ce167a651c29100521152650c5f9167d32662e48e28992b171c3354b6b8cd21e9c38c875d16d5321e10c85a498f303542594c6b843231a6695866a98cf174c2cf4ba185c62e82632ce830f4d3176015830507e7134c320420984120fca62dcd13189f376c1da4c4b84be0f22202c4050a0515be2b7816c987b02bc0fe4c3b8bf22b1a61cc3f70b7130a610685a4984b0b8c1574c17815600aa60ac5d30b412fee7448cbe97ab08e42d24bcd838202d25e5c5f914252f0e2fc8ace976f08bc2d24bb38e5632da5d8c05d10452eae11785a6974b08bc2d04ba1845e0aba5ccc05d11252e1603581669703176c2d34b6d8ca21a4a172c2e5055d2dae69084e085af0ac416b478f899e1ffa1cac04f16d50ade15b8394883f191c20f44238f1e108a10fc031043d1e1634d8e028e63055c398402d805a1e1236ec5270db924f629b8e6a817702fc05d47758a561dd2356c37319d9073634e86ac81e7)))) (q (q (ReplayFast.packedGroup 6 0xd2c44385dd029e017444c8e3111e2191c3e3805500a62dd469586b91c3207fc018838f071a03dc38081671812074c2ea8ced11d202fc1fd870680071bac02e8e310bba23c432384ef00aa014c3f08b75006a2dec5ec8b71017a000c1a28313110e2f7c66081d500621e94031876502461af445e8777097234cc27e84750a91000e02a80530bba23c43f084ef1c621bac01a8b7b0c8e20c400183511c320bbc0f1ce4710e1000e029805509de38c4375803510622dd45ec80bd00ba1f1c02483ab067e214c1ca81b10576078c37986f10d82355c366806307f6000a1cac2ed0bba1ae4478403580aa014c5ba87e100ba1f1c05680a9013607f41dd83ab068a0cfc1e08bf71062214c5f3831f057602fc01a8bbd020200bc45e80631b6a1b042af8c0708ea0e5201ac1d301ee06540ac8bad0dce00d47134e3180aa015c5f14de79bce018a2eec7a10bba38c235bc6b70cc93cd61798389064d197e02c805700aa197c79f863d067136a61bb8da89e4b321c1854f1d8e1216925c4c15117113b5634e8ed49e33024c78e4f0d87063c9277fc52b1e19100e2ea84029d770e0c77f4dd98a563c6262ac37518a9313e2968d768e0f013c38346ef86fe37621ffc6611e6a0cd415b86ee81bb16d41ff80dc971306bc5c44033884200cc03040038006090a150cc4f0e510a7e14f82a11d753d4e34d85251ea5175e71982ef0bad374e1c08dd28c37195c30d86909ebf0fdc63e4f5594ee3d5453b860112f63d761c28cc49a53191c6944f5b838a0b342bc8d5981aa35626aecd5d0ccd3d665288f578bfe29da220c4410a39374634d8dd09eab14bc2ff8a5081a70b040694f538a9e15fa76ac3731da93d46035814302d53d3e7a78b690bfe2ca27a7c5f90bf62caa7a6cbc7172a054c5f745c58be20b0c2e2409980f601e404c4f4b80f201fc232442380f601fc291441788462e6c20b8ba69e93051428484870a0d3d1e199824d06710fce17f83f29e8b04f419a4ec78cbe09247634f438b26167a7a0c63d0c6a0cca79fc65f0b853cf629a8edb022e003a61ec09f18793c160e08188977706ac0d380e51bc92dce01581811dc90ade3308f04847708ec15b4b6f97762de45b98b6e852b0a541d74f37899613aa76bc2950f71026604c80a31dad3c660c18f189d4b0afc16085f0839307240a34e73841a0a3a62ac2f7062d2dc65bd8bc11ce62dc25c4c0d702712dee5bd8b7502ae2f625bdc15102a62dea1f2c3e5089d1c3662a8b890832315a377c05500550ade1c18f3681b3036438686ef056d121e243840a882f105c5ce4b479d4a2d1c59a4f3b82fe147a79bcccf1e523cda79cc65f05fe190279bc10f062d2f965ef8be5052a2f9a79ac3351e6703bc32043f38cc20fca798c5a10c7a164c2ca83191e5f043c0154f2985f20bec01542ff85fe3ca2796c1d102d93cae2678f1a9e530c040154001809e0002793c66109a60c043204ecb8a6a32f4015811109cd1ffe38c8eca89a3050c3ff850509a2102a041cb9501062eba792c1150635318e6388c63075a307a073c0e701d21902791c0a1016207f2790c53708cd3c7e180833083cb07ac0f24f1d8a6e119278dc52b0a393c6626b851e9e2f16cc3574f15870a024c11782ac9e2716445db4f11947224cc0988acc82b710640ad4f0f80ba1fca786c1850a453c2e10c82689e0714c4779c37919893bbe25d84b9168932563d78c949dc304c45f74ec383de1e1261cc607187115de0f785769d630de41d1817d06d53a6e25d8e9a9d4b12ec25f8b30893f129c24f80b48bc317847044d9f8c8e1ab40b88d9e9d23076c0988bd68807197c12485990806170a740c0f71a4d15762ae868e9c1319247484ddb8eca1e926e6c1db16f6054c5ec47978c9e0bb43cb4d7981220eda67ac2ed02020c32677c1710349324616a8cf491ff34746ed830c894b12143688454893b127425244d9805213623afc75f1a3d200e29a81851c1119b60c28eee8c5314ec2b345d7820235e22bac04302490d8e3238c908453259c3008a26803b007477940238bae1e8200ec9b1004606141bc82f719de3394752801b003a1cdc781866d1a6d00761bc8023030a18a4331801d05ee3a02011c9cd0aea3ac401189b10e6e1a6469b40238aea008c401860111fd008e2ba837913621cdc34c801d05ee0d8c66980230b4a33bc11481711dc23c24783880996a218044e345759b9a10944e68ec306f226c439b8699003a0bdc1b1869d19a634dc2fc85fd1012267478180230b8e3c2c2ba8cef070e0c642a68115122d3c2e1bc880909760bdc0b881811e1227247838ccf0632064c6964f098c8e367a329c0b3058e1a74329855f0d293c1e2688dee906b20d428945a38462168a782c4d10c813c0e1bc82f71dfe0d8c011859e9dff047c11d83188ebf1dcc3af835c9df312fc29d8d049deb14e42864ef38cde0072338c34f0ce11a862ec86a09cff040473f4eab87d633ca753c48d0a721592741c1011c211d0e352874307dd39a629c869299eb076c1da40cb99ea19a204ac1a50352032c04a401d803a26c23bac2330b4d008e2ca85931dc10076011801d050315643ba401d803a3be439b85370046334c6c48079050239d41bc863d0b2a0da4770868507e1007669b801d06f218a4757801d06f218a42d28cef05d639a2212c4250bf217f44df401d830a) (q (ReplayFast.packedGroup 6 0x1f7a032c035000605ec32c808507b204e432186570cd21e9c38c853b0a7218d403288dd07fa21cc06fcc871ab50196321865b0cd21e9c395871909e613dc29d83d90d3a14e406f8153092e0cb41ff884d10d60bb409987291ab600e4032432d8e3218dc19688bb0e5203dc27444978c6e0ff468a88ba87fb18dc45541538f8a1f043ca85271c5a1ef206fc75d0e5618dc69380df07fa054c3e2846f8f2a22ac3de43fd90a20f6e2958d0082a7040c32182ed00cb01740a7805900a601241a58153172208f403287990d7a161c3524139829e196c32b80030c8618dc02b805500a61f0c466884f00ba19a43d387af0e321d743c183db11720d2c46a80df027215b40e981651daa03dc394886c827306f409c86e30d8611bc24b8715047e019c5c140df81be035c27043db9d4213a21ecc65b0d3a0dfc72483d9109e14ec42843d98d3a190c1bf8e4907261f744648cd7025a22e21c9c53b02621f7a196c86d0a7621ba192c2ef06b106fe0808db51171021601a817b0cb2021432d884f00ba22541768657119a1a7429c83ab0c86016402a86690d721e9c3d687a5070e1c643c587230d2a0cac302823f047a06fc27883250b56176c60041bf837e01743e180490c5a0c9423a83d907fa1d1c3a587330ef20e4c2a587291ab6131401c86a8864b190c2dc85c911a9021632d8657006a000c0bd86430a761504192885511ba0bb466086b90f4a1c8c195832d0972021445f432d85761d9402e84ff040e1abc1ed8d7a864b000c29d817b0a7200d432183250cd21e94391876509fe0cb4176832b09e316cc704432d8c86196c33487a50eca13fc02b805510a20cb45f186431e2d0cb632d863705de22ac422432580b201542788bfc810b1a741ff403580061964414869d010a14ec416803509720ffc41340358cb220a4042817b176214e434e86430cd21e9c3d687a50f161c8c19680350cb6205432b88330c860cac192862f070e1a5430285bb0b9220f201ac7650c8613fc32d88150cae20cc02a85b50b6616bc01a432d8c86195c419865b102a19a43d2853900b213dc09887cf065a0c841a586f10d121abc2d88c82865b04c43e7834b02a502160bd865900b2015c0428c4d0cb205ec042865b102a20a432186690f4a1c8c196863109ea0caa196c64302f6000c32c88290cb6205433487af0f061e943b287a70eba01540298d050f9e0cb44138d270ace03dc0e985dc865b19640bd8085015a02a402b8c51164e157a042c65b102a195c41988290c86015419680850b6a16cc2d788230cca1e9c3d286e7006b176c01a46e789ea0c84357432d8cb6205432b88330c86016402b80550dce1a1c34586f10a020cb43b68c948de3016409883230f9e0d2c63646e780b201545ff8e5502620d2c3e7417b82f61944421417b8dce19640bd86510cb6218c38088d9118e190c02c80570de23132380c8d9118e015400c800d0fce0494098810117791bc625c805906961bc4693875b0ec61d9439084ff064631b4394839910fd1bc602a805301ee07b40b241df817a077c030cd5500c11b9e328865911b21b9c32b88fb09ee0fdc45186eb91f6015c02a8be30b5e176c60446e78cb205ec32888d90006196c43188c70dce1dfc68482ed0ace1bc43b18721061a074c3f3805500a61baa378c1d31a121f9c02a80531a4e1bae07b85dc8dcf34243f3805500a61d7469380f703da17761a58164863f1234217417b8ca205ea136c0ad013601640298727096210d20bdc65911b209b419f886306961f9c098800300aa195c47d831f02f6302c02b80550b6a2f8a18fc69d067e218c1a587e702621a1c18f853b11ce0ffe2938d00863f0154603426d8c6e1c9c32d88630cae23ec4848003015a026c02c805700aa22dc258849318f6310c5f683230b6a31bc3448c8a802f07b478040038006232c32c826d10621774478831f11d223bc2e4864507fe18ec00b866710a61e9c2a4c2ed0e323c921ffc0031196016402a850884db23bc13680031196016402a86590a1218fc6e986010ff90e3e32c805900aa133c2a4426d8006232c32c85dd11e20c7c4748645068e0d144438003119609b4429805900aa397445e838f07fe14342ac88db1a6603dc1c186c19b760c621ffc003119609b44298345110e0d1c2ee88f1071e0c7c47486450c7e133c46d8d3301ee0e0c18c426d8cc209b200bc003119619842ee88f1063e23a4322805900ae01540068017003604a42848e5d0c7e133c45e83ff11b60d0419d87e119ae20c22a4c5590a190e3e18e85dd075608c41a8431f8006232c32e805d1132175471e426d867638fa001c00311d2174c0f1c6571c79054e02c8057188213dc62340038bba23c418f815310a60e3c001883105da078c6558d4b11d9000e001815310a604c43f0831f00ae014c1a3823104d90e3e2ee838f11e1078e25c84bf117a2c9c46d41538a92177447883410fc233043d38719067e0cec418809b015207f418f800300a623bc2e481530e52078a0a9c15302a22df22a4c31f0bba23c4323805700aa014c137832f059e0e1c71a888711de172435943c180ae015431e863506690e5617786ae863f017418f438f8b9223ba18fc5db11310c4e0188dfb1b0d075606080c502b900d660786890d0e2fe4606831f09e21e62001c05900aa2ff43758003068e20c41a0885305da) (ReplayFast.packedGroup 6 0xcfc71a403d807a06d400180a901360c9c11e8815115e20740fe81db047d0c9e01983271d6e22bc4224327800614ec054809b00aa014c00c800d03fa2dc4092823f03b6219436e8884847f016402a8326847b000c0b380330152026c02c805500a608f411f81fd16f60c9444781db064f2f6427b8c26864b191c70b423f80aa014c34e88af0d26218c1dd864716f6385a11ecb6d070e08f41a68343109108f617780030152026c02a8053075623fc0fe8dcc836b000c01e853b00ba1f3c3e887d70fbe391c3e9817b00461f9a0bdc2ef0c8e330470b87a701ee1c646da8d5b0fb6086425c81538f3202162c185a480cf1f3430087e4807b000c054809b0cde00f43f387cf0fa233044578e470f4e1ec40fe87d50fa61c6439f81b51ab6015c02a8e5b18a2301c61586e51ae60e2c1d7403d806602a404d8055191a396c6038155185607f41e183bb0d2500d631f836a806700d431a800300ce054c192866f10860f6432d8863010a0f5c01981d30ace15243bf40338cde18dc321800302a6195c47d865b1ace218c1768d15118e12e40a783f907f6104c27787cb0c6a015c029804902f6075c0ee85490e4a1d9c3bf8565006613f4099803c806719bc32d88630f96190c31c80ad0152015c02980491e6a0c9c43f8387071a0de419686cd06d6239c2af86bd02e22e1c019875e807b0bb411f823d0b661d143198e1d007a370a196c6390c6e061445583791b4105ee25c82ed0ace1dfc3c087870e321d743a0873f1cee0c3467984fd02f60ed41d8803d06462ddc3cc80bf06590f5e43180030152026c02a83d6810b019c33780350cb618dc054809b010a34543f381fd06a23912042c067064a19bc6b383d90006190c02c8053118e12e427d87410f0202121ecc0670cde196446c432580ce14e419286510f190f5e3f381fd06a23a42192c65100ce000c32d8d670cae14ec4738539064a13dc375432d8b12379a192c05900aa2f3c5fe806710c60c8c01a8637015602a402c8c9711560ea20b3c05900aa31f427b8bee82a719444474067806a019c40e86350cb62124043cc871c09019e03385390006190c31a832d0cd21e9c38c865b010e14ec23b80dd990e39da043c0dd00ce000c196805d02a6021c32d86430cd21ebc3c1805500a6214444b82ed1c3203dc0b3800300b2014c0e9831f863e15b2043c7df0a76021a0a9c65b0c86000c19686690f621cfc331803500ae014c0a781db076a0b3c1a88e6301ee3c2c63240dd8a56190c001832d0cd21e9c39580670a7218dc02c80550a3e05c41eb81b303b607740a980dd064a14141fe432587120c9206ec03500ce0cb431b85390a3e05c41eb81b30006076c0ee8153063a198c05580a907b20d4445583a90fa60e2406e43d98006019c19686430c6e14e428f817107ae06cc0ed81dd02a60bb470c80f70da9054e00186370a72190c33487a70e5611bc38c8049092e150432d87d107b222ac68a8845109a054c17783251ab60e2c6d384b901fa040c35382010f32161c35544978cb611de02c80550a0a213a1ebc3d700cd0ff6455886c87b7086413543d98cae21521ebc643000619a43d8873f076a1ebc3c1856d0c46190c33487b10e7e0ec429c86371156196c42e838910f10cb60338539000618dc32d8815197e1e9c3958659105214ec416832d071222ac40c432d915614ac40c851f05e638ba06ec05900aa2fa427b8c6c80cf196c00186430cd21ebc3c1805d00ce015402980dd1762212c1768e1901ee1eac2b341b58f621cfc3d7878303ba15ac063c0c7076905ee06b84c309f90376001864301b9054e33487a70eba349c70c82ed1099037633487af0f0601640298085863e1592033c663006a019c32d8351010a398c043c6590fb90216033865b0c8603dc32c88291d46213a033c65b010a190c0018663006a19a43d2872306a2026c05481fd0c72016432b80870f9e1f543f187d100ce0bb4343868b1c3203dc06e87d307123cd463985b518d90376295866c810f195c32186630cd21e943b287230f4e1c6402e83510c7201547228bbf01ee021c03387290d0e1a2c06e8845027306141bc836a81bb0bb40988d05061e2fd419584c108ee07fc06e408780aa20747488814810b13bc01a809b015207f433180ad00aa157c32b865b06a2019c40a8bf102621f3a033c05900ae01540298bf118fe311c5cb8c2109ea05543f184f10fa100d632c80ad015200d42af80658d3a0f6a01ac17b000600d432c869d00ca04e41ed837f0c86195c32d86690f5e1e0c3d287230f4e1cac38c83ab010e0e1c34485650ace031404280670ee21cac3218635109e211425f8cb305de1ee43cc84390bce09c42fb885880cf01743b287230ee21cac38c804905da0c9c1948067119a21cc25f8cb31abe1ca46ad87b909f6081c1eb847100720ad40da406782a605540d78d6500cd054e02c8053173e16d45d440858756014c464885110de0bb4394832506521cc40988085172d021e0a980a90032062434e86430cb619a43d787830f4a1d943d387190ace074c1e5834b010e21b43e988451dee21ba043c72901ee19ec04381a082a71a7432186690f5e1e0c37a856682731a74032803502f619643218639000639640b883fd027238b429a88bb1b3e22e209cc6690f4e1ebc3ae87710f06347c2b388c903a638cc76a80858696))) (q (ReplayFast.packedGroup 6 0x3a467e480d8f9208dc2d243e387c610323fec02905120a3c163824a8fc30d1c7864235823e08d23bac59f0eea1f220acc66b02b21ba43d747d5870236b211ac235061d1f361cd8d6a8f970de41b447c780fe120c6fb47c592aa17fc4a147c3883a10845ce47c194461724513470f8836307a160c557099e0b0430e85591181043e1c082fb021e36b2151c2a30e1e0c2a3dec3831b7d1eae17682cb1a511e3613f85f48f1311242fa478786f2360a3bbc63d0c6a0cc23b1c22f07851d7e1668df88eab0dfc1e6430f85ee0c3a362c2210dfe1b123a7c5910b4911ce0d9847286e3115422885290a3d0a2e1488d8f051502de6c780b706e11d2e34d857c887b08541484411891210421e9c46b07a610f23a3c0ed1e651cce0e8814682830504199441d8e662e6c20e8c9c8e67105420c8ba28e63131c28347258a563cea37ec53708bd1b6e36d86fc8e4307a42be470582461c1238ace1f100e1c1e2e38baa8e0b0e0c29a8eda8e03045476d46f584620f0a378c80d116a17ec48146eb9c3e238a249c4930ad91b9e16a84968dcb32fc6868cb68dc714cc7a546dd84320f0a36ac07900fa19dc15646c3921a1af62fc8e1f120d0d561aa83ae8d7701f403d839f1d311ac603e807b06e60db2352c029004e0c1a34fc22b1e1919f62998f1c830f1644013827f060a36c43d18ce9090a061c227466d8b2a089c2d2465f927a380c78c4633870208ac15445f78baa33822f3c4430bdd0ff63248d511ced033622e80cd07f917760fa857c8b8719246ae45bb86823d422dac1f70b0116ce2cb86130be116c61c48cb7075e09c470545ad870a360a2d5c69d06fa0e6c6d143f387e600aa069c48b01a5166632b86130b81160e2e58c388a87266456e827314fd0ae615c82b5056230fa2a0c4c70a4f19840a1850889eb191c29d8cf689e70f4c21e875507dd13c667984b91a1513a607280e90a3d131629a84ea898724c42e48934895f1874245869288f711ec2074497996e0e2435d44778a6613b2237cdff0af1106e5ca815517dd101e5f3815517190ffe351867a87fb11e425743f9935a180458443df81de05321acc2f306b10f760e8814a83933acc0e181a481d703ac0e443db819e07f21ecc14b02920274008806c87af12041ef84108787163c60a43bb809a013c195403f807e09a21dcc4491b250e4e292854f0a3d05860b0834981c605220e7c1cf02950b2e0808e5084170b2c10543278d3e1c1218ac34904620c9c18a86771ae21682193c63d0b410c4e39f83b2861f0dd418c42db81ee106a14dc599080e170a13bc483089d09b63c485b8847f0b3c13742178b223052109c5591e55080e02a8ee501d600aa0efc5b50b5a32020eac28504ee007206ac1c100f603546a641bf833a36120d8c28d0512085c2f7417b8bb636aa0b3c5db0b222e92099c5910be104b62938212807b1d743a74005800a00f402e85db112900f600287dd0066000c054809b00ae00f4096888303fa076c7228c23183616bc71e88cc825b00f400287dd00aa014c0968f4c807b00143ee803d11b220a401980ad0152015c02a81330d3a04b40bd86930abe06c419c865f05d623343228e19020222e42958166836302a405681330d3a00cc002803d11b205ec349855f025a20a442786490a5606c4716886c83631f740df8e1682f72364414805700a60ee41cd884f0c920f6c695412d8d3a0064006812d024904ce00180050fba00f446c882911060d44723886d05de05ec07b8e1711fe1914099417b8fba026c05481fd00aa014c5b8416780ae015419c863f09d504ce1c3865f119900f6002805d00462252002c66f007a080c176864f063a017401980ad0152015c02a8053000a359c3df87d7198204c43d387a50f5e2dd45f18bef0d721c643ae87650dd20d441c38e330d3a0dfc34988930a72157c6da84fd1a2203dc26184c1180a0c3c0ea8312800b000c01e803300b2014c00281310fce33043d7878302ce04cc2ed817b086a3a9c75b4167807a04c43f3820305da193c18e80ad0152026c0fe835102ce32342af8e1902f603dc7294005807a0c7402e80ab0136015c02a8053001a006c5ba8be317de0d441d5869d000a097c1318bdf17ce00c415980bf00c61b1435882db05262f9414d828911ae2eb2002c03d063a01545f783510d3a015c5f1805316ea01645fe820305da00cc0018c0903621a4c60383870772150c5f386b90f9600120d8c05900a610d4246803d063a01545f7835107562dd410182ed0c9e017400180ad0152006400685390abe08fc0928701177a1ae413687db096a040c0d881de84db2dc466081d31c961eba11fc4c904d9080e01e864f063a00cc05680a900aa2ec43e7813117de008c421835119821e943918765047e14e42af8d0509722c9c41341359c1a1ca2099c03d026604d434e800319821ebc3c187a50eca1c8c3d387710e561c643e782ed0f76193c01980ad015201242af83930fbe1a4c75b84bf19660e1c3e98e4d0aca159c3cc84fb08e20f7433e87b9064a080c06282b500721d1211fc69d0d263adc1c3881905e60ca211ec3871cd100f605680a9013600f42af866f047a07f411f87d11c8e05ea11fc05500a600640068b71164e049211ec03d0cde02a4056855f0d3a06d440a87d110c633043d3875d1c660ffc426417b8f9e1f9c0bd87d2836b) (q (ReplayFast.packedGroup 6 0x1c0b583090006016402b80550fce001405e8539035e192432287d10fc60cbc1e0868d1b5d06be06586690f4e1ebc3ae87710f060e3c3ef84bb06ba116c0c987d8817b21bc1f880870fa1001e08180f7000d018605e80bf19d9001e2b0841303b21f9c00387c30fb9001e02a80530c8e33045f78b950f621cfc00381af017a01840f0400780ae01540298ced07620b3c1c38006805b2dac016419580aa014c438402d90721e4408e81990826015402987e702da05ac0e98195172a2ebc14f802c90e307bc0b64199829e02a404d805500a61c3c7a681fd0332065c662486f80b2015c02a83ef17691ce6298838319890c5e02a89b28627048c1c184c50c7e0c5a08ec8390f22047418981d300aa015c19783871ace02a404d886f03fa21c443980f702461ce2439c05500ae0cbc1c3805d11e6370444a487190de30a402a80531e9a0474189886f003200340cb8125046235ba437c8390f22047418981d300aa015c19783871ace014c0b580f710a21ce639c8bb0862701540298312823b0154029811d062705b43878c28823b1e446b3805d1096192441c805500a6074c08e8c291e9a03dc18981231d462ec2189c05500a630a47a6864900ae0064006812510de19a45f78c450f620c8c189411d83a6017442587911ace0154029816b01ee04745cc811516d62ec2437c05700a60b3c11fc23104d1047607b87911ace192441c805700a604745d882ed0e92316c2e3823e90a731c402b83231889214632d8e3e9073220441bc05900a61f2e2ed84328f8715445f047bd8b0e21c21b7c28706dd1e4e13f88df06da18f433d86831b611e163238649109d04b62ad812c83b3014c02a816a82bf076467680bf02bd1c4629987108ac701ec5e64519870a0aba241c51909060f920c4c7cb031103162b180c48eff32f427543f3856e0fca24cc4990abd186e34d861a89af135c26a802a89331a6c34844738d3612b47ad857c864b2aac55b832513d5031623580c508e612623bcc09d016212ca379ce150cc904a60948cda805f00bc05e815700bd1ae634e83990ea918be31f84cb099a333c3de44278126362201eccf3007a109a308c65b0a9e12b22cec4bf0a7638e216ec5f905b90d6631785b885630bfc015859d0f3908f670a866a8367365459e41a38efe1cec0ed8d1d047a159a0a8c591190d030e1c482f3197e358435c87a70f6205440d980d717121cac39f86e1196e0d641d786f300ea0ac430880c3034614f40f047458cb215443498785038a1e7a39ec5f90bf6281a243c5f9001104a62438128845b17e413a4223844608b4015473987621cec39e87190f5221d239acd2f1c211ade54985c9151d1ad61c483588d3f2c2c2fc8b0c8cbb17e45374653856209d2316c647097e14ec3328ddb09f5046e2fc8af6821b043408d802a88b31c1479e439d815e0e721e9c45907a5177635185dc8c4b0d1c34f45ab867e16aa2ccc5970b31182e2c88e748537197414d43cb8d360f2a18ac5d9062918261c18f308bd70de45b941b78c8e3a1a06cc1b701b115de0f98576873b0e7432945e58a5e38822a5c52b180512262f785f509121e4a25ec0470e71107616385eb1b490fbe31b85e487c710743e18c9a85a7398463d42298c6a18f41f141d78a5e128c22f40098012289a0c9c5650a26025e24688728013214443789f70452287c44281d3012e075c0c981dd0011064e43789f710a628a43a285ff140a38a43d686b505a6182c3128601091a24f44b340978452287c4298a2910f228443a285ff140a38a43d787830f5a1e2c322848f0c1218042b2896708ea0e1404985b90c5a32b2004c8371072025c3bc86a70e6a1b644298a290e8a08a450f8879142238a4447800913fe0fac3008a0512ce221c1c28093142e00de25c8cac8013214c51487450452287c43789f710f228443228413110a076c2ff803707de002425e81050d6d00de4298a2910f228443a285ff140a14dc71487a70eba00dc01d8d271c22285c50d854b0ab213e45dc819317a1223e4298a290e8a21e45088e290f4e1d74679835d142e286c2a58559193d221e3a28853145208a450f8879142238a44ff860112ce1e9c3228d3509de1d741f58a051baa03dc708854a910b08a450f886f13ee214c51487451c521ebc3c1856d0c8a188c676474590a61d1451448798bfe2814300865f12cd214e34c887910a5220e1c4886a90f321e4513487f9e86167c31d8595098a215c6c648798c0233344b3486f90a614dc4378a2690e710e437e48718b121d0a069c33f01a50566098815881a71a74069486f99ce37f2435c2f31a1d1dd62ed877490cb14bc662422984521a6c51385ff199a2812429c8531409218e25d8e110a2a03dc677485d8bb62eaa42cc5a50c761c9a3e0c2491b01177629885dc8e8b3bac71287c0825f07bc1b2412b825e04ac3a248538bfe289a428ca230c021d8c4b347c38f8632921bec37d05c6390a424c529088a119241ec4490cea17d42f9863b0d021472419c0ed060d1c2e03a870a9063163c74e40d381a61a4a3ccc2f30f311e3e2ac878e905b15643bdc4cf1181189e6188c3506462f7230cc63d0b3d11862ed8cd08797195c2a986190d1d0f2632587650ef6189a069c69d07960f24069869088ab119c294845508c11e7e3cf8692903b011c02281a89033012c1598d4081d3) (ReplayFast.packedGroup 6 0x3ca219ec001093d0bfe00082fe8647000424e431f80023b7218bc0011bd5079e00081e6816b000405a431380021282015c00100550a7e0008cbc852b0e7c6b5426f8b363c1a135c2f7068e374a134cb090bfe2ba211fc6290f02191c6ce42358c0226b2069c65b01a507b608a8dd483c70e140498f19035210e476041e18b2e17120dec3890f6906d630089a683330d0c3c840d380020e6c069419581260ab20b1c2711765055601284d8824b18dc1f284831ac504761bb8792817303dc18740ad86f233e2055c0010e39026e000854f1c2611cc033c54f1bc5017611a801880b30e8430b869080af14a471640558c2638aa029c34b078d006e2a7874a803300043fc88ab04f6135a00bcf0503550036000811f1e5d00163a3814680030004002834d0f220012003c5850b050016003800504c6095c2d34005802e001c02c8053000a003404d801904b610ca00cc00106fe001c17183ab0156015c02a805300360c6c6728bdd18622dfc1448155186630641de818b186a189c1c88c10801b000400282190136014c1bf831b000e015438783bd078a1bba002c00d00ba001400c8125000e0004171805500a63d340334005802e00041bf805d00b2014c29a8d77015a0c4c002842f0ae21772056c017000e016402982630865026e02e800700020b8c033405d80020d2c05c4017800e000402e82e3113e18043f94007802e001c00b81e10002015c029826b04de086419f805d1ace06645d840178002015402980170b8e07840b181b503c604740de8195000202b404d84b1035f1a7466441958cce1e943b287230f4e1dc43ae871900021a8c0fa85310bba1d5429c83870f86065477484e501ee12dc35c8e79035e1ca440a886b105106be4368d031089065600085dd03ea0dfc02a8053003200340928b71035e1f6a08ec1e300020dfc0b1811d032a14d41ff8e36823b0004056809b023a12ca0dac1b50001078e2ed8d6683c3014c000834500ae08fa0ecc237055d06f632486450baa21520b1c1bd02c6076429680010d4607d42c041d982c600040ec805d1ace0d2c19f8345109600145d88649098e0bb476284c483b3058c73281e10002076447b800483c3359c0b1800100ae014c02e82690432048c4118e350333381442541639ace06540b1805700a608fc0ca800100aa014c00c800d024a07b40b64195800201745cc834b067e0d14614884b104619243d58cd7112a0e3c44b416380aa014c0b5805900aa014c7a683e30fad0476351837f0d8d03060808e16817b12e43cc40b9800207b418b40a986f23a2a001c50f089d000602e80010006174c2ed889a8007078c000805300b20174219889a8003000400185db0bb2359a001c05900a610cc001404985da39fa001c0010f42359a000c0030002191405485c90cce1ec439f8837185202f40248257045e02e478740bd8002017432285c90cce1ec439f80031852098c05c87f304be00b402e80bc817320e402a805305aa101c0dc40a980ba016402987cb113d00ce1c48295196d000e0008341000201740548003069e228a001c00301522ec402e889f1096016402b8033017217241fe8219009336ac6a4403380020174054884b00062ec417680331732227c32487bf0092171c12f85d30cce0ff43a4889b0f4e1e9401c80fd0eba030444b838f112a12e4655874f1139030625d835d0c9a17fc3de40338152000402e889f1096016402b8347176200cc10c825f07fa172405cc0b9113500ce000805d0152212c44f834717620bb432480c100ba227c02b80530b8e172413580331135030602e874901ee19f405ec5ff112102a6054800104be001a05cc6571c7502a6000805700a6176c135885d02c500ce3b18162805b0e146e3400780a601642194003868e000608e805900a606640018001085e128c3f285ff0fb100060cc800100061f6c73280a90006026c0fe819900021f6c3c887e710721f740028cc106121e9c05e872b0fa214d40918383034a31540b886b50fa5000e0168195000600040038033117233043d8873f0f5e1e0c41c819900b2015c02a805302da31f45f78b95188a074c27b856b018202e41d84033832a001c001802d0002047402c805700aa014c282831703b214e40e980f7022a209c019850907de213432482ed1a261d2438f85c70f0610d42468568837b0164029842e805b00043c888c7000f045c0ec40018f22001c00088431212180415e88108003001c0cc8001005a1f3c39c8002835f14c429c854f10c61f7a016c001032a000a000c0070332000401681d3062e02f642887ce805b1584054809b005a07f460f402d80aa015c000832f070e001c41c81af067a370441440019072001c01680bd000206bc4148785109e19a43d8873f022a31544368389076106be02c80550a0a076429c80f70e5d000605e802d0ac220e40cc80a90136016402b805500a61eec0fe87d117ae307460d8b790c9232fc19184b50f6211d40de873f00020eca05ec02d1072001c0cc81d3017a0c5c3e787d10c9232fc3d3875d03c203dc62a87d3018606ba0f0c1991c220e3c3ef40bd80aa014c3ee8829022a0592016c007033202ac054805500a6330425c87a70eba138407b802d03a605943e787d118aa2fbc1d48852805b33043d78783023a0164029831e800f066408e879110720154029802d01ee))))) (q (q (q (ReplayFast.packedGroup 6 0x139a12ccadd0bfa266212bc5fd12f1093e4b786011489093612689a10bf626a2126c5fd0c062b92114c00912d227e406289e8841308c43f0416d8ec605b40e441fd803a2d7456d8a6f13aa031454f41c98c3617e430089a882db17742e78219009e32e47028a7701d717f44be40d986ba287205cc0b91a4d031613986e480d719241768e1a809f171c6a5806b10ba013c2e380c50e2226c2062c57104661c5475783b10b2618f4027806b044a031414d865b0b8e038c339824f04ba0cd2062c58f08060eca035c6cf009e15c4112871504660a7c393871c809f171c6a585c719a21b3c32d8715009e15c41178233044a01ac06283a501b226c434d865b0e2a0c940eb838f094a009c66f868e81b3153c0338525086a366c28e40c58cb6013c256854f0ae201ac11785c70c1226c2035c5710432013c03586cf0cb605b404d80d9073e031206cc04f0cb60a6c035809b0d9e05b42b882190d361a4421982c7018a0bf474c80eb1e8d03163aa866318ca19a43d387191ab61adc31781010b9e0fd2040c5311eb9013e367829b0ae208bc04083a5074e013c12e841701b1013e040839f0ae208bc69d83a7074a1b3c03583010536316406c89b108261c542e3845706460e3c6448437085a009c12c824f07b610441eb8d6d188a307c15c8c85191a013c06240d9810215c4367806b06020e1c2618754810315c411789b10ae2036412e829b0d9e1c542e38081071e009c33940818cb615c411983251e8e1c5403580d9049a0ccc12b825d0d9e0c04331822f04320a6c2e387550392027c05780b303fa12cc0a3840f0412009c22a8081003a0ce411481010d6e268c5778aa915da0bbc16a8273054508a65e48bc1178a0eb4114433987ea24ea0e4c29b01d61b3c180865b086619d433b81c8864b171c30c40d9853601ac19c80eb0cb601ac2b88325045e0c7400e8c71178e304c73980d918b10ce62e38f410b3d0cce6f2833901cd0c966f280e701c63d02180c715093908a63318775064a2a020b6c29b06ae191c32285cf15e501ae11483010cb60d0409e8333074e141412386cf02da15c4117806b0536105e4d887150b8e10c2114c16d0e2a0e3a0b6c3410d9e196c38a85c70eaa15c4119816d0a0a16d20b6c23304321b3c14d83410e2a171c1278eaf04520ec420b813d1e8205ac0b68387073603dc0e98df116d62aa20a0c3a70281188609987a30c2a113a0d9c69f0bfe06ca0d5c045008e06aa197c1e503550c4e1898553065d17ce01583b1056d0a6e314829b0ae208c437745eb8e7a0022273c6c70bd50a6e2e3877f053634e46a5874a8987086411784c285371dfc42e85f30c520a6c3c28387073615c410c84c389863a2421244c38986139c310868c8f0b1c543c28145071d1e1632d85c70b4e18647a345f38b76171c2f985a68e3b19842e685c90e39198633088b116c51e0626985988eff171c2d3859f053618ec2c987150b32189a3bac5c90b9e2ac23afc5510afd1d563aa85c91dd91d5650085cd14491b3e2e386ce8ac714d42e387110b4e04442b1474b90ba26c238ec71d16091d1e26584cd899a189a39cc60112c91cbe3018a068e4317f44b44431864610c2382c5310e091c762fd8ae68e0b1a8c680443188620f5c37e46ef801217e465c46c78bf218044ec468d92a217f448b46618bf217fc591462f92522a4c66b8a988c53171c6a5461b960a17f44d5429b8b8e163c124829b1e4e186a313c233044a00aa30dc7150b8e0f0c74f82330055182625181d71a9633ac21645f38b8e1c5402381090b690ce631e86350762038c19c45eb96c617f44ed45dd8b1e30ba05bc0e301ca02da2b1c5c71e861c542cf863b0c6a158a2eac111098917162c88f268b6b0ec42cf45998cc23d222c1cb95178e055c60f45718b8e169a094c5930251155632d83a70aaa1a4a054c0f70151143e25c83948153143c054456b8a4a19ea0d8c1b10be50ece14f83b281e703cc3204569874a02d2272c53309ca13b629984cb021a13b22b1c40709d5143e6db8e528a1322bc24581cc877f044420342e78aa20cba0fdc1fb067e0b9c1e343138d3612c418983be8137149404d450586023d12197c69b065d0486090834a89ef0e7c05444e799760eba069c37301a513662cc82c30b6507e6689800880a707e402944d78a5e160225ec0930a6e069a25ac73f08e5048e382812283c714dc0f14215842a0a3a05bc0b7067112c62aa872085b712dc16d44af910632dc4d2827315e912860ed8d7e886712bc34843bf8b6a02d2197c4330d1d0016002832e838b1a540e283be893f195c3098696802f005c0d4449d86fe034a229c21908e504b629a8185100604b408e8452891339dc689821901ee11ca241c3a50c3511d61c481db1a3621aa239cdd51cfa00b21ffc6d31a761a5a0cac3850329048e29a812307fe139a170c2e705c10006000877e88d300042b144358002135a219c00108e50fce00083f2856300041584407800212f21ffc0010c5d088e0008222821b000408643f1800212221f7c00110fd0f96000880c878b00043e340e9800203a21e0c0010f650ef6000875e8767000479c43b180021f221d5c00118b90b8600082e08753000423443918002356206ac00101a90e3e0008774869f00042f541e5800207921a6c0010c1108ee000823a8697000476543438002) (q (ReplayFast.packedGroup 6 0x139c34689c907ee0ce20b0c149021f0af41c08231021e052c13181d9011e0f920a5c8a705450526331821502da0d4464785d301f632fc3d38719029207240a58cf50bf21a320a5c66306a2155465f87ad0f1612941dd850c8293198c077816d06a2323c65f87b10e7e0a4c1178149012600b423982cf04ca0d241da841b0105052607d85f9075a337207dc0f9042a05b418c816101f604c41dd815704be099c1318255084a0c24149863305ba00960a4814b1bc2073c0768025015e0a2a16ecbdf17ce2f8c5ba82b3043e02fc37d871305b90c6607c82150cc60d442fc894707762cba10ac46104290bee2fc88f4857718044ba42158cc60d440b681c38bb6323a0b0c5f9165d04b6740831881f717e44a340ef82da198c07780fb025a28cc51a8ed90cca1eb43c584c3146d03ee331816d01f604b637a835106ed03ee5e180f91db205b433280ef0f4a1d943d6878b01f624b4498892b097203fe2c28cab07ee16f4190841e81f703e476c816d0cca1e943d380ef07b61ebc37487650e461eb43c5875d02620eec0ab826304aa097c0b084b9083e014409685e915623aac1c18ab9005a056c07b80fb01fe0c3c18c8a7f0a8618fc175863905f621ac15d821502922f6a0adc15b09c504b61fb812c82c32b0c56380071551055e604814b02c20f640e18bd3174e055c61643db8cc60d441dd892d1262246c25c8e8487770eec1ec8ee081df03bc1b8c5f9147503be1ed846102da03e433183510bb603bc5f98371157e24bc03589ee86e304c428240ef8292052c6f081cf07ba03b4012802701de02bc058828b06e2187423643b38bf20eca282c92d123624d425c82ed1a9e24c21ddcee102960d240e1858281f303e42ed8123077512be0168a5087f70e242a6432b8b0a18341fd85b881f303e41958a43086f17e4522432b81f205b4195843718ce0a6c33287ad0f1612bc25880eb800e03aa258c9750c02299a257c5f910c210c221bc0f9086e11564bd860114ed10de42d8430865703e4633832b14e910c6117824d8a6a169478e81219df6164c09040f9886212c463380f90862048c14d816d0cca093422a85350ae210da22ac7a50e461e9c39580c5095e244221bc9830c022a12126c29b02da19943d3871900123814689821901ee19f4126443182461414218858501f214d4633829b02da19943d287a70e3210dc3d6878b0bfa11522bdc9c90af62a5a2b8cef3003914363c58a190c021152218c50501f2319c14d81230bd205b433287a50a1a1554218894f0c02244a2aac739144914364e28601169d141607c8c670cc6048c1a8800917f603dc27385351e6e10347af88088a032454300895085531414118830e81f30aa407c84b1956604b62fc8ab481f30aa4633829b02da199425883850f621cfc3d287a70e561c6414d822f024616c407c85850bf22bdc5008a851a26193432f80f7097e04b457d40f98bd227f449c80f915e512c6582865f085b17fc57242a98cc605b4633829b0cca0aa4216812306a21e943b287ad0f1612c4176850d195612dc5e1800707ee12fc49a8ad30262140429c8f1b0e4a3764670814717d51436633829b02da19943d6878b055210b409184b10f4a17a44988431159510b614d816d0cca1e943b28f11159a2b741fb84ff0a0212dc25f853915a23c6c3928dd919c2051c5fe42a982da319c14d86650f4e1eb43c587a50a1a048c29a8719055216142168437094910b61548c670a1a0a6c32f816d0cca1e943b287230f5a1e2c2aa800707ee04c444184ff0a0212dc25f85390bf610b44558b188aab17e419142a998ce143415485f9129d0aa61548c670bd205b414d86650a1a048c66180f98f4e1c643d28e7701f2344a154cc670a1a17e45a7403f85520abc65a803e8a1b319c14d816d0cca1ec439f87a70e32048c0048e771a26086407b84730cc214341fb8555026224fc2ff89508aab14d43d287650f4e1c6469184fe8a1b2d442ff8b108a0b2d344a688831541130e0038a3a898328c4300896c896327bc4fa800713f1129648f8007123911564af800712d110de691864c8863381407c8bfa885b2a340038a868687176c1a141298b1e04a220bc69b0ebd104634d84b085cf1964173405d9c460172207c69b0aa904ae26587b6809b01340954403817e2062101cee304050fbe37183ee87cb229c1f243a99dc60ea2003c64b000d0b2e56282cb12650eee331835102da323a07cc0390e460bb41dd80f887b71bd4331835102da0dde2e98c8e85cb0ddc6e8415982da2cdc52d894503b60562046c08d05c90be61158dd305f20fd2156c2af07b60ab21fac195005a0f6e16f8290862f1a6c3a240ad87460e8418b40198a56394c05681d3011e159c29c801882db05b41ed85c907e90cae2fc8a7281f303e415dc7230262343c19581ff0576090c38186a90b16130435743f59c4a217427343db809e0f6c53b816d0bfa21744be43db8b8e169c10c8e0519710ece2fd8abc835306a47918468875b01ac2f543438c7a168a19cc131083d0cd632b809a86670bcc1ad43259ad636f43a64323962617ec5a8431b85da28c2180c4d30a1902f62c280bc8537191414d42b98c7617541d8423b9c0a27ca08fc23b070635f418d811f068507de0fb80b485470d342d0863d1d750a6e323864914c5097625d8e0882db1c1c0e485cd02da) (ReplayFast.packedGroup 6 0x1c8c39580c507121ad4372832901b6080411086db020d02f668982db1c1102e6371866d09c9022637187271df613b2035cd2701ee02e2030c10b07c90176003820900ba001c0b6808900c201ac03181ef1baa0eca035c6490cca1e943b287ad0f161e9c38c80f70226042468989ef104227ac1d880ff0b3e174c4fa406181121924030866701ee1e9c38c875d1a2601aa044cecd1875018629881ef170a37840d281a10cee17942be858103a23714008814c80bb0184324800702da19943d38719011202f45608ac9097202fc00e8a7d0f32161456b805d041227ca05fcac90c92199455787a50eca1eb43c580ff0ec62b5a05ec16d00c230ec2fc83b3159e12e469e8062811305b432480610cca1e943d3800701122b0456484b91c4a2b5c2c2864d0f3227cc53e8115017e0072044c16d0c92018433287af0f061e9c3ae8007076638940448c3b01d617f412c801d132e02f44c040eb927a36cc6ea40e38412001a05fc237017336ec3ea408981ee04545fd89ed00d7349c4f74061800e045c03083b30cfa048c10c823a80c305b432486650f5e1e0c3d38771022e0ecc33e8b25024636d410c84b71c0a27c44f7804d8a76064a01fc00901ee3a32017c2ed005d00c633e81210b49003e31b84ac800f001c0078a771d9e001c0078921147229dc0b6866b0f621cfc3d78783045e00c47aa8a6c8063076c1da8493059e12ba007c0071da2043c0038ed102da001c00783850526198c1a8822f0ec6070c01f82cf191e30dc1328253172a311401881ff04421bdc6a3824504821914359400f86e2001e035800f000e02e402686f5046201840b686490cca1ec439f801d017e02241c48601122a15344e940bf92a22a942508b5c8113263c4938c911539013605c806b001e05b432486650f621cfc3d3872b0e32001c0048e771a2603dc47e804d006602fc02e8088817f00745488e89124d02e60878385052601ac007816d0c9219943d8873f0f4e1c643318351001239dc6898219007203dc3b181c3007e0b3c1da83af03a60e3413a8293191e316413282a50b06020a035c00f15be266c0878007001e2b7c499816d0c9219943d38719001217fc689806b157603dc7388ac4809b245467a89bc801f001c026800f0dea043c11880610bf200740b681fd0bfa1a341fd899080c319642988d6b0e9a1a6c2a88325016202e202ec6dd1ced003e633800f009a05b432486650f621cfc3d38719000e01742128061011314c46b5874d064a0e1c23f8d21082d018600e85f90d1a33d4114405d801e001c627801d00ba26c2007c04d02da198c1a88385045e070c3b1803f059e192433287b10e7e0a4c0078c8f186e09941298b95188a00c40ff82210df61be436586bf172a17ec1da80610112074c02f8baf0b061c3c0718574801f0e146f6800f08610136026810f00c502e623f879f082e15dc672404d809a018e2fc85fd1339017626386e31ce2215c0888efb07620c1c6f7404d809a30ec2fc893500d627e2026c22f0b5a1b54218402f85e6279a012c53105cd001e07c8007005e00945328cc10f4e1d7422a823114b621740a58a431d562944016826319ca0be2012c02f0dea0a6c003816d0cca1ec439f8025009a271c4a48acd0c062c441c18b510372076c4328b48809b0094017816d0dea0a6c00386650f4a1d943d3875d01f210940268501097208c40b6829b0cca1ebc37487a50eca1c8c3d3875d0262220c20f84610776055c131805d07ee056c07b82a880bb26a45418b05061e0b541a48be6809b08c437a8f1115ba107c1fb8ab307060d0c0964025805e08c40b686f50536001c33287b10e7e1e9439187a70eba1cac07c83810172009456685b1152a0c3c07b8e1116860bdc02e81390d0a152a012c0f9000e00bc37a816d053619943d28723046202e41c087b10e7e1e9c3ae872b10ba009449985b10099009625c829302da19943d28765061204c420f83bb02ae098c13382550c6600945ba8bdf17ce2f8c05f80310566081c10f86f70df2351c35f824307ee018a05cc381128a2b14596888315220c3c07b8ded02b1013605c8926805f001c07c8009009a001c004802f0cc60d4407c816d0c9219943d3871901d603ec67a850081f725141dd8b2c81d7001c004816d0c9219943d387191cee08645c0402f800e002407c804d02da1d8c14d86650f621cfc3d38719045e0a4c00380090cc60d4407c82ed059639dc6898039070a070c01f8c8f059e099412983b5172a311401781ff0d89013652d8e891241001e10a80fb000e1bd4026824f02da0a6c25884e70cca1eb43c580ea809b05b400386f5053619943d3875d01f6085407c843702920af40e782311d560134527814b01df098c016404d897232ac1758e810fa9001e07d80f90cc60854077816d06a2323c2e9829b02920584258824f000e2794491804d1d25001e33587ad0f16001c12b404d897219ac3d786e90f4a1d943d6878b0f4e1d744f2892310be29d44be81010b0a0cac0db83f7043608740af84e30c1e107c1f4804c82c305b464785d3045e05840e7c5f914cd05860b68437186e0a4c6478161070a00fa0b0c26504a62e54622803103fe088437b8d47048a16dc2c2860f036d052651e8a5714b20d8c52e40fb842a03ec0a486f502c2073c0e440ff8972192407f41cf997e1e943b285f90bfa))) (q (ReplayFast.packedGroup 6 0x73e368846482c306dc07c8d3682b7073c0ad860102c107f65988b3b07ee2bc20fcc4850d1d07b62fa85ef0c2e37ca0ecc0f9036e0c547a7414b9b56052c00e416192fe05844eb41d18da634ec34841cf954e25545708a7b16aa11d45b041c3851233fc05780b30c2e126434b41a98c061804595400d85be09f40d4800d0373111c78c41a98a6e06a41db41b7846206dc17a833b1af906de05e80f9000d06b632d83a5048e0cc208fc38310ca047a0bcc49509e5047e1c180bd0a6e026408f41578cae184c6c881570bee07820b0c993123211d44e5415f960e2ba421d8afc82b718044cf41599dfa254a0abc5970be20b0c2e0414d8c022d020a4cf2d0add04e66dc8464826325543008918825b08ac1fa40998e02026208fc11f0247166c3fe810e823318044eb40e18bea03842f7411588162a8c6e480b30361038e30a80e28223196430a855c821f111c2fa410b804e1e0207fc74f136103ee6708df5119d03e6118874e81d733842df88ce81c7112c2f740e1858e0a2206dcc6118be10645c540bd86f608c41a28e4081731614303826c813702cc24c408985a6022463b8b92811332bc20a8b8e80d7320c62485af192500f61f5803c80c3196c04d405d87620bfc3ce403f8dc60ae2017c65b00cd00660168195057e10f2003c019005e001c01f8a7700ba01840758ece80c300640178007007e29dc7668a5b00ba07bc0048ecf1cd6375202ec02f00323d6201fc019005e29dc7678007070a0184017801900ba29445368007007e299468b8a5b147205b4004866b1a7a2dac3d8863101ee1cfc2298c68807f00640178a6d02da191c332805d14a229dc0038ecf070a024c01f803714b5017600c8f57005f0174017801901123b4202ec019000e01743128ed080bb006432e80b902da0064017805d0bf228ec33587b10e7e1e9c38c8a5d00d6279205cc0191da101ae69e8b6b0c6203dc229830a80bb00647688007017200ba01fc533022e3c6449e8f371b6a305a017c2fb0033038c02e8009003200fc0b680bd1d7200bc07c806a817b00644d8403f81c600fc02e8019001205b475c802f00d7263c3008aa4805f192433387a70e3239dc3d8873f0e5600cc017403f80320072017c6490cce1ec439f87a70e560ff4176874900720e2465b8653075d006e292801a80330174324800702da0e1401786670f4e1ec438c873f017a006424480ff00110066040800700ba00bc324816d0cce1e9c3d8873f0e560e1400c8d17007e2c2c312800907fa08642d8810f15160a0458b403f800e18942ff800700320174017864902da199c3d387b10e7e1cac1c2800907fa08642d8803f021e2a941408b56807f345c0d94019800e0174017803f00d6006458e406b807e00bc02e80070bfe2d7400cc64902da199c3d38719017a1ec439f87af0f061cac1c2806b00120ff410c85b1021e036c54a8b4311a6006206dc4b9021501ae324816d0cce1ec439f87a70eba1cac11b826b00d616c454a40bd81ee04540fc403f800e3b340d9402f80ba1924003816d005e07bc01f805d157617fc56f402f800e0e14030805d02da2b7c00380bd1a2e2b1456c86490cca17fc55d8385012632b425d8ad10f4a1c8c017403f81d600fc6ea40bd80ba2b3405e808115b102f602e8adf11160e14324800702da19942ff8abb0a6e024c01b8ac5022e19f433682390001017602e80bd01b614dc7618006817b036c003805d1a72038407d814f09de10942fc801d0c9205b433387a50e461e9c2fe80bd1321043e25d810b810a3822070c385000e018407d80db02da017469c838501c20a0429b86490cce1ec439f87a70e32122439584f902e21ad42fc89e881c305b443286490cce1ec439f87a70e3212245e585f901c1041e70880f703c503865108d3f143902f639583890d6a35fc0d6872b0c920bcc35a80bd0652038425d817881f7018c003862501f5018607f811900c103fe11b86c081f7018c06d8089000e017406d8d390c9205b433387a50e4630ec01785f9020d00be29b8f4b01260e142ab84cf10920a0401780fb0cb2156407f8dd9013e10f419784070329041e56d8d3f15a503fe2ab84b3127903ee2ac8659099e155c2838405024e0ca41c38d970582187416382aa81b726c400386250e7a05b402e80071a2e06cc2fd83fd043203ec2fc80db04ba2c6207dc2131c9e140a075c1ef03d902fe1d885a480d708dc03540bd8c9202f202ec0e300b902f637285e30f31017607580bd00ba02fc2fc80f9045102fe05e80eb01130e14432405d817a03ac044805d0c9205b433387a70e321ec439f8489017e03e61bc886481d702f404089b0818b17e439040bd817a02240b680c501d600742fc822881d717e45108a19142612e469e40c5817a0224324805d02da199c3d8873f0f4e1c64244801d017f19240b686670f4e1cac2fc85fd084a15ec4c884b90dca178c70440bd93620e14324805d02da199c3d8873f0f4e1cac11785b1018a1cf2044c007017a022439e40bd8c9205b433387a70e320ff4689821901ee19f405f80bd01b716141e18660817f192402e816d0cce1e9c38c8d1301ee0ff410c867d09b6001c0a780bf018b19240b686670f4e1c6468980f70f5e1e0c3b885f90bf626c41918b1f116a2a3400c8b19097e178465940bf87fa192433387a70e32344c01c82ed0f4a) (q (ReplayFast.packedGroup 6 0xde412585ef0886005c18f81b300563ac40e5867f015a039c04580ff1d65005e14780171a0d024e0c2811c810708bc01040819e86189c2d340318bf22d4a016cf15027202046ea8385097a039404e807b012600b411188491e321b441b38ca31bd100b60168385010212f403d8dd501ca169c018809d01260a4c1328263001a083c0a78082827318d45db409d837216445ea8e1f044606540154081927a02040f781eb0a6e024c42e81388103020449e8ba110ba0272107cdd5070a12f40498537043a19b40c28274841b2d9c30089dd0bf23c4c5b242018bf210b20a3c0c50011028e70f849c803f0e6c3e6801f1c3e090a00fc33f093a01f400f807f0146051c7a085f482db174c26c40c1818219bc0068a010b8e2c24027816d1b5608647028a44818319bc584800d1402080454282ef18d60804542866f001a083c55a8a0116122284010823d018200c45778b6b0cd603dc25a87b0818326ac3378b0900420834522800d1402080454282ef041e2ad41e18b030c8a199c3a487a70f6203dc395873f0cfa2bbc060893b0682086c1c382911b4e05c415181d3053a0ed2151c66f001a083c5008b0904022a1417786450e9203dc1068a450cb614dc55a81a5034219dc04586911ad2318a148c2991355086e76b86b2841b0804542866f001a083c55a8a01161219241fe83891d1e199c2e180f70f4e1ec40e9872b0e7e375401989aa8403083c3378b09114208340108201017f0de475f84f703020a3c05f420d86f237b4337800d14022c2410c83fd148a13dc57d83791d7a083475f818102e20bf44508aff1e12046c11985f2841f19bc0068a0116121a741bf8cc704360864148820e85371a740fa8ef08523228424e428f8e9e334a146c7470c81083e1fe8a44834704040d187190eba0c343188e968237046c57b86011e26269208dc11b15e9065e1e5840f090602d209bc52d0d36128c26b8477032e19ea06bc0d7026d070e1078832808b070c2d94017808a011c00881ab103a005c0ea80d4851739dc5204255845a112478c82548513237c31e878c82ab0554108409d9e4631e2028c09d19a9012e025805117210a0633a83d0840b081415a870a84fb12543be42758e9e0ab2086c54108020432135c53b0ef9099e1fb816084bb14c4756425984c216920ebcddf07ae10341f0851c8337176c34d84a303ae21947a18f210c16066c7a98cdf06c9095e1eb847b0df909562c8874f089207b2129c96b0c0228aa11bc2370561093e2e9858f1e863b1a09ec13d10b21334393424d8b2239ba124c2530481091e24083f080c7018c75c41e18c26078209cc13909550916284855f115d090632d824083f70bf41cf8da8800b1a8c3e6839b0a12103c0fd80050169090e1cd8509081e0b8402941b1888606c2120c39f0d9108ee1bc8ea9036608de22386fc832b09f40ca41838c7602ac0c183b88463111c015422d8a6e0de433d8185017908ae7088a148453156c220421f888611fc37e41f9878a07e210ecd431b11085e0688d308413092c2f882870055044e0898d78829717c42f781d5029506ce0d9834e839b04b42f341b3850e0ea20cec2ef0635063634d817b881e196c096868f11f2154c2b441698c022582002c39b0cb622bc0b481cd067e185c1238209000905a619f82490f823c7c39940e38b36038a087c59b021d04f6265872681ff3b6c19740b7860a02da07ac2990459023e35286d0804300843b18021042e26c203cc3791d79008603c885d004101e64d8817b0043086c03c80ff00420e1422c824c804303fc1c2874f033a00340db866b0f4e1d742d28efb0c7618f42c9808f00420ab4114859903660d04084813d01ea06340b4408f8b4a164c77d85a7070a0e7c35d834f011e087415740798a621a6c66580fe805f14c470784c9005e18442a780790a3a0e9424281e680f300bc3088f53074a362a010c02100f20ab20d9c5eb0366087c1918e3312823aac49d4229870a16942ca83b1011e0ab210ec2630439048631d81210989087e0d985eb1d1217e42ff893e843b16942d382530eed086e0ce85ab01fd082619f86350c7a0e6c0d6843281df086c077419d833a087c3a7800701fe0874104837c833b03fc3a7800719ce0b8c612819d0d71087e07f874f000e14ac673421d8e9e1c1400340d981b2284a10ac2150e5e25a210dc6010bfe25c210ac5ff0c02256a109ca131c222872104c39d1df60a42103c39906e61a742c88ed5054e0f32100c74f000d07fe208833c83b33b4422a41b78b8e36ac0b6411f823e26142ff899083531a342fc850082c30fac27840af83860a3a04dc6d3051a34ec1ff80af0135056e1d38568813b027476f414b888602d2096c6170c2a02d2046c64f0119047e3018601151903e61ad8d9904e210e43d140ef92fa180c52940eb8ba203aa05ec4490a520ee4290863b0d0239ba04cca490bfe2972046c79b1df100a62e38d4b02d900660d489b50bfe278a009c39d1be5003618a800d046233940ec837510ca03e40a580ef0039003600681d90a6e196407c8161045604b400c8029099e109a006c1d9001a0234115812d114e00b400982f904c60d32046c1b71a6e00361c181d910ca003408f833b02b5003605e8537070602641158625011a024c016800d0329056e05e81d9070621940db811f068e056a0a0c65b0281) (ReplayFast.packedGroup 6 0x1fd202bc591049a1e241638df30d3a015a004c10b001a17e400487a70e561e5406980a310ed034e03780d2821722340b181750f4e1cac0ae888d001a042c0fd814482eb020c0ae8173809e19aa0aec88d02ba058e30087f082bb020c789800682b300343f441478a7632cc25f864b07ee3ad2041c66f0105042e40f879510cd006e00d88688107242c041810b1e2624120a2c5f9111104a62ff88ac810302043f4410b8bf2242a041c60110250206300883e80bb3c24659817108720a22021c5370dfa119c048810c80233c4c3378011070a04e4003869d1a8a020a008c147070a1e742c98011045e381c040814500ba169c47e804304c61462040c1470f3a2174094401190ba051c3ce85951e260e14263822f1c0e042c008808102b213ac02182ad049214620acc1991e2614cc08e8f4e82170e141178e07028e1e742c984c71062042c02e41478c7a2eda09ec30b0179043603f82308213121c05e4047808e387c3788e1f1e9619e4403822f1c0d011e5c08225008d03a63c583590615011e0068023021a011c2dd813d1ce9011e32d804701d2051c29384010212101a0a3c10d0046003409e8f271bc9043632d800d1a7223f426380470422043466c85c50e9504f62c8885d028e34dc09dc4251d1206a209ccf4f005a34da04ec1c7013904de2ff8a4a825f18044af40159ab60052090c5f916b1043e0c0810f0e6e02ac1d486830be1045e2ec83ee820f18ac0278666820b0414016890f0c0224a2082c9250bfe24a2072cf430695006e70f801a81b3389412740cf8dc604f2063c529045102f600b8a2a815b18042ff89ad005a2ba204dc02d004101b6300896e80d709fc1be40679442019c2fc812080cf258c3008a208013028c0044061964217fc5b0401b817a1d3a00aca9f0bfe1804544802d1319003e19a801b1c26153c34d8525001e07cc0c583930a4218dc05681f901c9003e030809b0a9e1a6c292800f0a4214740e086370d261e7c1af856a801f07bc2a7800f1cf6026c34d869500ce18dc1c981cb0266001c106874d07ae00341a880c701b2033c23482c9031e01ac2548451002a176c03640d98136153c34d800f0d2a019c31b83931cf600341a881cb0266001c3a68de11e9a0562063c0b3030a0712007c54f0d36149424280c708de384c2a78469077a003c1c940c7890a02b431b83930a9e185c34d8525018e11442bc8e13079e009c1c740c7831e2192061c6270b49026e0fa801a806f0cf41e0402f820e0632012cb0707ee2d4a00bc83b107e00bc509809b143a12ec00b89e9022e177c09b89f9004a288401b87a70f5e1ec43ae87710dd21e0c39f80d90426030c09c80c7020a14f4289846b0ac904160ba817300761a9c36686d70db21b843ac8757020a04bc0ed8cb30ada35fc09d845b093610840ae40c783ba031c2b64139822e04dc3a78029002e27e44f4838b066e0b441178968825f14441e985648187045c04d802f004a04dc51080370f4e1d3c3b8872b0f52005c4fc859113d22874509884101f21ad46cc8f0905d6279421c8a1904de171411181ec804b045c04d802f06ae19a43d3875d0e9e084c07b8771143a005c50980c3123e1a6c4208ded03de00941c28dcb1432085421c8cb11b3214e40b8812f08ba0682061c357002e04dc4fc81170b2227a40178a130136287425d88411a6619a43d387a51bda1dc43918385042a1d3c08381ed031a10e44f285131106030a09bc137035e085207cc7730e5a03e209bc1af0105045e08b8008823b00b40414017802e0474090cf130011005e1bc8017198e085200bc017042904762ef8117818a1cf205ec5910f1a089c11c8187089a00aa04dc0bd0136008205ec2550189026e1178214805f00bc10a8083005f031442081210b4a00b40178a21002e09543c38a1d024602f450c84c71ce219641df402f820e00a469c825d06ae19943d28723123e210409085a50b3e00b44b48a19002e06bc3c389f913d204dc4418a0113ca196c0cb817b144a095c00483f704be09cc62b802f0135041e2538d30817b191c01484f51b9e123421c8cfa802f045c00b87a7006f19ac65f804f13c9005e5098037143a12ec34d8a210cee21043ae8771020e03142c88d4b0e9e171c3358d2d0f5e02443c181930a76286400b8f27017a048c31340bd9d7a0bf414385f2802f00dc50e869b1442284c25d87710eba1a7408380c513f2352c2e3866b0f5e1e0c0c9853b0cee34b4048821313ca030c4f48017021e04cc34183a8802f022c3a78d4b0d3a1a6c33a8017083a185422f85db096500de34e89f9006e27940038cbf045a20f43d3816313d100de34d8a13144219dc420804f0cd603144168449017a28640bf80370116024409681830bdd0316004802d0189045e08b86371649045e34d8a21022e28642b1869914561a6c510869d13f2345c48f81db0cd61ebc3c185670a7215b424688410a9a047409c8009127a031209cc4c710ae08dc0a28730823b0e1c4fc884113ca001c1c4823b13d1045e34e89f90cee19d408e81d303b6247c08b81a502e23c246da8a1c823b08fc5938a1c81af00ec1ea86a900161d0c2c686df07ee035c27f41078976041a07fc43f01fe3c4c4dd40ff8c022ce2049c52b012503960f380ad8a9e019c16684ac80d731140ef806a813b122c05a4017850e075439b85911c3e)))) (q (q (ReplayFast.packedGroup 6 0x196431a80671cea352c2d2813d01f6086412f807105150096328865b0cae196431a8637006200f406380a500c201ac2fc8529084608345af8b531cea2c1c0eb8025092a09f42e58ca9194a14e42598c790a3a147c2d280d1088a3784313825f09d2020a035c061006200f4052865119410186018803d014a19445b486510c6a17f45db89e280a319447a7403d8ca218d45db80188063194432c803100d600c43288657041a196c321803d14be29c45358a550a76099c523860b14f100f60188651013a014401886510cae08340308023163612441fb803d0b962d6a030c6510146014429d82ed006219645a38657041a190c030806f011a16145948b07004a0582046c53b0b3a057c3b4406f8ca218d42ed8ba51ccd018602880310c16194432b820d0cb203ec037826880a3194403080318ca2014432c8b470146195c106865b0c8618d473a803115e2046c5838023024a2c042c2853b05da1e5c04687610eda006c69384fd0b4a167c07b81270173098412f816a8063194432c80a30cae083432d864302322d1c2e58031169629c45af83f705da02e2018c031092a17e459f826b16b104665b48b6114f62d545ad858505da1672028c6510cae083432c863500a239d407d8b5516b603045b0806f87ee18d429d8147087201bc65340518ca2196432b8635023203fc5988b350a7639d457881fd01f6125465380511949046608c86590ca200b403b41199e26194432b820d0c6a39d408c80750a7609f411a41198ca23c4c08c41259cea291a052c6350c6e39bc34388c0814718d45db8651001a094a04ecb41010317fc5874073817a17fc5044005823a0012032c00d00e50166331813b0211007e4e6835d0849004e00681c31e6500160d7812900ca1a74006802100b200144d8859103da0494047850b0422190431082770386067c057400580261f3406c839b02521a7400f80a50009004e4d88065004201640098129001a16440f686210146023a02cc02102521a741cc86b11d6e1a44040801d00b2081c0f8809c825305740d78021025218d42cf825f04b61a741e382810d1615f20aec1f50251015e331805682b302c40e6413d84b2352a098ced31a9504a609881af00420dfc094863500ca1a740f680130c4204cc1f3868904b6312a098c69d02520dfc33d86390d5a0644103412b9a4e319411541298cb618d40068c870251007e00f843281af035c10a405780ae005a094c663021238140ec41219cee356c516411f8c96143a00ac01500cd001612180048217001c789810a822f0de40d9410b958e18044ca4107931601344c440e1801a0854119828e81bb17f455240d79ab6047a004c00901ad034e004840281530024354400b8012002a049c0090d55020e5b78165003501de5aa86011395008e011807681030dcc1cc829a80ef01dc42e80c080ef01dc0604023810204740118afd0102059c0118120800314d40004081836a01de30589cc80eb18044e840499ab60ff45174023804601d434c8651001a27ec57580770bb219543388a3f126e068c57c83270092046a03bc6510d422ab203ac0230bfe045c5714073811e113a01fc021051e00fc2d2406f8d0e17ba035cb150bfe2d5202ece0501dd015e0ce813c80371f1401681308023180405e4009810600243d380568013034c00480830036003402e80110c0604a407081b70cd501760418219036e0024335401b80d616442d28219001a00443008603019e22ca008c0090e32020c3f48e770616041c3f54009801a002403b80808013002403b801b0ee201ac041800d05ca019c0088093105601744174009801a02a403b801b0e5601ac004806f00e601d440d86b506b6205c175865b0b2216945ea8641044e0a7a054c077001a020203bc01b0ee21c64039807701a602a406e821906220c2c07b86311b6a042c30185171151042e03980770215037606e80a980361c640548219062203dc095806f0a66133427541458886087c2f7410b8a2e1fea04dc0ab0b49006e04d810b003600b4452401b813601dc03987711b32042c395802d001a01ac41288a90f2a006a085c0a90252042c070c60111660894119807700e61dc46cc806b0b2201bc4728449086a3bfc07041298fee1804462410b8fea056403b80730ee236643fd872b00d61e5411687ee81531d3c035409b8f621cfc04184570136034c010807700e61dc46cc872b0e32002410c86030ff600343f48e770f2a0c443f580a90fdd0376010808281a73c4c035409b80d6180c78987f680d701ac30085f9100a17fc01688ac80d724042fe880b0bf600b445940578cd600a404140098106015c035885f0c920024334406b810600246338c990bd1015e04181730013042c004800d00ae1e9c38c806b107e217c04d880b0bfa39dc0a889008137020c73b8219013501ae03780a305fa375c7368397120217f4405827b00d608e43828185069e05f42c982b7048901ae04d808280af21ec00687a70e561e5400b808280131e9c085800900ae17e40068ce701ba01ac2c8872b00e601d406988170666206a06ec77101ba2384294812881bb01cc03b8d990a2e12fc461801111a1034e39587950e32037442340578bf2015c300880480af18043f585910b4a1e9c3b8871900e601dc10c80570ff636643fb85ff0fea1a7429988eb1cee1fa202bc0570bfe) (q (ReplayFast.packedGroup 6 0x14fc0bb89830dda0fa40494017806e01140168059001a16440b987a70e32005c74485a5043207b46ad830b0622110c08282eb01ee013a02cc00d0b2205cc3d3871900b2005c06f8a9280b300342c881730f4e1c64029860101be2572029c601130d014630a81b0809f14dc7a58341028206b40f280b5042e05ba022c021001a08640b987a70e32047406b403d8aca01bc6ba4037823a002400e866302e61e9c02280370f5e1e0c3d687510e32013c764842516d603dc0288d5b05de086401e83c309ce014c32283411702072424a856d03a605bc02d842b09ba054a029c9df05de05cc3d2804f09ce1614655811f097627243c789ce807b05cc3d387190cc60014004801d008a01446ad8063084a2dac07b800d007a14dc01b87b10e7e1cac0128299053a1ee46d383b506820e1c0b881d3034a05bc33b806903a21a446b48c5280a3014430080dc80a326442fc898e808b00340844037801a047402c40098d3614c46658008806300340b4401f8a623b0a004c01f001214c47818005062d007e0048007001a3c0c00f83570102005a00fc009000e16447578009000e164400f800d1e06003c012874f04320554022806b0061007e00486470c920aea004c69b001e05cc3d3875d0ee2002414a8e5706f23afc29c8171003e180401b85151a3212ec597403780120a541bc8ebf0d36395c29c800f02e61e9c3ae877102e2007c300802316662d1475587371631007e00f80231372270c7558cc7135d007e74d851480130034004821500a60312004c00d02e61e943b287a70eba1c6418e85310d36003c01e8457006e01442fc860100a6263c2128807027620043948e8901fa12ec0f782e70bca03644e389a90d8e007c323811f1a4a162400440539c3e00ba028c037001a00f400785f90dd600bc4e64037801a00dc01ec173007a1e9a01bc40f0d3601446b585510e9a0e9401b8807067a0f041b28485037e118a01bc5510d36387c088803680a3014443e89910bfa00bc5524051801e0d5c0b987a70e3200943948d5b01ee086414780531c3e0142029c7a5084a3bbc042839480a31a6c0c685910246027c05081f3094e022c17f83c101e6068201ec02104321c6406b402580a20474012800d007a0852028c00d0ca20094039803d801a194432b86350cb200f401280bd0e9e00b4018c6011a9639d409e825f01f601c44ac4025807a009434d865b0c8600c402880530e6e02060a8802900d7381437984c080a700b4028c0310cb6008410c822f00b900c601e874f0ca200c41178018806318d473a8025007a194432c800f0062195c31a80fb00a2006c080874f04320c4438f8d4b027a1d8412f8e1100e2008a028c0250a5e00f470f869b00a21a1c30a861700a602042bf4053804a14bc01e80510c2e387c0ff4051804a219401e869b0cb6196431a85f100a2352c2d2813d04be06ec34a85730291014601686590ca201dc01e88cf087218d42f88271004a1a6c01686510cae0834018800f0cb601447528285058a014c34a853900d629ac5ad89d115aa1b9c54d406b9aea1dcc3a0806a80a300f446784431c3e0094028808183d207da028c03d119e10e4012869b005a14bc328800f0cae0834018857f0a720144035ce5f07f1019e30080c080a31d9c3b88d7500ea2d6a01ec65b007a001e0028006807b0094018800f001a194432d86570cb218d41068b47007a2da405e8a7b16aa1614326875b00a22cac75580c10bb62e9430189e280a31944012800f0cb22d5400680bd0062195c1068b470cb629ec326875b1c66006c3cb876d0c8618d40cd80c107ee349c27f80f7024e167c2d281ef04c23b9a01ec60100a217e4328802d13c100c6328803d168200c430089c0806729744df8033152500f600286510c6a3abc00680310cb6001c0a88011807a00444ae403d87fa29743008972806304743288b41005a0202012c0250cb600c401e86430cd21e9c38c80670042086473b809880cf196c0128005000e00f401886430cd21e9c38c80ff0cb202940338a5d02a239da033c6690f5e1e0c3d3877100ce032c300806b0a7600b44dc406b805a26da033c4950046180401689b71d36013201ec025000a194401886430cd21e9c3b8865b01fe001c32b8659001a282c50780bd0b9217fc50180a5141a32cc04b84f48063190c0128005007a19a43d387710eba00c432d80070bbe196431a8021043201ac1ae8e11007600a404180670bfe021c29d8cb30c5a34d423884f2810f1524526406b807a00c403580838bfe003431a8601176e256a035c031004a008410c803d00d6190c33487a70e32196c2ff832d0241019e7028136807b0094018865b000a001c32886430c6a003405e86690f4e152478980ee8063009432d803d00ce12ec32c86510c8618d400680bd0cd21e9c3d787190ee21e0c0188549009a299a033c65b000a001c05286510c6a003405e808714d100f601e865b004a001400380a508ae177c00686590c8618d401485a50cca08643d3875d0ee2019c6938cf3007601ac27a8cb300df123c0bc406b8cb6009400280071a96195c32c86350046104c07d813d04be01c2033c0290cca1e9c3ae812b01ee019c50a83fd14c1019e01486650f4e1dc438c84bb00c239dc300802d12e901860f1812e807b009432186690f4e1c64018c00d004a001432d80070cae) (ReplayFast.packedGroup 6 0x20c325800502a200040038705001a018c300804d0092006403081bd005e00fa002c01305de180402e82d90c3e188c13685890b0e002c05486ff0d7e088402f8d5b002e1d4c38f40038006006c0028009005a00040808009000e01a404787290e3e1d847418020800b00140498056804301ac018400380120084013802d00050086010801a80531d3c00340218bae0024000802d011d007608081db054100460298085009d00260108f130031000e30080568003024c1bc8ded003a000c03b8073001219ec008800100fe00ac40e874e800301cc03b8379000202043428034802301d403c80808007025c012809306f237b400e806500321cdc00886830d0a04cc46782871bba000a008c3791bda00742c880111d620dac1b481d5028a169405a803700650046181830506f237b400e85910b4a010c0088367005100461bc8ded003a16440a2836d002212cc03e838e8007025c012809901260de46f6801d050e075403e851b0bda1a5c34783a306c219d436880030886004405a40038006022c048803b0082005201dcce301ce0252015c11700561a1401d409981260de46f6801d0ba6352a04bc093019e0062049cf13000d000603b80730001024605880a1014e091a047c0490c020112046c00d00c5022e23c8002811311f417440178852005a043c3ed002d021624a801681070fdc00b40018a420002040c523000101ee224800080f311340004077830a000203ac4d5000101ce295800080a302cc02840718b2204c2037c591027901b632b81e080c7018c789810880d715640004005800a0532034c00500ed006e002801a80cf00141064065800a1b0a031c00504a50066002801880c3001435e405d800a203a02dc00516a901660028ae080af00144e04053800a278a027c00513ad0136002899e809700145b04049800a264a022c005154d00fe002897e807b001453d4039800a272a010c0051e9d001e09c8005807200f400382fd000a008411282330d760e7c32d829f1e8e19042c885930762080c05b86790e11001e0038004807b00140038005019e011201dcdd9000100e6067800480631dec0004029806e043a00ac3e3085e005a007c00f0001001e003822f019e0052011c0eb01f5001e3a780068027172c00b40018cde00a408e89cd005200e40148023006229a40b987a70e32003450e85910026387c10c822506160c4417580f707e603640008b330202252c1a0860b027a005c07d8070800308940004031804600a42c880131c3e0474018803b04320894002829f0c0225dc0b9865b0f4e1ffc320403b805200e601f8004806304740184023805216440098e1f023a00340118005007e086411280390b9e18041fe8960807300a401f8219143a0ff42e380e4805300a45ad802d00e900a658d85ff16b5009e0028b40802f19bc00b81c9002e03040168200802f019c01385911c3e00a400b81730f4e1c64002865b0b4a086418582eb051900a60068591176e2562013c0c1004e3c4c0364027802e030400685910b4a167c10c822f0b8e0ff43008958802f02b4060401384661692002c017000e182c00b8007000a1d3a008c53701160b5c0d3400986060dba002c029002e001c009800900220de40128cf10072001401380e318f2010a002c0290022004c1bc8cf1002e002429b881d0e6e001c2c88e01000a00941a78627063e0eac1d1868301ce19041ef814b01923aca01cc5910a6e38040d381a50116039c0ac84b30085004e00980390466008201cc0130022061400b8009000e0a3c01bc0910a6e05f40c0818500f60de468381ab08ca0b5c06a812d03aa0e840a5863d0311004e008817d030201ec00b8007004a02ac0098209025a00ce0458038802700dc10c80170066004a01bc011002e00dc00340398a6e060403d8379021e0a1c1b381cf005500de03d8181013500ce78980068023004400b800704aa00a600b811d002b008410c8013801a017410a4011823a00a400b80070cd6004c0088d4a80271e9c38c8017000e16440068009190e0052008c66b0f621cfc3d287230f4e1cac002800d0cc6005c009810b002200cc029860112e625743248e8f0dca3cd401c82b501e9004e33587a70e32005c0038591002616940068663043201240b480bc80271ebc3c187a70ee21c6400b8007001a12ec3a7821901ae01340c985390a7e14f402b8017000e00dc3a78df3004a16440f680090c0216cc3a78133041600340478e1f0b22177c2ed8131027a189c12f8dc90026311401d8301023500ee025808901b61c343bc8391019a02ec10240378012001400b8007004a02cc30b803704f2164409988cf058a0a0c05780650d2214dc6838677021a039c269864101da03c461e8d4b01721d3a01bc0b3013e002425980170c16001a00bc017006e01e400481d5007600846a5825104be090201dc59106f20bf475886bb073e00940068537017e051405a808b05ae073c5dd8113022d005e01b85910b4a011401b802d0246387c2c881730f4e1c6410c81ed0892005c17582ff0616038200bc017001a01140b987a70012086401b8591005a07b4224860100b21c6400a84390246387c2ef87af0f061dc43ae80250c8212dc27080f70076356c4b0804d00c21714313403b89be138401d8601005a115c00689570fda262c083830b01fa00f428b804705e2))) (q (ReplayFast.packedGroup 4 0x112001c0070b221694005852f004a1a6c66280030be206ec3484003801a018c00180250b22169410c859f0b8e0014013805b0016003c29784b91c3e1814309861704a2019c189864b0106008c037807104be00441e484fb0e2e03a43b54011801a018c001814f000a016c01385470a8a31d46308c451722021c069400b805a002c03d88cf0b2217d416385a5000237ca005c0050096016c29d85910c16167c0378c670046019c00a80830ef202246534005800e3c4c00c81af000e0004002816d00cd00163008057000e002c0088623001a018c00080190c16000c0a78005004212ec01281230b2201842d48029022a07b4313843909a604fc77a8834800b1804003800d00c60004024860b009a01a40ab84b9026a019c07e81030c96020c0024011811a0044000808e8023002c3008057009a007400d83530032158400380610a6e014400980671c4a01b42d98e9500223384138843900f61cd424b84bb01ee00fc41a81430a72015424f86770192056a009c01906a6001c028800b0c02015c00e801b0b2216a4014821903da356c0de843900f61c5c01f84bb0ede32cc28980390a72011c268400b800e180400080930032013c02b804902461c14026800d00c6000c34d800f00a2053c00f81ef097601a42f284090e6a01b407e810300ce) (q (ReplayFast.packedGroup 1 0x1c010815106161c6438d873b01f2000414b83548003001400582ef000600b400380010246054418587171aa616440328cb7007a1714061400b8002) (ReplayFast.packedGroup 0 0x19bc0498019019e00240d7808d000a0164002800b05de00b4001802700a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22267 : (runProg 6 (evenMask 217) (s22267,get4 s22267 0) p22267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h84 h98 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s22267 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4237,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z5360 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1793,Z7276,Z1793,Z1793⟩,(R u62 (R u54 Z2787 54) 62)⟩,⟨⟨Z247,Z4422,Z247,Z247⟩,⟨Z1060,(R Z5518 u120 120),Z1060,Z1060⟩,⟨(R u71 Z2016 71),(R Z7752 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 Z3245 127)⟩,⟨⟨Z456,(R Z4711 u120 120),Z456,Z456⟩,⟨(R u121 Z1277 121),Z5691,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2214 u44 44),Z3498⟩,⟨⟨(R u78 Z631 78),Z5222,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u126 Z1544 126),(R (R Z6802 u44 44) u108 108),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2506 u108 108),Z3760⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4264,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z5400 u120 120),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1831,(R Z7450 u28 28),Z1831,Z1831⟩,(R u54 Z2891 54)⟩,⟨⟨(R u71 Z322 71),(R Z4504 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u54 Z1095 54),Z5577,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z2061,(R (R (R Z7813 u44 44) u98 98) u108 108),Z2061,Z2061⟩,(R u126 Z3303 126)⟩,⟨⟨(R u78 Z484 78),Z4809,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1355,Z5736,Z1355,Z1355⟩,(R Z2345 u125 125),Z3570⟩,⟨⟨(R u78 Z699 78),Z5247,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u127 Z1594 127),(R (R Z6870 u44 44) u108 108),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R (R (R u114 Z2608 114) u118 118) u122 122),Z3841⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4304 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),Z5447,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1899,(R Z7590 u28 28),Z1899,Z1899⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z341 7),Z4571,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),Z5610,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u57 Z2097 57),Z3353⟩,⟨⟨Z525,(R Z4856 u120 120),Z525,Z525⟩,⟨(R u84 Z1428 84),(R Z5786 u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2406,Z3620⟩,⟨⟨(R u71 Z733 71),Z5275,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1649,(R (R Z7078 u44 44) u108 108),Z1649,Z1649⟩,Z2661,Z3935⟩⟩,⟨⟨⟨Z163,(R Z4360 u120 120),Z163,Z163⟩,⟨(R u84 Z1012 84),Z5473,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z7690 u28 28),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u1 Z405 1),Z4635,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1213 84),(R Z5650 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3425⟩,⟨⟨Z575,Z5200,Z575,Z575⟩,⟨Z1484,(R Z5850 u120 120),Z1484,Z1484⟩,Z2454,Z3713⟩,⟨⟨(R Z780 u14 14),Z5308,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1700 65),Z7220,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u54 Z2725 54),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4242 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z827 1),Z5371,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1813,(R (R Z7288 u44 44) u108 108),Z1813,Z1813⟩,Z2831⟩,⟨⟨(R Z272 u14 14),Z4455,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1070,Z5535,Z1070,Z1070⟩,⟨(R u71 Z2022 71),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u78 Z467 78),(R Z4722 u120 120),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1288,(R Z5705 u120 120),Z1288,Z1288⟩,(R Z2239 u108 108),Z3506⟩,⟨⟨Z651,Z5226,Z651,Z651⟩,⟨Z1554,(R Z6819 u28 28),Z1554,Z1554⟩,(R u57 Z2522 57),Z3773⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4278,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 Z899 114),Z5413,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z1843 u44 44),(R (R Z7479 u44 44) u108 108),(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z327 71),Z4523,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1124 u118 118),Z5588,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2074,(R (R Z7828 u44 44) u108 108),Z2074,Z2074⟩,Z3319⟩,⟨⟨Z496,(R Z4823 u120 120),Z496,Z496⟩,⟨(R Z1364 u28 28),Z5748,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u126 Z2382 126),Z3589⟩,⟨⟨(R u78 Z703 78),Z5254,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1600,Z6882,Z1600,Z1600⟩,Z2613,Z3860⟩⟩,⟨⟨⟨Z88,Z4318,Z88,Z88⟩,⟨(R u84 Z952 84),Z5454,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1905,(R Z7596 u28 28),Z1905,Z1905⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z361 71),Z4590,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),Z5618,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2115 121),Z3373⟩,⟨⟨Z543,Z4872,Z543,Z543⟩,⟨(R u84 Z1435 84),Z5798,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2425 u63 63),Z3645⟩,⟨⟨(R u71 Z742 71),(R Z5282 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1654,(R (R Z7141 u44 44) u108 108),Z1654,Z1654⟩,Z2671,Z3955⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4379,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1017 84),(R Z5485 u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1977,(R (R Z7723 u44 44) u108 108),Z1977,Z1977⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4654,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1232 u120 120),Z5661,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R (R (R Z2186 u98 98) u108 108) u122 122),Z3437⟩,⟨⟨(R Z595 u108 108),(R Z5205 u120 120),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1495 u125 125),(R Z5869 u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R (R Z2478 u46 46) u64 64),Z3719⟩,⟨⟨Z791,(R Z5337 u120 120),Z791,Z791⟩,⟨Z1714,(R Z7248 u28 28),Z1714,Z1714⟩,Z2758,Z4191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4246,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z5378,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1817,(R Z7310 u28 28),Z1817,Z1817⟩,Z2848⟩,⟨⟨(R u78 Z291 78),Z4470,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1075,Z5547,Z1075,Z1075⟩,⟨Z2041,(R (R (R Z7765 u28 28) u44 44) u108 108),Z2041,Z2041⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u78 Z473 78),Z4772,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5721,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2310,Z3546⟩,⟨⟨(R u78 Z682 78),(R Z5232 u120 120),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1574,(R Z6841 u28 28),Z1574,Z1574⟩,(R u121 (R u114 Z2538 114) 121),Z3825⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4286,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u114 (R u84 Z905 84) 114),(R Z5428 u120 120),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R Z1867 u98 98),(R Z7491 u28 28),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z331 71),(R Z4542 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),Z5593,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2080 u120 120),Z3326⟩,⟨⟨Z503,Z4833,Z503,Z503⟩,⟨Z1389,Z5759,Z1389,Z1389⟩,(R u126 (R u78 Z2390 78) 126),Z3609⟩,⟨⟨(R u7 Z713 7),Z5264,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z7012 u44 44) u98 98) u108 108),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2626,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4338,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1000 84),Z5460,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1920,(R (R Z7627 u44 44) u108 108),Z1920,Z1920⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u71 Z367 71),Z4607,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1184,Z5628,Z1184,Z1184⟩,(R u121 Z2123 121),Z3385⟩,⟨⟨Z547,(R Z4898 u120 120),Z547,Z547⟩,⟨Z1443,(R Z5811 u120 120),Z1443,Z1443⟩,(R u127 Z2433 127),Z3656⟩,⟨⟨(R u71 Z749 71),Z5290,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1658,(R (R Z7167 u44 44) u108 108),Z1658,Z1658⟩,(R u114 Z2695 114),Z3990⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4394,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,Z5492,Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3119 u122 122)⟩,⟨⟨(R u65 Z430 65),Z4666,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),Z5670,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2200,Z3469⟩,⟨⟨Z599,Z5211,Z599,Z599⟩,⟨(R Z1499 u125 125),(R (R Z6744 u44 44) u108 108),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2488,Z3735⟩,⟨⟨(R u78 Z798 78),Z5344,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1768,(R Z7254 u28 28),Z1768,Z1768⟩,(R (R Z2767 u118 118) u125 125),Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4258,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R Z5387 u120 120),Z864,Z864⟩,⟨Z1822,(R Z7401 u28 28),Z1822,Z1822⟩,(R u127 Z2868 127)⟩,⟨⟨(R u71 Z318 71),Z4486,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u54 Z1083 54),(R Z5563 u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2052,(R (R Z7787 u44 44) u108 108),Z2052,Z2052⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z480,Z4782,Z480,Z480⟩,⟨(R Z1339 u122 122),(R Z5729 u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2332,Z3564⟩,⟨⟨(R u78 Z691 78),Z5242,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u127 Z1583 127),(R (R Z6852 u44 44) u108 108),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u121 Z2547 121),Z3835⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4299,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u114 Z909 114),Z5439,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1871,(R (R (R Z7542 u44 44) u98 98) u108 108),Z1871,Z1871⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z336 7),Z4554,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),Z5603,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u57 Z2086 57),Z3339⟩,⟨⟨Z515,Z4844,Z515,Z515⟩,⟨Z1393,(R Z5771 u120 120),Z1393,Z1393⟩,Z2401,Z3614⟩,⟨⟨(R u7 Z720 7),Z5269,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,(R (R Z7031 u44 44) u108 108),Z1637,Z1637⟩,Z2634,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4354,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),Z5468,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1925,(R (R (R Z7648 u28 28) u44 44) u108 108),Z1925,Z1925⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u1 Z392 1),Z4614,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1202,Z5634,Z1202,Z1202⟩,Z2131,Z3415⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5196,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5833,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u127 Z2439 127),Z3689⟩,⟨⟨Z775,Z5303,Z775,Z775⟩,⟨(R u1 Z1674 1),(R (R Z7198 u44 44) u108 108),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u114 (R u84 Z2707 84) 114),Z4006⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4410 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1053,Z5504,Z1053,Z1053⟩,⟨(R u71 Z2007 71),(R (R (R (R Z7744 u28 28) u44 44) u98 98) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3209 126)⟩,⟨⟨Z443,(R Z4700 u120 120),Z443,Z443⟩,⟨(R u121 Z1270 121),Z5680,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2209,Z3489⟩,⟨⟨(R Z621 u14 14),Z5217,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z6783 u28 28),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,(R Z2501 u108 108),Z3754⟩,⟨⟨Z803,(R Z5349 u120 120),Z803,Z803⟩,⟨Z1779,Z7263,Z1779,Z1779⟩,(R u62 (R u54 Z2774 54) 62),Z4218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4238,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z821 1),Z5363,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1794,Z7277,Z1794,Z1794⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R Z268 u14 14),Z4434,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1062,Z5528,Z1062,Z1062⟩,⟨(R u71 Z2018 71),(R Z7753 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 Z3246 127)⟩,⟨⟨Z460,(R Z4712 u120 120),Z460,Z460⟩,⟨(R u121 Z1279 121),(R Z5699 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2236 u108 108),Z3500⟩,⟨⟨(R u78 Z632 78),Z5223,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z6808 u28 28),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,Z2507,Z3762⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4266,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z891 84),Z5408,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1834,(R Z7451 u28 28),Z1834,Z1834⟩,(R u54 Z2894 54)⟩,⟨⟨(R u71 Z324 71),Z4506,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1097 u30 30),(R Z5578 u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2067,(R (R (R Z7814 u44 44) u98 98) u108 108),Z2067,Z2067⟩,(R u126 Z3306 126)⟩,⟨⟨(R u78 Z485 78),(R Z4810 u120 120),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1358,Z5743,Z1358,Z1358⟩,(R Z2346 u125 125),Z3572⟩,⟨⟨(R u78 Z700 78),Z5248,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u127 Z1595 127),(R (R Z6874 u44 44) u108 108),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R (R u114 (R Z2610 u98 98) 114) u122 122),Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4306,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),Z5450,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1900,(R Z7592 u28 28),Z1900,Z1900⟩,Z3018⟩,⟨⟨(R u7 Z342 7),Z4575,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),Z5612,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u57 Z2099 57),Z3355⟩,⟨⟨Z529,Z4857,Z529,Z529⟩,⟨(R u84 Z1429 84),Z5792,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2408,Z3632⟩,⟨⟨(R u71 Z736 71),Z5277,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1651,(R (R Z7091 u44 44) u108 108),Z1651,Z1651⟩,Z2663,Z3939⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4362,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1014 84),Z5476,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1974 u118 118),(R (R (R Z7693 u28 28) u44 44) u108 108),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3071⟩,⟨⟨(R u65 Z415 65),Z4636,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1219 84),Z5655,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R Z2160 u44 44) u58 58),Z3427⟩,⟨⟨Z584,Z5201,Z584,Z584⟩,⟨Z1485,(R Z5863 u120 120),Z1485,Z1485⟩,Z2463,Z3715⟩,⟨⟨(R Z782 u14 14),(R Z5310 u120 120),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1701 65),(R (R Z7223 u44 44) u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u54 Z2726 54),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4243 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),Z5373,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,(R (R Z7289 u44 44) u108 108),Z1814,Z1814⟩,Z2832⟩,⟨⟨(R u78 Z288 78),Z4456,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1072,Z5538,Z1072,Z1072⟩,⟨(R u71 Z2023 71),(R Z7762 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 Z3256 127)⟩,⟨⟨Z469,(R Z4723 u120 120),Z469,Z469⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5713,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R Z2240 u108 108),Z3519⟩,⟨⟨(R u78 Z679 78),Z5227,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1555,(R Z6829 u28 28),Z1555,Z1555⟩,(R u57 Z2524 57),Z3784⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4279,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z901 84),(R Z5415 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1844 u44 44),(R (R Z7483 u44 44) u108 108),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z328 71),Z4535,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1126 u118 118),Z5589,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2077 u120 120),(R (R Z7843 u44 44) u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3321⟩,⟨⟨Z497,Z4826,Z497,Z497⟩,⟨(R Z1365 u28 28),(R Z5750 u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u126 (R u78 Z2384 78) 126),Z3591⟩,⟨⟨(R u78 Z704 78),(R Z5255 u120 120),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1606,(R (R Z6897 u44 44) u108 108),Z1606,Z1606⟩,Z2617,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4322,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z5455,Z969,Z969⟩,⟨Z1909,(R (R (R Z7608 u44 44) u98 98) u108 108),Z1909,Z1909⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z362 71),Z4594,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),Z5620,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2117 121),Z3375⟩,⟨⟨Z544,(R Z4880 u120 120),Z544,Z544⟩,⟨(R u84 Z1437 84),Z5800,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R Z2427 u63 63),Z3647⟩,⟨⟨(R u71 Z745 71),Z5283,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1655,(R (R (R Z7148 u44 44) u98 98) u108 108),Z1655,Z1655⟩,Z2672,Z3967⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4382,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1019 84),Z5486,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1981 7),(R (R Z7728 u44 44) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4655,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z5664,Z1235,Z1235⟩,(R (R Z2187 u98 98) u122 122),Z3441⟩,⟨⟨(R Z596 u108 108),Z5206,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1496 u125 125),Z6716,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R (R Z2479 u44 44) u64 64),Z3721⟩,⟨⟨(R u78 Z795 78),Z5340,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1723,(R Z7250 u28 28),Z1723,Z1723⟩,Z2761,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4247,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R Z5379 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R (R (R Z7358 u28 28) u44 44) u108 108),Z1818,Z1818⟩,(R u127 Z2862 127)⟩,⟨⟨(R u78 Z293 78),Z4474,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1076,(R Z5548 u120 120),Z1076,Z1076⟩,⟨Z2044,(R Z7768 u28 28),Z2044,Z2044⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u78 Z477 78),Z4779,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1328,(R Z5722 u120 120),Z1328,Z1328⟩,(R (R Z2316 u46 46) u61 61),Z3547⟩,⟨⟨(R u78 Z683 78),Z5233,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1577 u63 63),(R Z6843 u28 28),(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u121 (R u114 Z2541 114) 121),Z3829⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4294,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u114 (R u84 Z906 84) 114),Z5431,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z7502 u28 28),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z332 71),(R Z4543 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z5594,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2081 u120 120),Z3333⟩,⟨⟨Z509,Z4834,Z509,Z509⟩,⟨Z1390,(R Z5765 u120 120),Z1390,Z1390⟩,(R u126 Z2391 126),Z3610⟩,⟨⟨(R u7 Z714 7),(R Z5265 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z7018 u44 44) u108 108),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2629,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4342,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1003 84),(R Z5461 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1921,(R Z7633 u28 28),Z1921,Z1921⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z368 71),Z4608,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1191,(R Z5629 u120 120),Z1191,Z1191⟩,(R u121 Z2125 121),Z3386⟩,⟨⟨Z548,Z4899,Z548,Z548⟩,⟨Z1447,Z5812,Z1447,Z1447⟩,(R u127 Z2435 127),Z3658⟩,⟨⟨Z758,Z5294,Z758,Z758⟩,⟨(R u1 Z1666 1),(R (R Z7168 u44 44) u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u114 (R u84 Z2696 84) 114),Z3994⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4402,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,Z5499,Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R Z7740 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R u65 Z431 65),Z4695,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),Z5675,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2202,Z3471⟩,⟨⟨Z615,Z5212,Z615,Z615⟩,⟨(R u126 Z1530 126),(R Z6754 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2489,Z3737⟩,⟨⟨(R u78 Z799 78),Z5345,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1770,(R Z7255 u28 28),Z1770,Z1770⟩,(R (R Z2769 u118 118) u125 125),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4259,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z869,Z5393,Z869,Z869⟩,⟨Z1824,(R Z7413 u28 28),Z1824,Z1824⟩,(R u127 Z2869 127)⟩,⟨⟨(R u71 Z319 71),Z4494,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,Z5564,Z1088,Z1088⟩,⟨Z2053,(R (R (R Z7799 u44 44) u98 98) u108 108),Z2053,Z2053⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z481,Z4786,Z481,Z481⟩,⟨(R Z1340 u122 122),Z5730,(R Z1340 u122 122),(R Z1340 u122 122)⟩,Z2334,Z3566⟩,⟨⟨(R u78 Z692 78),Z5243,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u127 Z1586 127),(R (R (R Z6859 u44 44) u98 98) u108 108),(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u121 Z2550 121),Z3837⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4301 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u114 Z910 114),(R Z5440 u120 120),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1879,(R (R Z7548 u44 44) u108 108),Z1879,Z1879⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z337 7),Z4558,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),Z5604,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u57 Z2089 57),Z3341⟩,⟨⟨Z519,(R Z4846 u120 120),Z519,Z519⟩,⟨(R u84 Z1422 84),Z5781,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2402,Z3615⟩,⟨⟨(R u7 Z722 7),Z5270,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1638,(R Z7043 u28 28),Z1638,Z1638⟩,Z2635,Z3895⟩⟩,⟨⟨⟨Z141,Z4356,Z141,Z141⟩,⟨(R u84 Z1009 84),Z5469,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u54 Z1936 54),(R Z7650 u28 28),(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u1 Z398 1),Z4622,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u20 20),(R Z5635 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2136,Z3417⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5197,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5835 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u127 Z2441 127),Z3707⟩,⟨⟨Z777,(R Z5304 u120 120),Z777,Z777⟩,⟨(R u1 Z1675 1),Z7203,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u114 (R u84 Z2708 84) 114),Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4411 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,(R Z5506 u120 120),Z1054,Z1054⟩,⟨(R u71 Z2010 71),(R Z7749 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z444,Z4702,Z444,Z444⟩,⟨(R u121 Z1271 121),(R Z5684 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2210 u44 44),Z3491⟩,⟨⟨Z625,Z5218,Z625,Z625⟩,⟨(R u126 Z1539 126),(R (R Z6789 u44 44) u108 108),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z2502 u108 108),Z3756⟩,⟨⟨Z804,Z5355,Z804,Z804⟩,⟨Z1782,(R (R (R Z7268 u44 44) u98 98) u108 108),Z1782,Z1782⟩,(R u62 (R u54 Z2780 54) 62),Z4223⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4239,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z5369,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1799,(R (R Z7283 u44 44) u108 108),Z1799,Z1799⟩,Z2825⟩,⟨⟨(R Z269 u14 14),Z4438,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1064,(R Z5529 u120 120),Z1064,Z1064⟩,⟨(R u71 Z2019 71),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 Z3247 127)⟩,⟨⟨(R Z461 u14 14),Z4715,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1280 121),(R Z5702 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2237 u108 108),Z3501⟩,⟨⟨(R u78 Z635 78),Z5224,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z6814 u44 44) u108 108),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R u57 Z2518 57),Z3763⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4271,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 (R u84 Z894 84) 114),(R Z5409 u120 120),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1837,(R (R (R Z7464 u44 44) u98 98) u108 108),Z1837,Z1837⟩,(R Z2903 u64 64)⟩,⟨⟨(R u71 Z325 71),Z4515,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1105,(R Z5581 u120 120),Z1105,Z1105⟩,⟨Z2069,(R (R Z7823 u44 44) u108 108),Z2069,Z2069⟩,Z3317⟩,⟨⟨Z490,Z4815,Z490,Z490⟩,⟨(R Z1362 u28 28),(R Z5744 u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u126 Z2377 126),Z3574⟩,⟨⟨(R u78 Z701 78),Z5249,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u127 Z1597 127),(R (R Z6878 u44 44) u108 108),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R (R (R u114 (R Z2611 u98 98) 114) u118 118) u122 122),Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4314,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z941 u20 20),(R Z5451 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1902,(R (R (R Z7593 u28 28) u44 44) u108 108),Z1902,Z1902⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z343 7),(R Z4579 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),Z5613,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u57 Z2102 57),Z3357⟩,⟨⟨Z535,Z4864,Z535,Z535⟩,⟨(R u84 Z1431 84),(R Z5793 u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2412,Z3635⟩,⟨⟨(R u71 Z739 71),Z5280,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1652,(R (R Z7124 u44 44) u108 108),Z1652,Z1652⟩,Z2665,Z3943⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4370,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1015 84),Z5477,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1975 u98 98) u118 118),(R (R (R Z7708 u44 44) u98 98) u108 108),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z4639 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1220 84),Z5659,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R (R Z2183 u98 98) u108 108) u122 122),Z3428⟩,⟨⟨Z593,Z5203,Z593,Z593⟩,⟨Z1487,Z5864,Z1487,Z1487⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3716⟩,⟨⟨(R u78 Z785 78),(R Z5324 u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1703 65),(R (R Z7234 u44 44) u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2735,(R Z4038 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4244 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z5374,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,Z7290,Z1815,Z1815⟩,Z2837⟩,⟨⟨Z289,(R Z4459 u120 120),Z289,Z289⟩,⟨Z1073,(R Z5539 u120 120),Z1073,Z1073⟩,⟨Z2030,(R (R (R Z7763 u28 28) u44 44) u108 108),Z2030,Z2030⟩,(R u127 Z3257 127)⟩,⟨⟨Z470,(R Z4724 u120 120),Z470,Z470⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5714 u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2241,Z3521⟩,⟨⟨(R u78 Z680 78),Z5228,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1558,(R (R Z6835 u44 44) u108 108),Z1558,Z1558⟩,(R Z2530 u50 50),Z3789⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4282,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z902 84),Z5420,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z7484 u44 44) u108 108),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z329 71),Z4539,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1127 u118 118),Z5590,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2078,(R (R Z7844 u44 44) u108 108),Z2078,Z2078⟩,Z3322⟩,⟨⟨Z499,Z4828,Z499,Z499⟩,⟨(R Z1366 u28 28),Z5757,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u126 Z2386 126),Z3593⟩,⟨⟨(R u7 Z707 7),Z5256,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,(R (R Z6913 u44 44) u108 108),Z1614,Z1614⟩,Z2620,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4330,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),Z5457,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1914,(R (R Z7614 u44 44) u108 108),Z1914,Z1914⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z364 71),Z4602,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),Z5621,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2119 121),Z3382⟩,⟨⟨Z545,Z4894,Z545,Z545⟩,⟨(R u84 Z1438 84),Z5807,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2428,Z3649⟩,⟨⟨(R u71 Z746 71),Z5288,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1656,(R (R Z7154 u44 44) u108 108),Z1656,Z1656⟩,Z2674,Z3982⟩⟩,⟨⟨⟨Z189,Z4386,Z189,Z189⟩,⟨(R u84 Z1020 84),Z5490,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1984 7),(R Z7734 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3115⟩,⟨⟨(R u65 Z427 65),Z4658,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z5668,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2188 u98 98) u108 108) u122 122),Z3445⟩,⟨⟨(R Z597 u108 108),Z5208,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1497 u125 125),(R (R Z6727 u44 44) u108 108),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3722⟩,⟨⟨(R u78 Z796 78),Z5342,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1727,(R Z7252 u28 28),Z1727,Z1727⟩,Z2764,Z4197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4254,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z5382,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,(R (R (R Z7373 u44 44) u98 98) u108 108),Z1819,Z1819⟩,(R u127 Z2865 127)⟩,⟨⟨Z296,Z4478,Z296,Z296⟩,⟨Z1077,Z5555,Z1077,Z1077⟩,⟨Z2047,(R (R (R Z7772 u44 44) u98 98) u108 108),Z2047,Z2047⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u78 Z478 78),Z4780,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1336 u122 122),Z5723,(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R (R Z2318 u46 46) u61 61),Z3550⟩,⟨⟨(R u78 Z689 78),Z5237,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1579 u63 63),(R (R (R Z6844 u28 28) u44 44) u108 108),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u121 (R u114 Z2542 114) 121),Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4295,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,Z5434,Z907,Z907⟩,⟨(R Z1869 u108 108),(R Z7522 u28 28),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z333 71),(R Z4544 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R Z5595 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2082 u120 120),Z3335⟩,⟨⟨Z512,(R Z4835 u120 120),Z512,Z512⟩,⟨Z1391,Z5766,Z1391,Z1391⟩,(R u126 (R u78 Z2393 78) 126),Z3611⟩,⟨⟨(R u7 Z716 7),Z5266,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z7023 u44 44) u108 108),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2632,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4350,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1005 84),Z5462,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1923,(R (R Z7644 u28 28) u98 98),Z1923,Z1923⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z369 71),(R Z4610 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1197,Z5630,Z1197,Z1197⟩,(R u121 Z2126 121),Z3388⟩,⟨⟨Z551,(R Z4901 u120 120),Z551,Z551⟩,⟨Z1461,(R Z5814 u120 120),Z1461,Z1461⟩,(R u127 Z2437 127),Z3665⟩,⟨⟨Z764,(R Z5295 u120 120),Z764,Z764⟩,⟨(R u1 Z1669 1),Z7181,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u84 Z2702 84),Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4403,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R Z5500 u120 120),Z1046,Z1046⟩,⟨(R u7 Z1995 7),(R (R Z7741 u28 28) u98 98),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3202 126)⟩,⟨⟨Z436,(R Z4698 u120 120),Z436,Z436⟩,⟨(R u121 Z1265 121),Z5676,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2204,Z3472⟩,⟨⟨Z618,Z5213,Z618,Z618⟩,⟨(R u126 Z1533 126),(R (R Z6760 u44 44) u108 108),(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2495,Z3739⟩,⟨⟨(R u78 Z800 78),Z5347,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1771,(R Z7256 u28 28),Z1771,Z1771⟩,(R (R Z2770 u118 118) u125 125),Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4262,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z881,(R Z5394 u120 120),Z881,Z881⟩,⟨Z1825,(R Z7446 u28 28),Z1825,Z1825⟩,(R Z2874 u120 120)⟩,⟨⟨(R u71 Z320 71),Z4498,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u54 Z1089 54),Z5568,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2057,(R (R (R Z7808 u44 44) u98 98) u108 108),Z2057,Z2057⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z482,Z4790,Z482,Z482⟩,⟨Z1341,Z5734,Z1341,Z1341⟩,(R Z2342 u125 125),Z3568⟩,⟨⟨(R u78 Z693 78),(R Z5244 u120 120),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u127 Z1588 127),(R (R Z6865 u44 44) u108 108),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u121 Z2551 121),Z3839⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4302 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,Z5444,Z932,Z932⟩,⟨Z1894,(R (R Z7557 u44 44) u108 108),Z1894,Z1894⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z339 7),Z4562,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),(R Z5605 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u57 Z2091 57),Z3351⟩,⟨⟨Z522,Z4847,Z522,Z522⟩,⟨Z1423,(R Z5783 u120 120),Z1423,Z1423⟩,Z2403,Z3616⟩,⟨⟨(R u7 Z723 7),Z5273,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1640,(R (R Z7049 u44 44) u108 108),Z1640,Z1640⟩,Z2637,Z3919⟩⟩,⟨⟨⟨Z156,(R Z4358 u120 120),Z156,Z156⟩,⟨(R u84 Z1010 84),(R Z5470 u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1954,(R (R (R Z7663 u44 44) u98 98) u108 108),Z1954,Z1954⟩,(R u121 Z3058 121)⟩,⟨⟨(R u1 Z401 1),Z4630,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1205 u20 20),Z5643,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2145,Z3422⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5198,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1475,(R Z5847 u120 120),Z1475,Z1475⟩,(R u127 Z2444 127),Z3708⟩,⟨⟨Z778,Z5305,Z778,Z778⟩,⟨(R u1 Z1678 1),(R Z7205 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u84 Z2712 84),Z4014⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4412 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1056,Z5514,Z1056,Z1056⟩,⟨(R u71 Z2012 71),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 Z3243 127)⟩,⟨⟨Z450,Z4703,Z450,Z450⟩,⟨(R u121 Z1274 121),Z5685,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2212 u44 44),Z3493⟩,⟨⟨(R u78 Z628 78),(R Z5219 u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u126 Z1541 126),Z6791,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2503 u108 108),Z3758⟩,⟨⟨Z809,Z5358,Z809,Z809⟩,⟨Z1787,(R (R Z7274 u44 44) u108 108),Z1787,Z1787⟩,(R u62 (R u54 Z2781 54) 62),Z4226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4240,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),(R Z5370 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1805,(R (R Z7287 u44 44) u108 108),Z1805,Z1805⟩,Z2826⟩,⟨⟨Z270,Z4442,Z270,Z270⟩,⟨Z1067,Z5533,Z1067,Z1067⟩,⟨(R u71 Z2021 71),(R Z7757 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z462 u14 14),Z4716,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1282,Z5703,Z1282,Z1282⟩,(R Z2238 u108 108),Z3505⟩,⟨⟨Z644,Z5225,Z644,Z644⟩,⟨Z1553,Z6815,Z1553,Z1553⟩,(R u57 Z2521 57),Z3764⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4274,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z897 114),(R Z5412 u120 120),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1839 u44 44),(R (R Z7470 u44 44) u108 108),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z326 71),Z4518,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1107,(R Z5584 u120 120),Z1107,Z1107⟩,⟨Z2071,(R (R Z7827 u44 44) u108 108),Z2071,Z2071⟩,Z3318⟩,⟨⟨Z493,Z4822,Z493,Z493⟩,⟨(R Z1363 u28 28),(R Z5747 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u126 Z2380 126),Z3579⟩,⟨⟨(R u78 Z702 78),Z5250,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u127 Z1598 127),(R (R Z6879 u44 44) u108 108),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R (R (R u114 (R Z2612 u98 98) 114) u118 118) u122 122),Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4315,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z948 84),Z5452,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1903,(R Z7594 u28 28),Z1903,Z1903⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z344 7),Z4582,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),(R Z5614 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2112 121),Z3372⟩,⟨⟨Z541,(R Z4865 u120 120),Z541,Z541⟩,⟨(R u84 Z1434 84),Z5794,(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2414,Z3644⟩,⟨⟨(R u71 Z740 71),Z5281,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1653,(R (R (R Z7133 u28 28) u44 44) u108 108),Z1653,Z1653⟩,Z2666,Z3947⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4371,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1016 84),(R Z5478 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1976 u98 98) u118 118),(R (R Z7714 u44 44) u108 108),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z421 65),Z4642,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1225 84),(R Z5660 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R Z2185 u108 108) u122 122),Z3433⟩,⟨⟨(R Z594 u108 108),Z5204,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1490,(R Z5866 u120 120),Z1490,Z1490⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3718⟩,⟨⟨(R u78 Z788 78),Z5327,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1704 65),(R (R Z7244 u44 44) u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2738,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4245,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z5377,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,Z7292,Z1816,Z1816⟩,Z2838⟩,⟨⟨(R u78 Z290 78),Z4462,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1074,Z5546,Z1074,Z1074⟩,⟨Z2038,(R (R (R Z7764 u28 28) u44 44) u108 108),Z2038,Z2038⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u78 Z472 78),Z4770,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5715,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2295,Z3531⟩,⟨⟨(R u78 Z681 78),Z5231,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1559,(R (R Z6840 u28 28) u98 98),Z1559,Z1559⟩,(R u121 (R u114 Z2535 114) 121),Z3823⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4283,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u114 (R u84 Z903 84) 114),Z5423,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R (R Z1866 u98 98) u108 108),Z7489,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z330 71),Z4540,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1128 u118 118),Z5591,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2079 u120 120),(R (R Z7845 u44 44) u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3325⟩,⟨⟨Z500,Z4829,Z500,Z500⟩,⟨Z1388,(R Z5758 u120 120),Z1388,Z1388⟩,(R u126 Z2388 126),Z3595⟩,⟨⟨(R u7 Z710 7),Z5260,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z6997 u28 28) u44 44) u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2623,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4334,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),Z5459,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1919,(R (R Z7623 u44 44) u108 108),Z1919,Z1919⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z365 71),Z4603,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,(R Z5622 u120 120),Z1182,Z1182⟩,(R u121 Z2121 121),Z3384⟩,⟨⟨Z546,(R Z4895 u120 120),Z546,Z546⟩,⟨(R u84 Z1440 84),(R Z5808 u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u127 Z2430 127),Z3653⟩,⟨⟨(R u71 Z748 71),(R Z5289 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1657,(R (R Z7163 u44 44) u108 108),Z1657,Z1657⟩,Z2683,Z3986⟩⟩,⟨⟨⟨Z194,Z4390,Z194,Z194⟩,⟨(R u84 Z1021 84),(R Z5491 u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1986 7),(R Z7736 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3118 u108 108) u122 122)⟩,⟨⟨(R u65 Z428 65),(R Z4662 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R Z5669 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2189,Z3447⟩,⟨⟨(R Z598 u108 108),Z5210,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1498 u125 125),(R Z6738 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2482,Z3733⟩,⟨⟨(R u78 Z797 78),Z5343,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1735 u50 50),(R (R (R Z7253 u28 28) u44 44) u108 108),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R (R Z2766 u118 118) u125 125),Z4199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4255,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z856 65),Z5386,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,(R (R Z7379 u44 44) u108 108),Z1821,Z1821⟩,(R u127 Z2866 127)⟩,⟨⟨(R u7 Z317 7),Z4482,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u54 Z1080 54),(R Z5556 u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2050,(R (R Z7778 u44 44) u108 108),Z2050,Z2050⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u78 Z479 78),(R Z4781 u120 120),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1337 u122 122),Z5728,(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R (R Z2320 u46 46) u61 61),Z3563⟩,⟨⟨(R u78 Z690 78),Z5238,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1580,(R Z6845 u28 28),Z1580,Z1580⟩,(R u121 Z2544 121),Z3833⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4297,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u114 Z908 114),Z5438,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R (R Z7527 u28 28) u44 44) u108 108),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z335 7),Z4546,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z5596,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2083,Z3337⟩,⟨⟨Z514,Z4841,Z514,Z514⟩,⟨Z1392,Z5770,Z1392,Z1392⟩,(R u126 (R u78 Z2394 78) 126),Z3613⟩,⟨⟨(R u7 Z719 7),Z5268,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1633,(R (R Z7027 u44 44) u108 108),Z1633,Z1633⟩,Z2633,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4351,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),Z5464,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1924,(R Z7645 u28 28),Z1924,Z1924⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u1 Z389 1),(R Z4612 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1198,Z5633,Z1198,Z1198⟩,(R u121 Z2128 121),Z3390⟩,⟨⟨Z557,Z5194,Z557,Z557⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5832 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2438,Z3670⟩,⟨⟨Z768,Z5296,Z768,Z768⟩,⟨(R u1 Z1672 1),(R Z7192 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u114 Z2706 114),Z4002⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4407,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1051,(R Z5503 u120 120),Z1051,Z1051⟩,⟨(R u7 Z1996 7),(R (R Z7743 u28 28) u98 98),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3203 126)⟩,⟨⟨Z440,(R Z4699 u120 120),Z440,Z440⟩,⟨(R u121 Z1268 121),(R Z5677 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2207,Z3488⟩,⟨⟨(R Z620 u14 14),Z5214,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u126 Z1535 126),Z6780,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2500,Z3750⟩,⟨⟨Z802,Z5348,Z802,Z802⟩,⟨Z1773,(R (R Z7261 u44 44) u108 108),Z1773,Z1773⟩,(R Z2771 u125 125),Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4263,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z885 u20 20),Z5399,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1828,(R (R (R Z7449 u28 28) u44 44) u108 108),Z1828,Z1828⟩,(R u54 Z2882 54)⟩,⟨⟨(R u71 Z321 71),(R Z4502 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u54 Z1092 54),(R Z5569 u120 120),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2058,(R (R (R Z7812 u44 44) u98 98) u108 108),Z2058,Z2058⟩,(R u126 Z3302 126)⟩,⟨⟨(R u78 Z483 78),(R Z4796 u120 120),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1352,(R Z5735 u120 120),Z1352,Z1352⟩,(R Z2344 u125 125),Z3569⟩,⟨⟨(R u78 Z695 78),Z5245,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u127 Z1592 127),Z6866,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R (R (R u114 (R Z2607 u98 98) 114) u118 118) u122 122),Z3840⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4303 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,Z5446,Z935,Z935⟩,⟨Z1898,Z7587,Z1898,Z1898⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z340 7),Z4570,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),Z5608,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u57 Z2095 57),Z3352⟩,⟨⟨Z523,Z4855,Z523,Z523⟩,⟨(R u84 Z1425 84),Z5784,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2405,Z3619⟩,⟨⟨(R u7 Z725 7),(R Z5274 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1644,(R Z7072 u28 28),Z1644,Z1644⟩,Z2645,Z3927⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4359 u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1011 84),Z5471,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R Z7689 u28 28) u98 98),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z402 1),Z4631,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1209 84),(R Z5647 u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3424⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5199,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1476,Z5848,Z1476,Z1476⟩,Z2449,Z3710⟩,⟨⟨(R Z779 u14 14),(R Z5307 u120 120),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1698 65),(R (R Z7211 u44 44) u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2719,Z4018⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4414,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1058,Z5516,Z1058,Z1058⟩,⟨(R u71 Z2013 71),(R Z7751 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 Z3244 127)⟩,⟨⟨Z455,(R Z4710 u120 120),Z455,Z455⟩,⟨(R u121 Z1276 121),(R Z5690 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2213 u44 44),Z3495⟩,⟨⟨(R u78 Z629 78),Z5220,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z6796 u28 28),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,Z2504,Z3759⟩,⟨⟨(R u1 Z814 1),Z5359,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z7275,Z1788,Z1788⟩,(R u62 (R u54 Z2786 54) 62),Z4235⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22267 ok22267)
