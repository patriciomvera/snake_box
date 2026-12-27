import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s12109 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 8117504253868195217548) (lf 131950456012912) (lf 1053965466160939104)) (node (lf 2214797335) (lf 15101305037) (lf 8634085118581622439964) (lf 2214797335)) (node (lf 95668787273862) (lf 62129856716849) (lf 1080958476622889004) (lf 95668787273862)) (node (lf 94905178124558541550665770) (lf 3473749) (lf 131949449314358) (lf 94905178124558541550665770))) (node (node (lf 319495) (lf 16174948559) (lf 954862082686615576) (lf 1071944680499691552)) (node (lf 837756402579759250) (lf 9445746397716005191888) (lf 8265060171711282511912) (lf 837756402579759250)) (node (lf 1053944578930204834) (lf 991349) (lf 8634031088580233429044) (lf 1053944578930204834)) (node (lf 105015844126878) (lf 3424613) (lf 8043735291414593568844) (lf 105015844126878))) (node (node (lf 1302673) (lf 120960776315076) (lf 112158239719448) (lf 7969714092754625363980)) (node (lf 10671579287) (lf 62129454243941) (lf 94563771793452) (lf 10671579287)) (node (lf 11879702695) (lf 1958111) (lf 102262634922038) (lf 11879702695)) (node (lf 15369609413) (lf 3539315) (lf 116555078352980) (lf 15369609413))) (node (node (lf 1220629) (lf 15034163412) (lf 128650914381848) (lf 1220629)) (node (lf 11476967587) (lf 15906726061) (lf 8412670155297269645356) (lf 11476967587)) (node (lf 1482916) (lf 3391789) (lf 1008926169741606966) (lf 1482916)) (node (lf 129207314784459) (lf 9060679704) (lf 1080980466855444564) (lf 129207314784459)))) (node (node (node (lf 1335431) (lf 8707854109071898083468) (lf 1053928081825431576) (lf 1080989262948466788)) (node (lf 2214797321) (lf 14832738461) (lf 1026906485001322524) (lf 2214797321)) (node (lf 92919873962120) (lf 1657386792259289136) (lf 981883680853508148) (lf 92919873962120)) (node (lf 12752216218) (lf 3424599) (lf 954865383637680186) (lf 12752216218))) (node (node (lf 11342520453) (lf 132506252353741) (lf 102258474139672) (lf 5903633718300100444168)) (node (lf 10478020867438799912972) (lf 6913040483) (lf 8265123222106065813544) (lf 10478020867438799912972)) (node (lf 33538124898341) (lf 1693419988130267224) (lf 8634058110177997701172) (lf 33538124898341)) (node (lf 13624713411) (lf 3391851) (lf 954875279242330188) (lf 13624713411))) (node (node (lf 1695903) (lf 1777753) (lf 116555078336536) (lf 7453367393773962166294)) (node (lf 1318945) (lf 66528037642281) (lf 94566053494828) (lf 1318945)) (node (lf 12819226791) (lf 2105585) (lf 1080976068271767606) (lf 12819226791)) (node (lf 113263053914246) (lf 3473785) (lf 8412697198885266473044) (lf 113263053914246))) (node (node (lf 117108525670547) (lf 12765696388194831515674) (lf 7527046286976412385308) (lf 117108525670547)) (node (lf 55528894341157) (lf 15906676941) (lf 954857687056285740) (lf 55528894341157)) (node (lf 3691307031) (lf 3424565) (lf 119854821228598) (lf 3691307031)) (node (lf 1053955576194228418) (lf 94567060668460) (lf 125352379449430) (lf 1053955576194228418)))) (node (node (node (lf 873787397950718084) (lf 16040714443) (lf 92367030124568) (lf 720652914447876108)) (node (lf 50031738724379) (lf 123710025195727) (lf 1080949680529866780) (lf 50031738724379)) (node (lf 58827831877675) (lf 9445818464107209818288) (lf 1053941275965177908) (lf 58827831877675)) (node (lf 499765) (lf 3440987) (lf 1008908579166224442) (lf 499765))) (node (node (lf 112710479126669) (lf 8855446076609906966672) (lf 119852807667736) (lf 720650714149552136)) (node (lf 990879889489084564) (lf 13134604255219359170628) (lf 7527082324569524437036) (lf 990879889489084564)) (node (lf 11068316684945203691532) (lf 1007677) (lf 98964100399156) (lf 11068316684945203691532)) (node (lf 55531042021443) (lf 3285391) (lf 1026932872072429644) (lf 55531042021443))) (node (node (lf 10805715085) (lf 66526963769431) (lf 8053768216) (lf 972867686445547556)) (node (lf 123705863938193) (lf 13355992207350703931434) (lf 8412553061706957799468) (lf 123705863938193)) (node (lf 97318390276241) (lf 3482023) (lf 1008922871206674486) (lf 97318390276241)) (node (lf 114362498449544) (lf 3391869) (lf 1008922871609426004) (lf 114362498449544))) (node (node (lf 117110136283269) (lf 122060556427418) (lf 774704905868115996) (lf 117110136283269)) (node (lf 125906229436579) (lf 62129856929895) (lf 8265123224305089069100) (lf 125906229436579)) (node (lf 991287) (lf 3522875) (lf 125351171489846) (lf 991287)) (node (lf 44535388921925) (lf 123154362794038) (lf 8634085152666482901082) (lf 44535388921925)))) (node (node (node (lf 11074117765) (lf 62128917192781) (lf 1008900880973791256) (lf 747685507328426016)) (node (lf 120409073885339) (lf 1008928926708908190) (lf 8264916056523206393896) (lf 120409073885339)) (node (lf 129205167055019) (lf 1007699) (lf 918833288083767348) (lf 129205167055019)) (node (lf 1564735) (lf 3440993) (lf 1080966172667330618) (lf 1564735))) (node (node (lf 918820095555379332) (lf 12544308436063486623812) (lf 128649974431768) (lf 7231799293808627335180)) (node (lf 10805829787) (lf 15839568068) (lf 8633886968994110799916) (lf 10805829787)) (node (lf 1062944631225090188) (lf 1941725) (lf 954865381221548086) (lf 1062944631225090188)) (node (lf 14295802051) (lf 3539313) (lf 112158239932492) (lf 14295802051))) (node (node (lf 3422724115) (lf 53332287332377) (lf 1053965465221333016) (lf 3422724115)) (node (lf 123156108116112) (lf 130857655943338) (lf 918828890037256236) (lf 123156108116112)) (node (lf 3959873587) (lf 3490077) (lf 116556286296118) (lf 3959873587)) (node (lf 58829979623499) (lf 3506557) (lf 1026937271326900308) (lf 58829979623499))) (node (node (lf 47832447000599) (lf 14832853205) (lf 85769960734748) (lf 47832447000599)) (node (lf 125906229502117) (lf 16175194287) (lf 1008900882584829996) (lf 125906229502117)) (node (lf 335897) (lf 3490125) (lf 131948912361526) (lf 335897)) (node (lf 1495239061920104516) (lf 119855828107354) (lf 1053962167626055770) (lf 1495239061920104516))))) (node (node (node (node (lf 1204357) (lf 8707800064226900869260) (lf 85765531074584) (lf 1080987063925211232)) (node (lf 1677910025) (lf 15101304989) (lf 1008892086491807772) (lf 1677910025)) (node (lf 95668720124038) (lf 1657386792662138960) (lf 918833285130797108) (lf 95668720124038)) (node (lf 94905178124558541550665754) (lf 3490133) (lf 918836586618650682) (lf 94905178124558541550665754))) (node (node (lf 1237127) (lf 15101206733) (lf 98961818288152) (lf 7231754255613330292744)) (node (lf 981871590655615122) (lf 9445746397716005191840) (lf 918826691014000680) (lf 981871590655615122)) (node (lf 1417261) (lf 958565) (lf 954862085102796852) (lf 1417261)) (node (lf 516145) (lf 3457381) (lf 8265096220299510841420) (lf 516145))) (node (node (lf 1433745) (lf 120960776315028) (lf 116554004594712) (lf 7969714098252183502870)) (node (lf 12819095707) (lf 66527500755045) (lf 981879282806997036) (lf 12819095707)) (node (lf 11745452199) (lf 1958079) (lf 112155958018102) (lf 11745452199)) (node (lf 13758931077) (lf 3408249) (lf 1080980466318360660) (lf 13758931077))) (node (node (lf 46731190542357) (lf 1794139) (lf 131949449314328) (lf 46731190542357)) (node (lf 11476983971) (lf 16175177957) (lf 954857685848326188) (lf 11476983971)) (node (lf 1482900) (lf 3457325) (lf 1026940568519524406) (lf 1482900)) (node (lf 120410416439491) (lf 810742494416699399) (lf 119854821228630) (lf 120410416439491)))) (node (node (node (lf 1335443) (lf 14027448523) (lf 85769960259608) (lf 128650914381926)) (node (lf 5972959257) (lf 8265136760400524181660) (lf 1080949679992913948) (lf 5972959257)) (node (lf 96768366002312) (lf 1153054011731837136) (lf 1008905279020384308) (lf 96768366002312)) (node (lf 12550750362) (lf 3490135) (lf 1008908577555529786) (lf 12550750362))) (node (node (lf 11342585993) (lf 123709085556881) (lf 112155286749208) (lf 7969669054559328321544)) (node (lf 88521223397525) (lf 7181475939) (lf 8634058103580927934504) (lf 88521223397525)) (node (lf 24741897609229) (lf 1007723) (lf 981883682867068980) (lf 24741897609229)) (node (lf 13624729795) (lf 3441003) (lf 112158239801420) (lf 13624729795))) (node (node (lf 1695919) (lf 53332287348821) (lf 116556286296088) (lf 7674728322658879438870)) (node (lf 2214830105) (lf 61030076604459) (lf 7527109346167288709164) (lf 2214830105)) (node (lf 7583703085) (lf 2105569) (lf 112158239719478) (lf 7583703085)) (node (lf 14564335815) (lf 3506553) (lf 981901273845153876) (lf 14564335815))) (node (node (lf 117110136283283) (lf 122610379350171) (lf 7822194192156302082076) (lf 117110136283283)) (node (lf 88253503491431971867082756) (lf 15906480301) (lf 981879282807259180) (lf 88253503491431971867082756)) (node (lf 450613) (lf 3359035) (lf 1026943867054456886) (lf 450613)) (node (lf 1053962173398221003) (lf 98965106638900) (lf 8053899350) (lf 1053962173398221003)))) (node (node (node (lf 9463472261) (lf 16040714439) (lf 94561624227864) (lf 720658411603361814)) (node (lf 102815008792731) (lf 15101321435) (lf 7527046293573482151976) (lf 102815008792731)) (node (lf 129204227498147) (lf 1153054011731607728) (lf 1080962874132054068) (lf 129204227498147)) (node (lf 499757) (lf 3473755) (lf 1026922976467779642) (lf 499757))) (node (node (lf 112711552868493) (lf 5839167571) (lf 123151745204248) (lf 7453367386077380771848)) (node (lf 990879889489084556) (lf 13134604255219359170596) (lf 7822230229749414133804) (lf 990879889489084556)) (node (lf 11068316686594672459788) (lf 208915397509180) (lf 1053941276905127988) (lf 11068316686594672459788)) (node (lf 55531042086981) (lf 3408241) (lf 8855464088253328293964) (lf 55531042086981))) (node (node (lf 11879456909) (lf 53332287348761) (lf 119854821228568) (lf 972868785957175334)) (node (lf 88521290514576) (lf 130857723322570) (lf 8855274919476792344620) (lf 88521290514576)) (node (lf 132503030833321) (lf 3514795) (lf 1026937269984591926) (lf 132503030833321)) (node (lf 118761216065672) (lf 3416479) (lf 8634085149367948017748) (lf 118761216065672))) (node (node (lf 954848892909928580) (lf 999920078253801626) (lf 85769960472604) (lf 954848892909928580)) (node (lf 99517413531813) (lf 16175194347) (lf 8412697176895033917484) (lf 99517413531813)) (node (lf 8120623129) (lf 3408193) (lf 1053967664244621366) (lf 8120623129)) (node (lf 44535388921869) (lf 9060679734) (lf 1008926171352268890) (lf 44535388921869)))) (node (node (node (lf 13221601413) (lf 14027448525) (lf 1080958476085461016) (lf 792721503602212896)) (node (lf 120407194820755) (lf 1585320401457315920) (lf 8633850937998068514856) (lf 120407194820755)) (node (lf 129205167022243) (lf 811091) (lf 954862082821095476) (lf 129205167022243)) (node (lf 4228341815) (lf 3490145) (lf 102262635282490) (lf 4228341815))) (node (node (lf 918828891648401540) (lf 12544308436063486623764) (lf 131948911968280) (lf 7453160222693544607756)) (node (lf 10805829783) (lf 15839568036) (lf 810742498980167724) (lf 10805829783)) (node (lf 1062946280693858444) (lf 17181802716) (lf 981886979388424246) (lf 1062946280693858444)) (node (lf 117111747289283) (lf 3359091) (lf 1053954471044661324) (lf 117111747289283))) (node (node (lf 10134659219) (lf 66526426865689) (lf 123153356161048) (lf 10134659219)) (node (lf 2617548835) (lf 16175177963) (lf 954857684774584364) (lf 2617548835)) (node (lf 92484965266054652776169490) (lf 3522845) (lf 123151745466422) (lf 92484965266054652776169490)) (node (lf 120410416455883) (lf 3539325) (lf 1053958868151615572) (lf 120410416455883))) (node (node (lf 86871553228934) (lf 14832853197) (lf 981870488727535644) (lf 86871553228934)) (node (lf 125906229436549) (lf 1080995317913600174) (lf 1026915281094344748) (lf 125906229436549)) (node (lf 991273) (lf 3375445) (lf 8053899318) (lf 991273)) (node (lf 1495237412451287052) (lf 123154362990688) (lf 1080983765390327898) (lf 1495237412451287052))))) (node (node (node (node (lf 1335429) (lf 8707854109071898132620) (lf 1026906483658555416) (lf 125352379465828)) (node (lf 5972893719) (lf 14832804045) (lf 1026906483793362972) (lf 5972893719)) (node (lf 1384489) (lf 1657386792662138928) (lf 954862082686631988) (lf 1384489)) (node (lf 105015911211163) (lf 3539285) (lf 954865381355978810) (lf 105015911211163))) (node (node (lf 1368199) (lf 16174948557) (lf 1008905279020367896) (lf 7453115184498247565320)) (node (lf 981886983818403986) (lf 9445746397716005126304) (lf 954855486825070632) (lf 981886983818403986)) (node (lf 26941055131685) (lf 958549) (lf 1008905279020646452) (lf 26941055131685)) (node (lf 1441185969645944864) (lf 3506533) (lf 8634031101774372962380) (lf 1441185969645944864))) (node (node (lf 1695889) (lf 120960574849172) (lf 981901273039798296) (lf 720658410730946582)) (node (lf 14966579355) (lf 66528037642343) (lf 1026915279751790636) (lf 14966579355)) (node (lf 12819226795) (lf 1827007) (lf 981896874993221686) (lf 12819226795)) (node (lf 15369674949) (lf 3424633) (lf 116556286312532) (lf 15369674949))) (node (node (lf 46732801155093) (lf 12765696389844703002698) (lf 774704901438930972) (lf 46732801155093)) (node (lf 93469629776035) (lf 16175177933) (lf 8634031084182186917932) (lf 93469629776035)) (node (lf 12148048020) (lf 3522861) (lf 1053962166686400566) (lf 12148048020)) (node (lf 129207314768067) (lf 810742494416699403) (lf 1080987063388209238) (lf 129207314768067)))) (node (node (node (lf 1597587) (lf 13893198023) (lf 92362600939544) (lf 1080992561483350122)) (node (lf 5972893705) (lf 1826911) (lf 85769960865820) (lf 5972893705)) (node (lf 96768365985928) (lf 1153054011731837104) (lf 1026919677798301748) (lf 96768365985928)) (node (lf 499771) (lf 3359067) (lf 102262635151418) (lf 499771))) (node (node (lf 1155085) (lf 16175079633) (lf 116553870131224) (lf 675614717875765256)) (node (lf 88521223397517) (lf 7181492323) (lf 1080956277599633448) (lf 88521223397517)) (node (lf 33538393350181) (lf 1007707) (lf 1008905280631341108) (lf 33538393350181)) (node (lf 111063963566275) (lf 3457387) (lf 981896877006602316) (lf 111063963566275))) (node (node (lf 927837191354318982) (lf 66526426882133) (lf 123151745466392) (lf 7674755344256643710998)) (node (lf 6509830173) (lf 13355992209000575549514) (lf 7822257251347178405932) (lf 6509830173)) (node (lf 97318524526761) (lf 17248952545) (lf 116554004594742) (lf 97318524526761)) (node (lf 14564335753) (lf 3219847) (lf 8634058127770183745620) (lf 14564335753))) (node (node (lf 99516339626117) (lf 122610245001371) (lf 8412490002516081475612) (lf 99516339626117)) (node (lf 88255274414894044227608610) (lf 8855504637150434525356) (lf 1008900880974135340) (lf 88255274414894044227608610)) (node (lf 450601) (lf 3440955) (lf 123152148201526) (lf 450601)) (node (lf 1053962173398212802) (lf 116557292929078) (lf 128650914381910) (lf 1053962173398212802)))) (node (node (node (lf 10000343173) (lf 8781650092566125297862) (lf 954857684640038936) (lf 720658412006014998)) (node (lf 102814874558611) (lf 15101321423) (lf 7822194198753371848744) (lf 102814874558611)) (node (lf 129205167038635) (lf 1153054011597390000) (lf 98964100005940) (lf 129205167038635)) (node (lf 499741) (lf 3490139) (lf 8855464078357723643962) (lf 499741))) (node (node (lf 112711552966797) (lf 6107603027) (lf 125351036895256) (lf 7674728314962298044424)) (node (lf 990878240020267148) (lf 13134604253569890156580) (lf 810742496698466348) (lf 990878240020267148)) (node (lf 97318390243469) (lf 2105581) (lf 1080962874669400116) (lf 97318390243469)) (node (lf 55531042021381) (lf 3457393) (lf 1026932873280389196) (lf 55531042021381))) (node (node (lf 14026940557) (lf 66526426882073) (lf 1026943867054456856) (lf 972874283515314224)) (node (lf 123156108132508) (lf 130857723322538) (lf 837764096744439852) (lf 123156108132508)) (node (lf 132503030800529) (lf 3375389) (lf 116555078336566) (lf 132503030800529)) (node (lf 118761216049288) (lf 3441021) (lf 8855446078252865290324) (lf 118761216049288))) (node (node (lf 954862087049461892) (lf 120960977551514) (lf 837755300651417628) (lf 954862087049461892)) (node (lf 99517145063557) (lf 132507192090799) (lf 981879284820557868) (lf 99517145063557)) (node (lf 434201) (lf 3522881) (lf 1080989262411497526) (lf 434201)) (node (lf 42336231399437) (lf 116557293224020) (lf 1026940569861783642) (lf 42336231399437)))) (node (node (node (lf 11074183301) (lf 123709085573325) (lf 94566053412888) (lf 936836691678330912)) (node (lf 120409073901723) (lf 1585320401457315872) (lf 92367030239272) (lf 120409073901723)) (node (lf 837765199746654370) (lf 679987) (lf 8265096207105371308084) (lf 837765199746654370)) (node (lf 12819325103) (lf 3514795) (lf 1053944575440011322) (lf 12819325103))) (node (node (lf 918828892453732493) (lf 12544308434414017740820) (lf 8053506072) (lf 7674521151578461880332)) (node (lf 12819112095) (lf 15369535652) (lf 918828887084285996) (lf 12819112095)) (node (lf 3288719399) (lf 2105535) (lf 1008908577555300406) (lf 3288719399)) (node (lf 125907840311491) (lf 3391859) (lf 1080976068808933452) (lf 125907840311491))) (node (node (lf 10403094675) (lf 66526963769369) (lf 125352379449368) (lf 10403094675)) (node (lf 3422855203) (lf 15906726117) (lf 8043735273822407524396) (lf 3422855203)) (node (lf 1482805) (lf 3195173) (lf 128649974693942) (lf 1482805)) (node (lf 120410282221763) (lf 3383707) (lf 116556286443604) (lf 120410282221763))) (node (node (lf 86871553228934) (lf 14832853149) (lf 8412724189696705167388) (lf 86871553228934)) (node (lf 8412526040113556504708) (lf 1974385) (lf 94566053888044) (lf 8412526040113556504708)) (node (lf 991257) (lf 3391829) (lf 1080992560946430006) (lf 991257)) (node (lf 114912724082885) (lf 9060679782) (lf 1026943868396666976) (lf 114912724082885))))) (node (node (node (node (lf 1597573) (lf 8707854107422429315212) (lf 85768752300056) (lf 1053967665184194660)) (node (lf 2214797333) (lf 14832803997) (lf 8855464061865049227292) (lf 2214797333)) (node (lf 97318121808009) (lf 1657386792661942320) (lf 98961818304564) (lf 97318121808009)) (node (lf 12752216234) (lf 3359063) (lf 8265096210403906191418) (lf 12752216234))) (node (node (lf 1630343) (lf 14027432081) (lf 98964099989528) (lf 7674476113383164837896)) (node (lf 10478020867438799962132) (lf 9445746396616225063072) (lf 954855488033030184) (lf 10478020867438799962132)) (node (lf 33538393350187) (lf 958517) (lf 98964100268084) (lf 33538393350187)) (node (lf 13356277955) (lf 3359083) (lf 8855392030659290234956) (lf 13356277955))) (node (node (lf 1433759) (lf 12617996333166656897046) (lf 1008922871206674456) (lf 7969759134248457289750)) (node (lf 12819095703) (lf 66528037642341) (lf 1053936877918666796) (lf 12819095703)) (node (lf 16040452267) (lf 140753462083774) (lf 112157031759926) (lf 16040452267)) (node (lf 13893165251) (lf 3449251) (lf 8265123246295321624660) (lf 13893165251))) (node (node (lf 99516339626131) (lf 12765696389844703002650) (lf 6862963500321660567580) (lf 99516339626131)) (node (lf 1351717) (lf 16175177901) (lf 8855392013067104190508) (lf 1351717)) (node (lf 4228309043) (lf 3277107) (lf 1080983764853276726) (lf 4228309043)) (node (lf 981897982156300482) (lf 94567060127788) (lf 123153356161110) (lf 981897982156300482)))) (node (node (node (lf 1597603) (lf 14966972619) (lf 981877083783626776) (lf 720652914045222924)) (node (lf 1269787) (lf 53332690034775) (lf 1053928082765594652) (lf 1269787)) (node (lf 1400875) (lf 1085498367919390896) (lf 98962892046388) (lf 1400875)) (node (lf 4094124061) (lf 3391835) (lf 981886981401952314) (lf 4094124061))) (node (node (lf 42334217805837) (lf 16174948497) (lf 5771804696) (lf 7969714090555602108424)) (node (lf 121506572230805) (lf 1876069) (lf 810742494550982700) (lf 121506572230805)) (node (lf 11068316686594672508964) (lf 1007675) (lf 1026919679140855860) (lf 11068316686594672508964)) (node (lf 1613893) (lf 3506539) (lf 1008918474770874444) (lf 1613893))) (node (node (lf 9731940489) (lf 48934106603545) (lf 6845808664) (lf 7969786161343779700768)) (node (lf 6509830169) (lf 13355992209000575549482) (lf 8264979109117012951084) (lf 6509830169)) (node (lf 132503030849705) (lf 3260675) (lf 981901273039798326) (lf 132503030849705)) (node (lf 118761216065732) (lf 3375485) (lf 981901275053113428) (lf 118761216065732))) (node (node (lf 117110136348821) (lf 122060556427466) (lf 8855211860285916020764) (lf 117110136348821)) (node (lf 99517145063587) (lf 1957999) (lf 94566053756972) (lf 99517145063587)) (node (lf 450585) (lf 3473723) (lf 123153356161078) (lf 450585)) (node (lf 1679437) (lf 119855827861558) (lf 131949449314390) (lf 1679437)))) (node (node (node (lf 10000375941) (lf 1712209) (lf 94563771711512) (lf 972859991139221526)) (node (lf 120407060603027) (lf 14967070927) (lf 8043555127638289121320) (lf 120407060603027)) (node (lf 102816082649251) (lf 1007715) (lf 7822338320538517733428) (lf 102816082649251)) (node (lf 4094009373) (lf 3408225) (lf 1026922977675739194) (lf 4094009373))) (node (node (lf 774704907479523460) (lf 6107619411) (lf 6845546520) (lf 7674755336560062316552)) (node (lf 990879889489035404) (lf 13134604255219358924836) (lf 8043591158634331406380) (lf 990879889489035404)) (node (lf 1062946280693907620) (lf 2105565) (lf 918836583665713206) (lf 1062946280693907620)) (node (lf 13758931139) (lf 3482023) (lf 1080976068271980620) (lf 13758931139))) (node (node (lf 14027071633) (lf 66526963769429) (lf 123152148201496) (lf 14027071633)) (node (lf 123156108132496) (lf 129758144315562) (lf 8265060173910305767468) (lf 123156108132496)) (node (lf 3691421747) (lf 3440925) (lf 1053958868151468086) (lf 3691421747)) (node (lf 1663051) (lf 3473789) (lf 1008922872817385556) (lf 1663051))) (node (node (lf 954862087519248516) (lf 15101305051) (lf 918820093944234012) (lf 954862087519248516)) (node (lf 125906229469349) (lf 16175194319) (lf 8634085127377715462188) (lf 125906229469349)) (node (lf 991285) (lf 3547567) (lf 125352379449398) (lf 991285)) (node (lf 44535388872717) (lf 9060679766) (lf 119854821326938) (lf 44535388872717)))) (node (node (node (lf 13221666949) (lf 132505178595533) (lf 98959670804504) (lf 972865488697360416)) (node (lf 120409073868947) (lf 1585320401054597152) (lf 7822338313941447966760) (lf 120409073868947)) (node (lf 1053937981860438178) (lf 13651140117477859147826) (lf 954862083894837300) (lf 1053937981860438178)) (node (lf 12819325087) (lf 3391845) (lf 1080966173204283450) (lf 12819325087))) (node (node (lf 918828892453707908) (lf 12544308436063486509076) (lf 102262634922008) (lf 6272613637970259607564)) (node (lf 14966595743) (lf 129757741613220) (lf 954857684640120876) (lf 14966595743)) (node (lf 11879702699) (lf 17248805055) (lf 1026922976333217846) (lf 11879702699)) (node (lf 14295867589) (lf 3424627) (lf 1008922871206690900) (lf 14295867589))) (node (node (lf 10403111059) (lf 15101272277) (lf 8053899288) (lf 10403111059)) (node (lf 11208532131) (lf 15906726093) (lf 8265096202707324796972) (lf 11208532131)) (node (lf 93091568025196665124454420) (lf 3211559) (lf 8053768246) (lf 93091568025196665124454420)) (node (lf 129206375243971) (lf 9060139032) (lf 1053958869091172436) (lf 129206375243971))) (node (node (lf 10134634630) (lf 15101305045) (lf 1008892085283848220) (lf 10134634630)) (node (lf 88858040197222780681601030) (lf 62129856913457) (lf 1053936878858616876) (lf 88858040197222780681601030)) (node (lf 1531963) (lf 3424597) (lf 128650914381878) (lf 1531963)) (node (lf 8707854109071898132676) (lf 128651921129578) (lf 123153356210272) (lf 8707854109071898132676))))))
set_option maxRecDepth 524288 in
private def p12109 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1c7e0bb85048e3b0b0c194471b84160a8238cc383047d1c5e0bb85108e2b05ac2a5450382e2140a01cc10d007204ea389c09f04e11a6634c823e8e2308cc341431383660c4a387c16b0ab11c360b585688e170cac15582b381b20aca37fc0cd019611521ecc6c107b21bfa384c377073515960b885648813033420443cf879e0a8a343c38f0d0d0e76119839c8a0b05c428247078a561c160b8850880eb01d405a4703847a1c061c183a48dff0b1419446fd85e21772335c6590cd61a8a37dc16b0b01147e178851e8a1f05c4287450b82e2142a289c1710a251be614786be8def0b1c18246f58d0202a2346c2ad0d191bce11a83d50cd608e2378c16b0aed1bbe0bb86ed82d615fa375c1710a191ba619083250a451b9e05c804c8dcb05dc2eb46e382ee1b860b5856e8d1b0cac34646df819a03021d5c3ab05650fde12b824b07ed1b761e183288db7051c187451182e2144236cc2510885107e2138171083d1b5e19582ab0d191b5612b824b0a4d069e07a81a681fb016c07e466d831e19b2168c27b05a119de1a68676862b0b9418a46d384f21a12368c2c10d491b3636686d1007507ae0f581e9001e1a1409046d1800a001c08f804b03d1061619c8335068e061413846cf8132062a366c043008a047c00781e8828b047c0a281888d43097c35046cb85ba0aea2c9c2c7058a164a34fc1b30735090e13f82428b7317740d985b88073013c01c4143818a1a7a071c0e302851b2616f81df05a5189e141834d0c4d037e06f80248d8f093c12982550bad18de0c88157077502de14480b6853f08d411c40c181820a7a0c0c1110301189e173833a83eb18dc0fa86268c530b8c15c4313846608e2042c0850c5103e607c8160861f0c3c19a8312887705f421d4393875a0e4a21bc437058610d2325c02f032e192a362c2ab05611b0e14182a485a3078410341f985a207e2360c2f1055a0ad2325c0a906ae08f200dc01b007d18f61548323077518e6325863d03e218e2325c1f303ea192a35fc0c105391af61c182388d7706bc15e46b980c202d235bc2ab05651ad611a823a8d6708cc127823a8d630aac08881d9059d1abe146826686df0eb41b7435386a608ea341c68302b51ab634c82388d570c8419483c30d530e7c1b3831705651a9e070811c87370aac07f40c187360f0203ec1450099017e060805f00f91a9615482b28d4708cc125823a8d4309fc120469f80ba028234ec2db06750eae1bb83aa8d370c7c1a883088d330e0c1e0469784f2090a34ac0e702c91a4e14281bf04891a461be839f05620c6c11c468f81ee059233cc34d0cf11a3618f83ad059d0db61bf836c8d1709ec0f0826e8d1309f43424687872e0a6a342c09904e11a0e1bf823a8d030d6c199466585f2013232bc0f702c10d561b5835488df199419443dd81c2047a1edc06f02c90f661e283aa87af0aac16743d5846a09a21e9c27b04e900e6009803887a30bac10343cf80ba02e405580a0843f087c18543cd85be0b5a1e3c285067501de0b08076877f0d2419d41a780ce03bc00840c7834e009a03dc0c700f50c561128314876f0b7c19d40fd8016058c07e42d186f20f02167c32b05a10b3619582ce856b0cac16640ff86460ad2010c02101fd07e610c81f882bf0c9c0af423f864a08fa11ec325047908ee192823a84d30cb41344267865a099a0c1c32f030508e619282388763065423743a18326195a15bc323056d0ac619182b085670c8c159439d878e0efa1c4c3c707110dde1e383a086cf0f4c1b3436187a60d821bac37706e90dc61bb837086cb0ddc1b2435b86ee0d6a1cdc39d07350e561ce839487170e741c54383873a0e0a1bcc39d06f10d661ce8358875b0edc1d643a3876e0e8a1d3c3dd074d040e1d8810286bb0f341ae433387b60cca1e0c3d906650d9e1e88332869f0f3c199431f87ae0cca0adc3d5066504d61e0831e82070d9c0ad4001869e0002080c32d02690096012810280ff00940804023804601fa03ec02300f9196e012865a8cff0a041b1c34b067501ee011807a83930edc1b14027804e072233ec2f306920d1a33dc22503fd19e611682a68cef08b418a405580aa00f233ac055006d19ce00c803e844f089c0264671803600da337c1a903d90ef61e983bd063d04d611b828f04cd014e02981350cdd199619983c307a60f421a9c35307050e3e1e9838e878b0f1c1e2437d87a60df21dac04f07690dae1ee836a87770c7c1998665077519be00c8036876b004c01b407b80b601ea1d4c3d307510d461a883b4892b05ec24a43cb837e0a14120435386a60f2a336c091014d0efe1df831e86af0d5c1bfc3c706fd19ae1bd838d87ba0e321c3c3dd070d0da61e38368848f094c03c82468287050c08f45b785be09ec0f081fe8b6706240c580e1028a047a2d8c5b10b660b0416385b88b6716f416185b68b6316d42d982c50b61079e19182b701b30ccc1d083c707a9035602d80728083036402080d481f7082c0f340f181f603c4008466985120cea132c32d03b20994333c333071a19961ee83ce8cc70f0c1cfc3d3073d19861998363076e0f5a32fc2810675197619681d904d1179632e85d5049a179232ec25104ae170a273c19309cd11be0c9846e83030cbc0ac819b031a060232dc0e30286040a32cc32d051e08dc1324657829604ba194c3210651) (ReplayFast.packedGroup 6 0xa62113c19309e5086e10d822685770f541c982b4853f1b940ad421181ce05820fcc28f03261afa0dec1d903660a7c3798381011e0eb41eb818a822f06cc08b406582ae08dc1dd4019803201940afc09904cd03c6195821080cb07e40de806502be0aec1fa80f0857703c40b883ec83f306f403281f901e20fe40b883ee83f307e415d83fb02e20fc215dc1bd01e201920fcc1f9037a019407883e902e20f9a15cc235072204020fcc1bd00ca03c41fb819305d21c940d782b8837b00640de83bf05761a320dec019057a12c40fc815f037a109c2f841bd857a12c40fc832102be06f426f85c70b4617540c981d9069e0e9c36085d0837b0af40fc81bd02f6195c25441bd857a07e40de817b0cae12820dec65703f20af40de84b106420a6e0c9834f071a0a6c25a42bd83f20c840af82bd05920da427281930b490da61b4817b0cae12aa1b4c36902f6195c24d4369846a0cb412b837e859305c42be42bd83f20c840af832b088a0da415e84dd0b42086418382f10b950af615e81710a890af632b82bd02f6125a15ec21902960c8415e81930d360b242074369888a07e40af8369084a05ec32b849e884b057c32b849502960864195832103260c1c34d82f1059212921b4c44503f210941b4817b0cae124a1b4c1d904ae08641b4817d082d11160fc844502e2159a222c32b03f20c840af84450b4e139c0ec834f071a19642e1444583f2109420dc17d083510960fc8257046a0cac1bfc321072d07e60fc815f096213e42eb832503260d3c1c6829b084907e60fc85f9065607e40af85ad09ea173c2fd8219057a114a0fcc1f9065a057c30685df09fe16ec10c8461057b0c941bf41f983f2057c22581f902be195c0bc84a683f3111420e8445057a07e422044998332043c0c341f983b20c94196819303f20d3c0d7838d0a4a12d2222c2bd04b2111426c81d904320da4277444584b205e422284a3032603dc35d8724888b0964192832d071d0af60af85e10a02118c0c9817904b21c9425681af0579109e2e984f7046a064c190815b030a096c22c43d98326056a1c8c18507210e5e0c98326871f0864388437f84b21c42183c14b060e0ecc0c98366857b03dc15e42bb815e058a0dec17b093103c61748445012a0ae415d81bd01e10c9e0ad818586fe061214dc08f04cd06160c2823a84cf16cc0b04239871a099a0c2c06102c502ce11b828f048d01460a583048033057c1c7806507b20c9c37480190a32148c29684bb0a6614d410c832b0daa064c059401982be019404c838f07b20c9c374827d0a1e141412b8185051a144419585130a060864059829b084e0e5c119837d047608e403081af00a202d400c82bc830b026413e8273030a1112287c50b064f0e3c032815f07b205dc0c886e3064e1c3c37d871504321bbc19586b901670d9c1cb809904fa030414d80c9051a02cc0c586cd04e50f6604c868c85c70184058406580ca1c1c0af806505c6148c1c785190a5a1ba411a85330976064c132828f0a4d0b8e1c7806502be1ba4285852902be144428b850303b20b8c12b851307b2143a171c25705c60e441bf829f035e18a2171c2e307aa023c22245178a2e12cc0ec819307820e5432c851a8d1b0b8c222406582ee1c340c8868d00ca1b8435cc2590d7101963468235064e1d1c1e083830476019435cc16b08791a360af870e8b9b1c9c34644b9846a099a212c5af084a17cc32e860080a302c405a8051007512d611a865c89630cb419585f0888b16cc15d4443865a0cac2e644258be608d42eb441f82ea107a1c7c1c10d71045e11986ac81cb002407281170099071622181010889057e0e28753050e0e3c3698099052e09d40af873903d10e3e35c8287077e05d4212872d0e860a1c1df81750a260e3c162850e871f14a4194846f078612e41c78427096a19640ec8193096112d60c984b6884f064c25a4425884a14b42938253084d1d0e299852b0a6a14643a185268eaf0ab417882cc8a530cb419585288eab109c0b785148ea701bc0b144b9832612e2292c2bd011e16ca212c423084a0954292442384ba094421147518e92062405e80b08e9f107412984ee8e9b114c12985e28e9702540a2417582ee05ac0ba843c8e9302c405a805101ad1d0e10c87428e8f0cb419585f88e8b15a42af854b0afe0a3c132474383b20da23a0c13f023d057e04c815f067e062239fc34f071a197235cc2e905710efe17183be8d0f06a40f44369851e1a1c32c415f85d219a2098c32702b60c7c1b481c902be04c401686b88e7b03240584725865a1c922edc209076a07422d2c4e50b9a16942ed832d02960864162869a8e77091c2134739801e051239bc2e7077d1c460c98710828b05140c547358cc60ca2237c32108dd1cce0b584c88a4305dc29046bd846e136a1d2c6c50d7a0e92398c2350466178a397c283077d1cb6285852c8e5706cc3564729811e1c9e087818a8e4b08d435646cf83661a42108c193078102a601780a883d705c425f418586721b3c0f5821103090f5e08783d68e331c641d24711819e03022adc3250e22156a36bc04701a51ab619286ac80eb00c403a437982aa053c02641fb844a0c2a095c1b3064a0f040ad86d706f20ddc0fd812b0d3d12be0b884ae8e4708b418546e586ee1a7a330c02f0cc204c228ec6e50a391c8638f870f0a45)) (q (ReplayFast.packedGroup 6 0x177c2dd81930e5500b60ba802c815b08d435e402d82ae0cb401680870a6612ec29881250a6900b6043832d02d600b41ff83e9080204941fe402d84ce024c04780190696021c01684e909fe140427e82ab05820bc41d282bb035e075c056819d030e043c0a38369068e049c1d7402d82c2058c030832d0646064c341802c82d708d411b85c482af04c40f781298e8e17e409484f50bee049616082f1024902b61a5828302ae080405680310d860a54026415784560874026413180320a0c149868480cb0e4c32e4019803205dc09840198262019400c83990dd504c6032801907320c9a097c32b0e7d0196097806480eb0b940df867a80cb01943708074825f05dc03ac07500ca1d4c3964065826201940978399084504be03283990a2204bc0328399095e0cb419181710a0e064c147823708de09941638503010e144a098c17700c904be03a806507320e7415e40e982ea1d52032c3a907320eac074808f00c903a6131832302d609ca032c39907520eac0c8832d00ea0a1c191818b021e04c4155812f01d2132403284ee8263064427f81310afd04be1d5832d04c601d414382ab03220c8c1a7870b074e0b34399832306660d941bf812f063a055c17f8745010e0ae21d5c3230a6612ec28a852701e20a3c11b838b0e750ea61cc83a900ea0e7438643a980ea14ac1cec09903120d1436943998ea601d21cac19309dd0e3e0c984f4871303bc07a8010848f05c412342098b6607ee0558162830b0b940fd410185ca082203ac075030a040400c817d08a906160808075030a00640b884c4830b040400c8075071206140b881770a19061600c818502e215ca0c2c25700320c84195819302b605c41dc81850ac50e260b88552820301d400c85d900320404193c6f10a5d040600c84fb0c0e17f419280f107060e5419385f5020217a21b0c57702de1172080c6a30202018404785b302c90c9e04c85b30bd2059403086a285c7064c16382cb86460eaa15ec1770e09059e1b38373034a059c1dd42b98df614d214fc7150a310a760b884c684d305c4261423f843e061611a8184843f159c043854483b706cc14e82bd047d049e1ca86ae824b0c8c0938367069e1c2c1d983a7060a04941b441298bf6021c2d64127824e0ecc1cf83a90d6e04a41b4412b82e20efa072c3d70ab100b619184e90bbe03c41ca80e70b66023c32e82690b520a2401685e1010f0d2414d4075810e01d428e80e502ee021c03a851d0a16039630085e70a5a15bc11982ab06560c8c31b4075843e05dc04381db043e144425780e50a52095c191819301e205c4237839507d6142428382c7025604042898503011e01d2072c17704ae144419584af032605c428382330d5a03940d98502843f076c043821f053e1ae414f83230e8e06441e083830e1a08d411d806102d61d1c2af82730e8a0a3c04782890e7a1afa14fc747064612ec293852b0daa14cc0c980f1051e04ac1c183950d7e12e428c86a30192023c14482e2843f076c043821f0dda021c0ed821f03220c8c19582ab02b60ddc14f80e909de0b2c264429f83b6021c34f816b01ca152a10fc4bb0a4e1b54299819304660cac35681b301ca146203ac349073a0b94144818b031205140cf800500ea01f417b821e853b0c8c195829e83f30554117830e83b7021c390417382ee12ca072c09904fa076c1ce85b3031606240a280e3033e001403a80e482670ca433186b6810f057c0998173010e0d2414d81f909620c8c183829d046a06140ad819306c213da0fcc6010be613e40fc85ae810f057c0998173010e0c1c2588323053a08d415c8326860f096c126844c857305f4183429d82e215820e2c32907860e7c1be86b7057a08ea043c15f026612c419184f90c06064c1b3831f06e607241c884f9010e116a0b9c1330bae05f4223413382be07141a4829b026605ca0fcc193025504ce0fc825704ce023c0b882470572157421781330a85091e0be843083f30c8c3a381f9046a0e3c12c80cf07aa0a3c14e86bf0732064c1c4824709910f562d581330bd90e3e220846108a2092c0de41f989ea178c3a685ad0326045a0b9c15f0646110c0b981f885370b9433441f9889617142e784e9019e1b1c0fc41c582be0f54191829b02e6095c0b8817d085610c40de843882e7110c133808f038a05cc1f3429b86461d1c1c78267011e09cc0b7844108c2114c14d841c871f171427485e1089616a4363838e87ab0f540af8267011e0fb412b817107dd0fb6047828906460fb413943ef82fa10c415c842e84e715fc264855f04e615a21f6c74702de05840b1846308c21144229841d01ce0184016866a87cf153c2a6855704e612fa0e2c415038a064c33343d587aa0f5e0b8816f08950f562ac83bf82fa10b21dcc09903120d14344412b865604aa1d5c2110e150e76005874a86c313c426b836109bd021e0c9816f0116021c2ad855086c313b420c824f03790c1e0c98418826303a40ab81308597055c1ce412b83b204aa15ec0610d2904ce12c81bc825b064c1d983610771049e1558305024e04b41d58368805b075c0a5819306460ccc1b28133005a0e8418f83a307360b2c0d782bd060d0d861b083750723052c0d2849904220e821bfc0e902610da615582cc85930cac06c86c4857b085c100427382020e5407841db852e076c1394299841e) (ReplayFast.packedGroup 6 0x420c8c2d503210bd613d83b683b7076c16942a380f21852093c29306960a8a036c195024d019e16a806d00cd07ce0f98622811318b404486448103020c040863085e30c640bc42e984660afa171c2e5078d0b6613f8362840701bc101405185e2014216bc0f70d9504ee01a82eb02750996030826485ab0b540b8817d07bd0b561f9816f07c10b4613f82a0856b0bc415a8302859b0c8c19285d884b30b9c33b421384b2084a0cdc5810336167a14ec639053a18ec0fb864c817f0a9c05f82a08497179430185ef04961782164c0f302c90ad60f882b4855f079416c429f853e0abc21e824d085d0abe127825b0abd0a7e216854d04aa1562102c1b30e3209aa0ffc2050ce207fa136c323059108d611a817884d3015c06982a283bb0a7c24080cb08b10286050827483af07740eb41bd84ee06f2004c2af00110006157800082f70b6c0bd412983260e4207ec2db0251000e00180fc83b709b413440c5818a017405781da853f033c204421f8366095c10f41d585520a7c160870104d5074e11780c783aa031c0e942bf864a1a0a15ec19502b5018e0d9823300c6192a012c0250cb6061a15dc1e1066a0b5a0a1c1e10285052604c8144804b052401242b98122063c065819b0cda0d540c142b180f2184a14fc24b062504d6154813484df064c0c68466841f083c33740a5864a1a62050c0a1014a031413741f38c6a07cc319429d8c721922005c005001601ca14dc0430dad05fe197817e853304443ab429182b60c5c158428f831e1a0433640a380ba028a143c34d0d390476007811d0242051c364427385c2045409c427185ca0d3432f414f8692053a135c1b30561097628084f90432136212cc6c704b2096c12e85be84b31b1c2f386c704b21712109c21308b6112c125845084d3031414c421384260c1c223421384ae1b62045c60f0c221bd2042c08b0109081e0cb866082cf064c0b341fd866e0cd40ff8675040d076e13580a282830504012413782c603a2013c213004d037e0fe81da805300a40ea408d85ce054c09b407f81be01fa042c0850c5e020c3214085811a021206fc0df0219099e2dc86048417065436f40c38316030c0c341c18382082a132c233049a08ea131c359014d090e11a8063047508fe1418362830b0d240c24239869a1c8a0ebc00d07a6075c137422b8e6a1b1204fc011013e062209bc0f3026d053e0a782f9061905460a8813a82870f4c0a1826e843f1a4436e421d802e00fa106c2c7090900ee13c833a8027004c01d420b85d20afa104c05d04e1080e14382448403102c0b8840283f717ac22f824f0bb9015e15080570545022e0408089011618aa0f7c25f0485076e1058686830705640c141d7818a028205dc47f019e101a058c749017602c20d5c20d0356009a0e2c277052609c202dc05b004506f6148871b04dd06c616386aa80fb034403e41a583ca09ba0bfc18f06cd02e605c80a082f70bcc16a417986a60ca206ec03501b901d6142807482ef0b7c168409784fa025a0b9c279048105b610183390401059e191836682bf0c8c354404f869609dc027412b819604aa098c19302960692097c2f70cc904b60798160825708d4031823b06ae19b2027c293054900ee027803a81d301640744069850e01a40084097812e09c2070c13f02390256070812080d301a404a875082530b5c17a811c80cf019c0084103820605b40b78410820710f40bc849c81e305f40b8817b0819035e022804901ad037614483d0819308240b0402d8bc2118c12785ee8013002400c834d05350026000802d04920f2c00480c881a30344126825b082d034626d82550829032606880c902ee146a068c25b083d032612a817708410026124809300320d2c141822305420a9c14a80d103f60022016c02d01d100260c481450012062a016c01904461d4c000824905060d2c15380c900fa00b42ef85ed049e118203ec4e909de093c20e402d8ea6000401685590abe093c21e402d826200b40b582ab06560c8c03e80dd0bc2052c09686fd060901f6155832b02620c8c016816b00fa037606e824f08c6052c0c9816681bb17bc1ca814b02cd01f62f082c10bb900b62e785e3049e114a000c02d000201660be841e8013002403e402d81d200063a98001005a016406e871700b204c415e81bd02ee00641a6829b0a05037601680010e3e0166098801900b203742b2829d046a0cb4191839681bb0d3414d83230656037411a81bd072e05c425e40dd85fa09a4191819302e203c4094821e80b304c422181eb0646064c0b8815b078a1c742aa4001825600b400081770a250006098812b005a04bc38b817702be0aac19582c7064605fc1f183e5096e08d41d281b503620ca409983c306fa0ef411d80dd00b200040b8810282bf0cac163819308dd04be2908173058e052c0bb832907920d4428f8304825700b400c828302be04ac097419187120582095c12b02eb05c40abc17d087104ae0958175083605c4261823502ad05d6195812b03de0c8c171819302e208fc0ad4157858e0712097c2ed06c504a61c181da824f08e41a74093833e024c0c4412587461b42016c02d026204a40b5812702621d1c1918125025e06f40788383047601840b1829e825f16a42ee819303b204bc04785cc82531d1c094838f0b9e045c2f1412789d213fc0de84d8824b))) (q (q (ReplayFast.packedGroup 6 0x84011813102e205f42198251085d04c613780a108de03f619782ea81af097c0d040d18042020401140518042074409f831d010201440688242811b06a4046813f063a087c02840c582e214fa02ac29304ee01540d2408185be19fa011c0230097076c0cf819d05e60b6c1a481b48047008c3a98163053a018404c8213009607e406b81930101012e3a9816101ce07e410981b1009501a607a80ef040606e403440238586008c0b080f503f206640c48163030e046c0fa816101ce012c16381b102be09241d9812b04820cdc062834705de068c37b40cd80e2004416f80fc80470b0c0b080e7009607e40b8820102fa008c2198413019a057c09841c78d160cfc17a414582de107208fc0cb019e120a061c19309d102fe1a6822d04be09fc05f40a3828a028c023c047023e030a0b3c1b30e0609aa08bc16709c5037e06f81168387177c274858903021562014c1c3005106a60e882c7027d04ae0dc80108247167c248858108c6178409185fa820311742ec85f50b2e04ac24440df832a123a029c285076d00de0c981c6800b089418a810102aa0ed40298005006d034e0b7857a817f02fc06982a6800b001408440bb8352037c10780bb03d9074e23781ab0881073e2cb811109f5054e0a985828133026413e81e504e9071e0c684d482a7152c26c81810b7503562ef80d50b11047614e811d02a506b608c81528317064c0ca847082a307940d64141855e0b4c08c8339013a0132086c15b0e12045a084c10d0282042208bc5df0b76045c2f6405584ee1c4a00dc3b1003605441218054804706ec0c540038006008a098c373026107060b7858083770b1c0fc41b584420c2a0d5c16f0a95065e23b85830a960ae42d6418f86460aca0c5c45d02e210d207ec1bb03e60f1a03dc2db01fa0b4a02fc05f00f606220c1c17d02f305bc239406588c2102c2288453087e11742208065083905d639882be82db114422d844b08ba117c22081d508c5018e280806308c50576196832f0b1d055e36885fc821711bc0d8832d05e21722071c74101c6042a044c24b0bc218242de80a50a02065c24840638b7a1784248860900c617ba041c1fb011101ce03980830b6100c60db821b039e06ac0e3803102d9054e0ef83cc827b180c2eb85af0bfa04142ff41338da21172056c1b30bc102262fb86b50bb902060f58179046602b4275407381020222006c00d000e01ca03bc07702c9049e2e280790ab1035608884e8803b05840b1801d01a9048e0c78182820b0b04154820481db14e429e853f043e14da075c3c3078a0e7c14740db84ee049a046c18d0609011602281d280b3062c06180a2804305d40b88021053e08540b8817d060e10d4046805908060654165408d8ea60162010c02101e101460c68193099500860ba8021057a0c1c02c832907920d440b882e701b602340288211026501462ba84c500a215c206dc30706520f241a883c306fa0cac19080eb0d9e0d9c0c980db01ee1312075c549097a01442a340db8326059413284c080430c1c0ab817100b20af40108329078a0cac190817d07b2104a046c0f7038100860ae8105024603cc12c8153011a098432d86510ca6195406d813d00420d7c1ae80ed01d606d411542bd82e2055c1df4055832a064c235401380aa004a0abc30706520f140b88157065601643a9820106420af2100c17d0401075e13d81d685230c84166428f86460a4212ac32f051d050e13d8142826b0c8c09a41fb84aa07ea058c05b01610c9e37f8405019e11f218ec193031a1332189c19309c10bae0b8817d08510b0e0c9819502e211920a8c193032a11a2019c2eb006605420f4c1e90d4107de0fb816084b705c414f41ef82e2096a0f4c1b9002207ba068c19301a106f62cc82c30b29035e163804a816b02d406b82d480bb097c0b983cb037a01740dc81e8841b0c4c162820c84170864105425b84b6095c128854c8627122c1618486861b15d416185788073054c01c42e7825a016201cc2e70071027604e827480ff0554015807f02150c1e050821581e2195c02c41e3852e078c0e3821484b710cc12d8550854b15b4161856a814305c40be843680eb0b941128285037e028403a429d82c203bc14e423182c20f740c3405d80ba1a5a0fcc1710875012e0b8804a83a306340c984d2827f06340c984d0809705f421a40438086012c11840bb80920a9201fc11f027e1b6a01ec58504a2161a013c0bb0196033422b401b8326065423640138036004c01e803f03a207e4003802684ab0c1c2e0825508910c1e12d824d089d02960d980a4814306ac2ed405d84f2028402e8274845f00440b14221844208bc02643058326133a008c071002100c6018804c84df0654137429d80ce058a12cc15304b10046035801083ef03d42d9816303eb017403941f383be07f20f8c0cd011700bc04541db85e60b6c33e81db03110196048823700ca1ac20d0c27f06961a5c0e28293079d02f61a380bd03410126022804901a5020e14e808303e607d40f881f70c4902c602f80b0860700bc32042d585aa1b9a17fc2d506f1027e16a809e825f0b54097406985aa01a210dc2d50435069e16a81a6809b0b54026401185aa0042000c2830c4e0a1c00042fd822a0aea17cc2930d15090e16386cf0db9060e048824306da060a09cc2eb006a04e20d2c2d5034a) (ReplayFast.packedGroup 6 0x11c01d812b02e600fc0ce807f044204bc0f1804c807f0584077812d030e00fc0e680e2807700ac0128013025a058400180f705da00ec19e8161025a16cc047800f0ce6058c02f818b01ee0184019811f00da01040778231030e010c3a08147016a0f0413181828057003c009812d0316058407b816300c219cc0128033008203d4035805f01de08bc0018279012e06940f28341052e0504095802b02e605440e58072804b058407781e880070094001828b0672004c0b0812d02c603d407b80e7001e0a440c58059021e01840fa8189068608e4094807b063e03940e48175074201f2012c003002604b4007818b02c60164087816101de028c03080f701ce025c012805d065a01ec2fd405d8522021418f83c10112099c1d183830da20172012c01302c203bc09681630146025c00180f501ee003c1a5818b00c207d40c48129033e0d1403d826901ca09240ba4003801e004c096816101ee058c02c810f01de01840f4818b0ce600cc02080e7004a000c036811f01160cb430a861902d215a2045c11f01c2037c0b782070a95021614880390b6a122410384fa8107166c24682550bed01962cd858d0b06165c2cf859103aa162202ec5e90bb21a8c2fe404584ce16c416080ac80730f0418f8383074603fc18d82a9047a177200ec6070c12181400e8756805f04341a7836b02a606cc0e1401d839e181a00dc1b301d900562bb86070b2e060427d401382c6006c007802f0026084c130801d002a03cc01c401d84c2084c00780a100ae005407c83610182026200ac04100c209bc10e803301ba05e40d5811f0605004e0b18015005e0104007806104f2007439b801304de020a019c04101a1007600d800f02c600bc32b812d00820284030826f043a034400e81aa805f058c00a801b04ee0a4c104802f001a0642017c34b00b9005601780150036003c32b812d00c209bc10e803301b60192017c01500360b24020800f01ba1a3c0328179023e06ac01781650ce6025431f816f0afe04442a0401d86c20c8c06e826f00ae03040a5869b02de08642b74015801e007432b801b026e0184005804501e60052022c10104de0194019819701f606cc398823d070a0d6c0bc80cb0151007600e8045005602fa00ec12d0036195c17682d88037058c04582d7003604b401e8061025a003c094816101ea07d400e81c50082084c130816d023e0244042814b020e193a052c32f0149022e00d812d001e058c030821d04de035c020808381ba03440bc808b0355006e096816300c204c4005800d00360b5c096826f001e0574148810102520f040ad838306ee020c10886d08263058c096816101de003c0308033043a09bc0f4804101b60342080c5e908ba040412785d88253018c2314123801e03140d78244822f002c05140cf8226033c2ff81570c05044e231813308bd042e2ec85b50bd2117430386050bea076435982ad07020dec1d6838d059e1ca425a407b865a01ec2fb82c10be9042605b845c814b06ac05280fd82de1562055c0ab038903ee0ae85590b9e17742ec8589038605ac0ac8371026903b607f839b0552182a062c361018a079a075c4630882117c225810508b9038608f8479090611ec12986f881bf13bc27a84f90e9e1be206ec1450991036e0cb804102f2022e08f808a808b02fc12f804480c71244065806281a31074220840b03e2116a062c05701830d84160857b02de117a05bc5d90bd2165c398824f031a0afa05ac32b0c42187430d83010c190286197832b0b39026606f82ab052202641b3834f04da0ecc1d38267056a074a04cc195031a11d204bc3490d39024626c84fd09d2041427d408d866603041ba83650252097203dc32d062e0c642d685f502ce173a036c041064617a4193845d056215da033c0b309f1015e0e0846280a3066c01681228067135420e84c908e20ae427a400f825a003a011c0f3006600d409d8139029a044c011806703be06dc06e4023851202d405b401580ee0054084400f8cae003a010c2e5044a0c540aa81fe801f003c01082f305b6014411c802280a3003c010803d82c205ec16d814f0d4d006e16d834905e6006c18880e102f5006e07d807a802f026414e400f80361d4c12d8021001e006c0b0875301de005c07a805502c6018407380d1007a07e419483c302160cc4028839f0d4a0adc0b885470366045a028c313046a089a00dc16101de005c0f4825b02c203bc00b81e9001e05840778021002e03d402a816300c2039c068801b007a042c0fc400f802e008402b80070ea6096c028803d0141001e1418293012e0a7400780070349015e00b834b007a02341248057018a04fc0fc8201064205c40be82eb048e104c217817f0122052c11b83b300da0c24146821705a1031612d808c80af0d2c149827701b6015c14d804905aa0712050c13f08dd023607e80c4802f00840118131002e047404681ef0141005e0108023026203b400b81ef018b00f4137846e807b06ec0b88575058a15c200bc26f00420cbc09f815f007a031419486ab01d6039c0d785b702ee19d400b8164807b00f412682570b1503b6010802302620662050c0ed014211ba076c32f01d90666137832101da0cbc1b383c303de0ca42d8820d064205c4152820b061903b60af817101d904c63a9813082bf164c0de413f865a0cbc0b8853a8263)) (q (ReplayFast.packedGroup 5 0xf040ba838b0ab2112c2e285d70166173a003c06907b5000e096800f0cae062c00080050102001c130821302c6018402f800d00160054009816101ce000a00ac27b03c20bd415d81c7013a046404f821b003e16da009c32d0c2e15a42f1807908a5001e000800500a606fc0088007022a0bf402c400780a601c406681fd0236078402c4005825a003c00c8001000a021c00381630cae039400b801500c200dc050801d0036015c109801301b900760728731057e0a7c0fd81590c79006e111801a802b00541b7801c80330014000808100460472003c753000b04b4002801904c2001c1a48001062a061411282f7018e00a40838076800b001c1a48001045200140278049062a071417f809b017100161408349000a061401082f30175006600380750001001e0968006802f15040b7843e80230a141224007801e09bc000800700ae037400882610426005c0b180610016016c0a181210026035422581270c8d005e00780070cae0044109826f02ba005c073816500c205d40724011800e195c137800102c2039c077801903ae0044349401980020a1400783610646015c060815d031e048c1548061004e020a003c00f0cae09bc000834b004a05840738223002e0a4c17c8006802f0a440ae810100a2036436880d30225004e0508325069e0e9c17485eb0b1a0a642f64007809e012414d82fb0179000e1488175063e17742ec81250bc100060078007025a058407b816300c203bc0018753002603242d98019029202bc11f810b05da000412486788027000c003812d02c2058c00780f700c21d4c00b801300560a440b1806102c2039c03e829f005a064c03d831f074605bc089402b81d605bc07285770a9615ec082858080270b6c397804a800f04b40b080f701ce004c0078007014200dc001836106461d4c109802e8027000c11f8007001e058407b82ed02c601bc03080e706960a0c116801b002609241508295018e041c1a0830e803702ac027401381f61cc411d838106f60e8c1b580150036054a003c007025a00f2003c12d05ae001c009800f00560184109816d06c2019401b80a480570b5c0038013001e0594073816d06c2019401b81ab01fa0cbc0d980c4800f000c1418007047e0b840b1806105ba0a1c0098161001e039c01b829102ba0c7c01583a304ce044c05b80450d4900ae148815d00720422009c753000700ac009812d02c203d40b1800303ea16ca001c0030026058407a80ef00aa012c009800302c203d407780550056003c009816101ee0a44096818b02c6018433982610082084c0198063027a047c30f808c8057004c0b1812d02c203bc11780030056) (ReplayFast.packedGroup 3 0xe90002040c0788001825a0004002800306920b9419d827b05c6021c003811702c5001e0028003000209c40254003825a00140038657001e000c000800906c1001e0968007000607dc0024007801e062c0018657000a000401281bf0022018402f806d000e058407385b3011e0f040ad835906ee033c08980a70305001e020832b08c217b42bf81dd0545000e00280010006001c079803504e5001e00280030002020400382610cae0a4414480b10126002c0b181a7035a00c2005c00704260984007816500c20ee4009800b01860e3c398823b06f60e1c0c984c909de019c20e400b8426))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12109 : (runProg 5 (evenMask 217) (s12109,get4 s12109 0) p12109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h64 h69 h76 h89 h94 h96 h100 h116 h123 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s12109 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z1972,(R Z4722 u124 124),(R Z5848 u124 124)⟩,⟨(R u28 Z552 28),(R u126 Z2388 126),Z5038,(R u28 Z552 28)⟩,⟨(R (R Z968 u91 91) u115 115),Z2888,(R Z5310 u124 124),(R (R Z968 u91 91) u115 115)⟩,⟨Z1469,Z3712,(R (R Z5506 u91 91) u124 124),Z1469⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u100 Z2062 100),(R Z4789 u76 76),Z6347⟩,⟨(R Z646 u69 69),Z2501,Z5141,(R Z646 u69 69)⟩,⟨(R Z1074 u69 69),(R u62 (R u57 Z2966 57) 62),Z5378,(R Z1074 u69 69)⟩,⟨(R (R Z1600 u91 91) u96 96),Z3778,Z5709,(R (R Z1600 u91 91) u96 96)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z2183 u105 105) u122 122),(R (R Z4857 u76 76) u124 124),Z6942⟩,⟨(R u71 Z742 71),Z2667,(R (R Z5213 u91 91) u107 107),(R u71 Z742 71)⟩,⟨(R u71 Z1161 71),(R u127 (R u123 Z3254 123) 127),(R (R Z5429 u91 91) u124 124),(R u71 Z1161 71)⟩,⟨(R u100 Z1750 100),Z3841,(R (R Z5756 u107 107) u115 115),(R u100 Z1750 100)⟩⟩,⟨⟨Z440,(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R Z4899 u76 76) u124 124),Z440⟩,⟨(R u65 Z843 65),(R u126 Z2807 126),Z5271,(R u65 Z843 65)⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z3528,(R Z5481 u91 91),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,⟨Z1905,(R (R Z4042 u76 76) u124 124),(R Z5786 u124 124),Z1905⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1976,(R Z4747 u76 76),(R Z5860 u124 124)⟩,⟨(R u28 Z563 28),(R u126 Z2394 126),(R Z5045 u124 124),(R u28 Z563 28)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z2904 u54 54) u64 64),(R Z5319 u91 91),(R (R Z1020 u92 92) u116 116)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z3719,(R Z5549 u124 124),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u100 Z183 100),Z2070,(R (R Z4799 u76 76) u91 91),Z6749⟩,⟨(R Z678 u46 46),(R u57 Z2509 57),Z5165,(R Z678 u46 46)⟩,⟨Z1081,(R (R Z3092 u59 59) u64 64),Z5393,Z1081⟩,⟨(R u65 Z1692 65),Z3803,(R Z5715 u124 124),(R u65 Z1692 65)⟩⟩,⟨⟨(R u71 Z331 71),Z2242,(R (R Z4863 u76 76) u115 115),Z7266⟩,⟨Z758,Z2684,(R (R Z5220 u91 91) u124 124),Z758⟩,⟨(R u71 Z1172 71),(R u127 (R u126 Z3292 126) 127),(R Z5461 u91 91),(R u71 Z1172 71)⟩,⟨(R (R Z1817 u107 107) u115 115),Z3862,Z5762,(R (R Z1817 u107 107) u115 115)⟩⟩,⟨⟨Z473,(R Z2320 u46 46),Z4926,Z473⟩,⟨Z882,(R u126 Z2815 126),(R Z5275 u124 124),Z882⟩,⟨(R u28 Z1349 28),Z3566,(R (R Z5486 u91 91) u124 124),(R u28 Z1349 28)⟩,⟨(R Z1920 u69 69),(R Z4246 u124 124),(R (R Z5805 u107 107) u124 124),(R Z1920 u69 69)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z2019 71),(R (R Z4766 u76 76) u124 124),Z6043⟩,⟨Z609,Z2429,(R Z5054 u124 124),Z609⟩,⟨Z1032,Z2928,(R Z5323 u91 91),Z1032⟩,⟨(R u62 (R u32 Z1513 32) 62),Z3737,(R Z5570 u124 124),(R u62 (R u32 Z1513 32) 62)⟩⟩,⟨⟨Z288,Z2080,(R (R Z4805 u76 76) u91 91),(R Z6791 u116 116)⟩,⟨(R Z701 u94 94),(R Z2581 u54 54),Z5197,(R Z701 u94 94)⟩,⟨(R Z1101 u54 54),(R u62 Z3183 62),(R (R Z5410 u115 115) u124 124),(R Z1101 u54 54)⟩,⟨Z1720,Z3823,(R Z5738 u115 115),Z1720⟩⟩,⟨⟨(R u71 Z362 71),Z2248,(R (R (R Z4874 u76 76) u107 107) u124 124),(R Z7562 u116 116)⟩,⟨Z799,(R Z2744 u54 54),Z5229,Z799⟩,⟨Z1220,Z3335,(R Z5466 u91 91),Z1220⟩,⟨(R (R u100 Z1867 100) u116 116),Z3874,(R Z5769 u115 115),(R (R u100 Z1867 100) u116 116)⟩⟩,⟨⟨Z486,(R (R Z2344 u105 105) u125 125),(R Z4935 u124 124),Z486⟩,⟨Z899,Z2826,Z5285,Z899⟩,⟨(R u32 (R u28 Z1401 28) 32),Z3596,(R (R Z5494 u91 91) u115 115),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z1925,(R Z4342 u91 91),Z5819,Z1925⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2044,(R Z4777 u76 76),Z6299⟩,⟨Z635,(R Z2449 u107 107),Z5066,Z635⟩,⟨Z1064,(R u57 Z2943 57),(R Z5371 u124 124),Z1064⟩,⟨Z1553,Z3760,(R Z5578 u115 115),Z1553⟩⟩,⟨⟨(R Z295 u69 69),(R Z2157 u46 46),(R (R Z4809 u76 76) u91 91),Z6909⟩,⟨(R u71 Z733 71),(R (R (R Z2607 u113 113) u116 116) u122 122),Z5204,(R u71 Z733 71)⟩,⟨(R Z1127 u94 94),(R u126 Z3207 126),(R Z5421 u91 91),(R Z1127 u94 94)⟩,⟨(R u100 Z1740 100),Z3832,(R (R Z5745 u115 115) u124 124),(R u100 Z1740 100)⟩⟩,⟨⟨(R u1 Z395 1),Z2255,(R Z4885 u76 76),(R u1 Z395 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z2771 u113 113) u125 125),(R Z5266 u124 124),(R (R Z810 u76 76) u96 96)⟩,⟨(R u57 Z1248 57),Z3456,(R (R Z5471 u91 91) u124 124),(R u57 Z1248 57)⟩,⟨Z1879,Z3878,(R Z5777 u124 124),Z1879⟩⟩,⟨⟨Z503,(R u126 Z2380 126),(R (R Z5027 u107 107) u124 124),Z503⟩,⟨Z908,(R u127 Z2860 127),(R Z5296 u124 124),Z908⟩,⟨(R u32 (R u28 Z1411 28) 32),Z3677,(R (R Z5500 u91 91) u115 115),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z4642 u124 124),(R Z5833 u124 124),(R (R Z1945 u46 46) u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1973,(R (R Z4736 u76 76) u91 91),(R Z5850 u124 124)⟩,⟨(R u28 Z554 28),(R u126 Z2390 126),(R Z5040 u124 124),(R u28 Z554 28)⟩,⟨(R (R Z969 u91 91) u115 115),(R (R Z2899 u54 54) u64 64),(R Z5316 u91 91),(R (R Z969 u91 91) u115 115)⟩,⟨Z1470,Z3713,(R Z5540 u124 124),Z1470⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u100 Z2067 100),(R (R Z4790 u76 76) u107 107),Z6723⟩,⟨(R Z647 u69 69),Z2503,(R Z5146 u124 124),(R Z647 u69 69)⟩,⟨Z1076,(R u62 (R u57 Z2970 57) 62),(R Z5380 u124 124),Z1076⟩,⟨(R u32 (R u28 Z1611 28) 32),Z3780,Z5710,(R u32 (R u28 Z1611 28) 32)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z2185 u105 105) u122 122),(R (R Z4859 u76 76) u107 107),Z7198⟩,⟨(R u71 Z745 71),Z2668,(R Z5214 u91 91),(R u71 Z745 71)⟩,⟨(R u71 Z1167 71),(R u127 (R u123 Z3255 123) 127),(R (R Z5455 u91 91) u107 107),(R u71 Z1167 71)⟩,⟨(R u100 Z1751 100),Z3859,(R Z5758 u107 107),(R u100 Z1751 100)⟩⟩,⟨⟨Z453,Z2295,(R (R Z4901 u76 76) u124 124),Z453⟩,⟨(R u65 Z849 65),(R u126 Z2809 126),(R Z5272 u115 115),(R u65 Z849 65)⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z3531,(R Z5482 u91 91),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,⟨Z1908,Z4189,(R (R Z5794 u107 107) u124 124),Z1908⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z2007 71),(R (R Z4749 u76 76) u124 124),(R (R Z5864 u115 115) u124 124)⟩,⟨(R u28 Z565 28),Z2396,(R Z5048 u115 115),(R u28 Z565 28)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z2925 u116 116),(R Z5320 u91 91),(R (R Z1021 u92 92) u116 116)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z3722,(R Z5552 u107 107),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u100 Z186 100),Z2071,(R (R Z4802 u76 76) u91 91),Z6760⟩,⟨Z679,(R u57 Z2512 57),Z5168,Z679⟩,⟨Z1082,(R u62 (R u57 Z3129 57) 62),(R Z5395 u124 124),Z1082⟩,⟨(R u65 Z1698 65),Z3805,(R (R Z5723 u107 107) u124 124),(R u65 Z1698 65)⟩⟩,⟨⟨(R u71 Z332 71),Z2243,(R (R Z4866 u76 76) u124 124),Z7267⟩,⟨(R u32 Z770 32),Z2735,Z5224,(R u32 Z770 32)⟩,⟨(R u32 Z1197 32),(R u127 (R u126 Z3293 126) 127),(R (R Z5462 u91 91) u124 124),(R u32 Z1197 32)⟩,⟨(R u100 Z1849 100),Z3863,(R Z5763 u115 115),(R u100 Z1849 100)⟩⟩,⟨⟨Z476,Z2325,Z4927,Z476⟩,⟨Z885,(R u126 Z2818 126),(R Z5277 u107 107),Z885⟩,⟨(R u32 (R u28 Z1395 28) 32),Z3589,(R Z5488 u91 91),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R Z1921 u69 69),(R Z4254 u91 91),(R (R (R Z5809 u107 107) u115 115) u124 124),(R Z1921 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u71 Z2022 71),(R (R Z4769 u76 76) u91 91),Z6173⟩,⟨Z628,(R u127 Z2430 127),Z5062,Z628⟩,⟨Z1056,(R Z2929 u116 116),(R Z5324 u91 91),Z1056⟩,⟨(R u62 (R u32 Z1515 32) 62),Z3738,(R Z5572 u115 115),(R u62 (R u32 Z1515 32) 62)⟩⟩,⟨⟨Z289,(R u57 Z2086 57),(R (R Z4806 u76 76) u91 91),Z6857⟩,⟨(R Z702 u94 94),(R Z2582 u54 54),Z5198,(R Z702 u94 94)⟩,⟨(R Z1102 u54 54),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z5413 u124 124),(R Z1102 u54 54)⟩,⟨Z1729,Z3827,Z5740,Z1729⟩⟩,⟨⟨(R u71 Z363 71),Z2249,(R (R Z4881 u76 76) u124 124),(R Z7628 u116 116)⟩,⟨(R (R Z805 u76 76) u96 96),(R (R Z2766 u113 113) u125 125),Z5232,(R (R Z805 u76 76) u96 96)⟩,⟨Z1221,Z3337,(R Z5467 u91 91),Z1221⟩,⟨(R (R u100 Z1869 100) u116 116),Z3875,Z5770,(R (R u100 Z1869 100) u116 116)⟩⟩,⟨⟨(R Z488 u76 76),(R Z2345 u125 125),(R (R Z4964 u91 91) u124 124),(R Z488 u76 76)⟩,⟨Z901,(R u127 Z2853 127),Z5286,Z901⟩,⟨(R u28 Z1404 28),Z3615,(R Z5495 u91 91),(R u28 Z1404 28)⟩,⟨Z1928,(R (R Z4362 u91 91) u124 124),(R Z5821 u124 124),Z1928⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u100 Z2057 100),(R Z4781 u76 76),Z6307⟩,⟨Z638,(R (R Z2475 u46 46) u64 64),Z5069,Z638⟩,⟨Z1067,(R u57 Z2945 57),(R Z5373 u107 107),Z1067⟩,⟨(R u32 Z1554 32),Z3762,(R (R Z5579 u115 115) u124 124),(R u32 Z1554 32)⟩⟩,⟨⟨(R Z296 u69 69),(R Z2159 u46 46),(R (R Z4810 u76 76) u91 91),Z6911⟩,⟨(R u71 Z736 71),(R (R (R Z2608 u113 113) u116 116) u122 122),(R Z5206 u124 124),(R u71 Z736 71)⟩,⟨(R Z1128 u94 94),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z5423 u91 91),(R Z1128 u94 94)⟩,⟨Z1743,Z3833,(R Z5748 u124 124),Z1743⟩⟩,⟨⟨(R u65 Z415 65),Z2258,(R (R Z4887 u76 76) u124 124),(R u65 Z415 65)⟩,⟨(R u1 Z814 1),(R u126 Z2800 126),(R Z5268 u107 107),(R u1 Z814 1)⟩,⟨Z1256,Z3458,(R (R Z5474 u91 91) u107 107),Z1256⟩,⟨Z1899,Z3879,(R Z5779 u115 115),Z1899⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R u126 Z2382 126),(R Z5034 u124 124),(R (R Z540 u76 76) u91 91)⟩,⟨Z910,(R Z2874 u115 115),(R Z5301 u124 124),Z910⟩,⟨(R u32 (R u28 Z1412 28) 32),Z3707,(R (R (R Z5501 u91 91) u115 115) u124 124),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z4666 u124 124),(R Z5835 u124 124),(R (R Z1949 u46 46) u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1974,(R Z4745 u76 76),(R (R Z5855 u115 115) u124 124)⟩,⟨(R u28 Z556 28),(R u126 Z2391 126),(R Z5042 u115 115),(R u28 Z556 28)⟩,⟨Z970,(R (R Z2900 u54 54) u64 64),(R Z5317 u91 91),Z970⟩,⟨Z1487,Z3715,(R Z5542 u107 107),Z1487⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u100 Z2068 100),(R Z4792 u76 76),Z6725⟩,⟨(R Z650 u69 69),Z2504,(R Z5152 u115 115),(R Z650 u69 69)⟩,⟨Z1077,(R u62 (R u57 Z2971 57) 62),(R Z5383 u107 107),Z1077⟩,⟨(R (R u32 Z1630 32) u64 64),Z3782,Z5713,(R (R u32 Z1630 32) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z2187 u105 105) u122 122),(R Z4860 u76 76),(R Z7200 u116 116)⟩,⟨(R u71 Z746 71),Z2671,(R Z5216 u91 91),(R u71 Z746 71)⟩,⟨(R u71 Z1169 71),(R u127 (R u123 Z3256 123) 127),(R Z5456 u91 91),(R u71 Z1169 71)⟩,⟨(R u100 Z1752 100),Z3860,(R (R Z5759 u107 107) u124 124),(R u100 Z1752 100)⟩⟩,⟨⟨Z456,(R Z2316 u46 46),(R Z4922 u91 91),Z456⟩,⟨(R (R Z859 u89 89) u113 113),(R u126 Z2812 126),Z5273,(R (R Z859 u89 89) u113 113)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z3534,(R Z5484 u91 91),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z1914,Z4191,(R Z5799 u107 107),Z1914⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z2016 71),(R (R Z4753 u76 76) u91 91),(R Z5869 u124 124)⟩,⟨(R u28 Z566 28),Z2401,(R (R Z5049 u115 115) u124 124),(R u28 Z566 28)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z2926 u116 116),(R Z5321 u91 91),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z3733,(R (R Z5557 u107 107) u124 124),(R u62 (R u32 Z1504 32) 62)⟩⟩,⟨⟨Z247,(R u100 Z2073 100),(R (R Z4803 u76 76) u91 91),(R Z6762 u116 116)⟩,⟨Z680,(R u57 Z2518 57),(R Z5190 u124 124),Z680⟩,⟨Z1087,(R u62 (R u57 Z3130 57) 62),(R Z5401 u124 124),Z1087⟩,⟨(R (R Z1706 u105 105) u113 113),Z3806,(R Z5730 u124 124),(R (R Z1706 u105 105) u113 113)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2245,(R (R Z4869 u76 76) u107 107),Z7278⟩,⟨(R u32 Z774 32),(R Z2740 u54 54),Z5225,(R u32 Z774 32)⟩,⟨Z1209,(R u126 Z3304 126),(R (R Z5464 u91 91) u107 107),Z1209⟩,⟨(R u100 Z1862 100),Z3868,Z5764,(R u100 Z1862 100)⟩⟩,⟨⟨Z483,Z2336,Z4931,Z483⟩,⟨Z886,Z2821,(R Z5278 u107 107),Z886⟩,⟨(R u32 (R u28 Z1399 28) 32),Z3593,(R (R Z5489 u91 91) u115 115),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R Z1923 u69 69),(R Z4330 u91 91),(R (R Z5812 u107 107) u124 124),(R Z1923 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2024,(R Z4774 u76 76),Z6175⟩,⟨Z631,(R u127 Z2435 127),Z5063,Z631⟩,⟨Z1058,(R Z2930 u116 116),(R (R Z5325 u91 91) u124 124),Z1058⟩,⟨(R u62 (R u32 Z1516 32) 62),Z3739,Z5574,(R u62 (R u32 Z1516 32) 62)⟩⟩,⟨⟨Z293,(R u57 Z2089 57),(R (R Z4807 u76 76) u91 91),Z6858⟩,⟨(R Z703 u94 94),(R Z2585 u54 54),(R Z5199 u107 107),(R Z703 u94 94)⟩,⟨Z1114,(R u126 Z3201 126),(R Z5415 u124 124),Z1114⟩,⟨Z1732,Z3829,(R Z5741 u124 124),Z1732⟩⟩,⟨⟨(R u71 Z364 71),Z2252,(R Z4883 u76 76),(R Z7728 u116 116)⟩,⟨(R (R Z807 u76 76) u96 96),(R (R Z2767 u113 113) u125 125),(R Z5233 u124 124),(R (R Z807 u76 76) u96 96)⟩,⟨Z1227,Z3451,(R (R Z5468 u91 91) u115 115),Z1227⟩,⟨(R (R u100 Z1870 100) u116 116),Z3876,Z5771,(R (R u100 Z1870 100) u116 116)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z2346 u105 105) u125 125),(R Z4977 u124 124),(R Z490 u76 76)⟩,⟨Z904,Z2855,(R Z5290 u124 124),Z904⟩,⟨(R u32 (R u28 Z1406 28) 32),Z3619,(R Z5496 u91 91),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z1931,(R Z4582 u124 124),(R Z5826 u124 124),Z1931⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2058,(R (R Z4782 u76 76) u124 124),Z6331⟩,⟨Z641,(R (R Z2477 u46 46) u64 64),(R (R Z5100 u91 91) u124 124),Z641⟩,⟨(R Z1070 u69 69),(R u57 Z2947 57),Z5375,(R Z1070 u69 69)⟩,⟨(R u127 Z1594 127),Z3763,(R Z5582 u124 124),(R u127 Z1594 127)⟩⟩,⟨⟨(R Z297 u69 69),(R Z2161 u46 46),(R (R (R Z4811 u76 76) u91 91) u124 124),Z6912⟩,⟨(R u71 Z739 71),(R (R (R Z2610 u113 113) u116 116) u122 122),(R Z5211 u91 91),(R u71 Z739 71)⟩,⟨(R u7 Z1135 7),(R u127 (R u123 Z3244 123) 127),(R Z5424 u91 91),(R u7 Z1135 7)⟩,⟨Z1744,Z3835,(R Z5750 u124 124),Z1744⟩⟩,⟨⟨(R u65 Z418 65),Z2261,(R (R Z4892 u76 76) u124 124),(R u65 Z418 65)⟩,⟨(R u1 Z819 1),(R u126 Z2803 126),Z5269,(R u1 Z819 1)⟩,⟨Z1288,Z3489,(R (R Z5477 u91 91) u107 107),Z1288⟩,⟨Z1902,Z3881,(R (R Z5781 u115 115) u124 124),Z1902⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R u126 Z2384 126),Z5036,(R (R Z541 u76 76) u107 107)⟩,⟨Z915,Z2878,(R (R Z5305 u115 115) u124 124),Z915⟩,⟨(R u32 (R u28 Z1413 28) 32),Z3708,(R Z5503 u91 91),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z1951,(R (R Z4702 u115 115) u124 124),(R Z5841 u124 124),Z1951⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1975,(R (R Z4746 u76 76) u115 115),(R Z5858 u124 124)⟩,⟨(R u28 Z558 28),(R u126 Z2393 126),Z5044,(R u28 Z558 28)⟩,⟨Z1008,(R (R Z2902 u54 54) u64 64),(R (R Z5318 u91 91) u107 107),Z1008⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z3716,Z5544,(R (R (R Z1495 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u100 Z2069 100),(R (R Z4797 u76 76) u124 124),Z6726⟩,⟨(R Z675 u46 46),Z2506,(R Z5155 u124 124),(R Z675 u46 46)⟩,⟨Z1078,(R u62 (R u57 Z2972 57) 62),(R (R Z5388 u107 107) u124 124),Z1078⟩,⟨(R u65 Z1689 65),Z3801,Z5714,(R u65 Z1689 65)⟩⟩,⟨⟨(R u71 Z330 71),(R Z2212 u59 59),(R Z4861 u76 76),Z7234⟩,⟨(R u71 Z748 71),Z2677,(R Z5218 u91 91),(R u71 Z748 71)⟩,⟨(R u71 Z1171 71),(R u127 (R Z3261 u125 125) 127),(R (R Z5459 u91 91) u115 115),(R u71 Z1171 71)⟩,⟨(R u100 Z1792 100),Z3861,Z5761,(R u100 Z1792 100)⟩⟩,⟨⟨Z472,(R Z2318 u46 46),Z4923,Z472⟩,⟨Z864,(R u126 Z2813 126),Z5274,Z864⟩,⟨(R u28 Z1342 28),Z3559,(R Z5485 u91 91),(R u28 Z1342 28)⟩,⟨(R Z1919 u69 69),(R Z4194 u91 91),(R (R Z5800 u107 107) u124 124),(R Z1919 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z2018 71),(R Z4760 u76 76),Z6041⟩,⟨Z599,Z2402,(R Z5052 u124 124),Z599⟩,⟨Z1023,(R Z2927 u116 116),(R (R Z5322 u91 91) u115 115),Z1023⟩,⟨(R u62 Z1510 62),Z3735,(R Z5564 u124 124),(R u62 Z1510 62)⟩⟩,⟨⟨Z267,(R u100 Z2075 100),(R (R (R Z4804 u76 76) u91 91) u107 107),Z6789⟩,⟨Z685,Z2560,(R Z5193 u91 91),Z685⟩,⟨(R Z1098 u54 54),(R u62 (R u57 Z3131 57) 62),(R Z5406 u124 124),(R Z1098 u54 54)⟩,⟨Z1712,Z3808,(R Z5736 u124 124),Z1712⟩⟩,⟨⟨(R u71 Z361 71),Z2246,(R (R (R Z4871 u76 76) u107 107) u115 115),Z7440⟩,⟨(R u32 Z777 32),(R Z2741 u54 54),Z5228,(R u32 Z777 32)⟩,⟨Z1215,Z3323,(R Z5465 u91 91),Z1215⟩,⟨(R (R u100 Z1865 100) u116 116),Z3873,(R Z5766 u124 124),(R (R u100 Z1865 100) u116 116)⟩⟩,⟨⟨Z485,(R (R Z2342 u105 105) u125 125),Z4934,Z485⟩,⟨Z892,Z2825,(R (R Z5283 u107 107) u124 124),Z892⟩,⟨(R u32 (R u28 Z1400 28) 32),Z3594,(R (R Z5492 u91 91) u124 124),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z1924,(R Z4338 u91 91),(R (R Z5814 u107 107) u124 124),Z1924⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2030,(R (R Z4775 u76 76) u107 107),Z6219⟩,⟨Z632,(R u127 Z2441 127),Z5065,Z632⟩,⟨Z1060,(R u57 Z2942 57),Z5363,Z1060⟩,⟨(R u62 Z1520 62),Z3759,(R Z5575 u124 124),(R u62 Z1520 62)⟩⟩,⟨⟨(R Z294 u69 69),(R u57 Z2095 57),(R (R (R Z4808 u76 76) u91 91) u115 115),Z6869⟩,⟨(R Z704 u94 94),(R Z2586 u54 54),Z5200,(R Z704 u94 94)⟩,⟨(R Z1124 u94 94),(R u126 Z3202 126),(R Z5420 u91 91),(R Z1124 u94 94)⟩,⟨(R u100 Z1739 100),Z3830,(R Z5744 u115 115),(R u100 Z1739 100)⟩⟩,⟨⟨(R u71 Z369 71),Z2254,(R (R Z4884 u76 76) u115 115),(R u71 Z369 71)⟩,⟨(R (R Z809 u76 76) u96 96),(R (R Z2770 u113 113) u125 125),Z5261,(R (R Z809 u76 76) u96 96)⟩,⟨(R u57 Z1239 57),Z3454,(R Z5469 u91 91),(R u57 Z1239 57)⟩,⟨Z1871,Z3877,(R Z5772 u124 124),Z1871⟩⟩,⟨⟨(R Z492 u76 76),(R u126 Z2377 126),(R Z5010 u124 124),(R Z492 u76 76)⟩,⟨Z905,(R u127 Z2859 127),Z5294,Z905⟩,⟨(R u32 (R u28 Z1407 28) 32),Z3620,(R (R Z5497 u91 91) u124 124),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z1937,(R (R Z4614 u107 107) u124 124),(R (R Z5830 u115 115) u124 124),Z1937⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2059,(R (R Z4784 u76 76) u91 91),Z6335⟩,⟨Z644,(R (R Z2480 u46 46) u64 64),Z5138,Z644⟩,⟨(R Z1072 u69 69),(R (R u57 Z2948 57) u59 59),(R Z5377 u115 115),(R Z1072 u69 69)⟩,⟨(R u127 Z1595 127),Z3776,(R Z5584 u124 124),(R u127 Z1595 127)⟩⟩,⟨⟨(R Z298 u69 69),(R Z2162 u46 46),(R (R Z4824 u76 76) u124 124),Z6934⟩,⟨(R u71 Z740 71),(R (R Z2612 u116 116) u122 122),(R Z5212 u91 91),(R u71 Z740 71)⟩,⟨(R u71 Z1158 71),(R u127 Z3247 127),(R Z5425 u91 91),(R u71 Z1158 71)⟩,⟨(R u100 Z1749 100),Z3837,(R Z5754 u107 107),(R u100 Z1749 100)⟩⟩,⟨⟨(R u65 Z424 65),(R u100 Z2279 100),(R (R (R Z4896 u76 76) u115 115) u124 124),(R u65 Z424 65)⟩,⟨(R u65 Z840 65),(R u126 Z2806 126),Z5270,(R u65 Z840 65)⟩,⟨Z1313,Z3500,(R (R (R Z5479 u91 91) u107 107) u124 124),Z1313⟩,⟨Z1903,(R (R Z3990 u76 76) u91 91),(R Z5784 u124 124),Z1903⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R u126 Z2386 126),(R Z5037 u115 115),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z938,Z2885,(R Z5308 u124 124),Z938⟩,⟨Z1447,Z3710,(R (R Z5504 u91 91) u124 124),Z1447⟩,⟨Z1971,(R Z4714 u124 124),(R (R Z5845 u115 115) u124 124),Z1971⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12109 ok12109)
