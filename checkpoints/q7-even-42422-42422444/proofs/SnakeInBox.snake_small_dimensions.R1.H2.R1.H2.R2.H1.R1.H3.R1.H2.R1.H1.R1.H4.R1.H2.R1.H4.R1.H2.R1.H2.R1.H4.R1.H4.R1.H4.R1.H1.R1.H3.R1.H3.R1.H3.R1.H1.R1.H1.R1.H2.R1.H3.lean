import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s27675 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12080119860) (lf 90117) (lf 90117)) (node (lf 10847144912193109418018) (lf 1080992561886003306) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14295916739) (lf 6789149493632830849036) (lf 14295916739) (lf 14295916739)) (lf 9187586568371679461560)) (node (node (lf 81000834017453136196747268) (lf 136354877866086) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 132503030833297) (lf 1130494775867523092) (lf 132503030833297) (lf 132503030833297)) (lf 122610245066907) (lf 3326231)) (node (node (lf 1252047979033116690) (lf 963870381587300406) (lf 1252047979033116690) (lf 1252047979033116690)) (node (lf 105015911211163) (lf 1130500274499485732) (lf 105015911211163) (lf 105015911211163)) (lf 9003074083391570215076) (lf 3244363)) (node (node (lf 253979) (lf 1026943867054456896) (lf 253979) (lf 253979)) (node (lf 125908377182403) (lf 1130511271360757822) (lf 125908377182403) (lf 125908377182403)) (lf 110620845065368920025317422) (lf 1053944576715079738))) (node (node (node (lf 1597579) (lf 12482773050) (lf 1597579) (lf 1597579)) (node (lf 102815948431523) (lf 1103478674856214536) (lf 102815948431523) (lf 102815948431523)) (node (lf 9003002018649834406084) (lf 7969732114849716273178) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523735103)) (node (node (lf 1302673) (lf 94566456229932) (lf 1302673) (lf 1302673)) (node (lf 6863008549520194945170) (lf 1103512760522489876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1826911) (lf 3227941)) (node (node (lf 1269787) (lf 918836583665762362) (lf 1269787) (lf 1269787)) (node (lf 35738356244527) (lf 1130504672680280102) (lf 35738356244527) (lf 35738356244527)) (lf 66527500755045) (lf 3539291)) (node (node (lf 35736342732817) (lf 1053958868151468104) (lf 35736342732817) (lf 35736342732817)) (node (lf 57730333745161) (lf 1103500669518282826) (lf 57730333745161) (lf 57730333745161)) (lf 16175177905) (lf 10470015004))) (node (node (node (lf 9463472261) (lf 1032256) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 1130484879725854732) (lf 97318390292621) (lf 97318390292621)) (node (lf 1777753) (lf 7969876233336327274528) (lf 1777753) (lf 1777753)) (lf 3219847)) (node (node (lf 1187977) (lf 98960878862388) (lf 1187977) (lf 1187977)) (node (lf 7986405415) (lf 1130514567479771162) (lf 7986405415) (lf 7986405415)) (lf 123160269340830) (lf 3260721)) (node (node (lf 8043618171440365453450) (lf 963872583295090746) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356228145) (lf 1130507971483648042) (lf 35738356228145) (lf 35738356228145)) (lf 136355549880548) (lf 3162479)) (node (node (lf 2886000675) (lf 136347898544200) (lf 2886000675) (lf 2886000675)) (node (lf 1053954476615417994) (lf 1130534363252768862) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 2056419) (lf 8633913981795782049820))) (node (node (node (lf 9664798852) (lf 123159530176596) (lf 9664798852) (lf 9664798852)) (node (lf 3288719399) (lf 1103489670241091596) (lf 3288719399) (lf 3288719399)) (node (lf 15101272279) (lf 7969903260431649685546) (lf 15101272279) (lf 15101272279)) (lf 3293453)) (node (node (lf 46732801187861) (lf 8855446060660679245876) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136309) (lf 1130507970812559392) (lf 66524279136309) (lf 66524279136309)) (lf 15369789635) (lf 3211583)) (node (node (lf 88521223348365) (lf 136347495497792) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 1103503966308384816) (lf 15235326147) (lf 15235326147)) (lf 16175177957) (lf 3383707)) (node (node (lf 125905692565667) (lf 8412724221582542372950) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989323) (lf 6051198665889813790732) (lf 6375989323) (lf 6375989323)) (lf 7986667575) (lf 1008892086894460956)))) (node (node (node (node (lf 155659) (lf 117659824472116) (lf 155659) (lf 155659)) (node (lf 126456052375714) (lf 1103463281693196296) (lf 126456052375714) (lf 126456052375714)) (node (lf 14430134419) (lf 7969822179145682452492) (lf 14430134419) (lf 14430134419)) (lf 2056379)) (node (node (lf 7527046280383705464964) (lf 15704506474) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 1103483073708097556) (lf 1466419) (lf 1466419)) (lf 9224371956933029675162) (lf 3277083)) (node (node (lf 12416360585) (lf 1116992771199598646) (lf 12416360585) (lf 12416360585)) (node (lf 9224227824150619963546) (lf 1103489671851704356) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 13208400242012188368994) (lf 3375445)) (node (node (lf 778271) (lf 1080989262411497536) (lf 778271) (lf 778271)) (node (lf 954875284410613892) (lf 1130525565012131902) (lf 954875284410613892) (lf 954875284410613892)) (lf 131957436268774) (lf 9329164360))) (node (node (node (lf 873787397950750852) (lf 12483280954) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1053936882281627786) (lf 1103486371437723656) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 9003002018649834291348) (lf 7969786158045244817434) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1040497)) (node (node (lf 1140957193) (lf 9150593961442522431532) (lf 1140957193) (lf 1140957193)) (node (lf 1387139475112869908) (lf 1103472078994309146) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 69825364451415) (lf 3309863)) (node (node (lf 85231410240267290920763402) (lf 1053944574500143162) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576148527) (lf 1130511269750145062) (lf 34638576148527) (lf 34638576148527)) (lf 62129454227529) (lf 3277151)) (node (node (lf 10625756950164884652048) (lf 1117010363385823304) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 58829174317131) (lf 1103509465611436106) (lf 58829174317131) (lf 58829174317131)) (lf 811059) (lf 9150359765465805717532))) (node (node (node (lf 10000375941) (lf 15033172040) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511141) (lf 1130491476795719692) (lf 103915728511141) (lf 103915728511141)) (node (lf 53332287348809) (lf 8191327236412815376420) (lf 53332287348809) (lf 53332287348809)) (lf 3285391)) (node (node (lf 1204243) (lf 1026919677798383668) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 1130534358689366042) (lf 105015777091751) (lf 105015777091751)) (lf 6510338081) (lf 3473717)) (node (node (lf 18143888236557) (lf 8634085135074296856634) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592289) (lf 1103500667370799146) (lf 4362592289) (lf 4362592289)) (lf 130307900137643) (lf 3342703)) (node (node (lf 15235063971) (lf 1117004866230616140) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 7010429355525432049672) (lf 1679437) (lf 1679437)) (lf 1859763) (lf 1008892084880932892))) (node (node (node (lf 352267) (lf 136353804124246) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 1103503963892465676) (lf 4228243499) (lf 4228243499)) (node (lf 16711885013) (lf 7969903268128231079992) (lf 16711885013) (lf 16711885013)) (lf 3260687)) (node (node (lf 10537312403) (lf 1080962875072053300) (lf 10537312403) (lf 10537312403)) (node (lf 12416639157) (lf 1103500666699710496) (lf 12416639157) (lf 12416639157)) (lf 15504007331) (lf 3350935)) (node (node (lf 121506572181645) (lf 112158642372672) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161633475) (lf 1103486374658949176) (lf 14161633475) (lf 14161633475)) (lf 15906676909) (lf 12214255627)) (node (node (lf 125906229436549) (lf 8412724223781565628506) (lf 125906229436549) (lf 125906229436549)) (node (lf 15101173905) (lf 6789068428839538032652) (lf 15101173905) (lf 15101173905)) (lf 16577781975) (lf 98967589650476)))) (node (node (node (node (lf 548899) (lf 12080627764) (lf 548899) (lf 548899)) (node (lf 32438747504683) (lf 1103469878763061256) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933972254741) (lf 7969732111551181389844) (lf 48933972254741) (lf 48933972254741)) (lf 2007277)) (node (node (lf 647185) (lf 6863008545114027376684) (lf 647185) (lf 647185)) (node (lf 12550840499) (lf 1103489670777962516) (lf 12550840499) (lf 12550840499)) (lf 14832853197) (lf 3490077)) (node (node (lf 14563942537) (lf 8634058111277509328950) (lf 14563942537) (lf 14563942537)) (node (lf 12685107373) (lf 1103503965503078436) (lf 12685107373) (lf 12685107373)) (lf 15638257831) (lf 3539285)) (node (node (lf 14966595743) (lf 1117024657037197376) (lf 14966595743) (lf 14966595743)) (node (lf 15503909059) (lf 1103492972534120516) (lf 15503909059) (lf 15503909059)) (lf 16040935654) (lf 136348771008632))) (node (node (node (lf 2483101701) (lf 14362001472) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 1130514566271811592) (lf 1417261) (lf 1417261)) (node (lf 7986733143) (lf 7969903251635556663322) (lf 7986733143) (lf 7986733143)) (lf 991329)) (node (node (lf 3288473609) (lf 6863008549512073887796) (lf 3288473609) (lf 3288473609)) (node (lf 9002857885867424759956) (lf 1103475377529241626) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 105785658228184424664121374) (lf 3244331)) (node (node (lf 102815008792731) (lf 1026922976333332538) (lf 102815008792731) (lf 102815008792731)) (node (lf 96114251527134608588390430) (lf 1103503965637296166) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 13282196222757368004680) (lf 3375461)) (node (node (lf 15100813471) (lf 119855223881800) (lf 15100813471) (lf 15100813471)) (node (lf 58829979607107) (lf 1103503968992739416) (lf 58829979607107) (lf 58829979607107)) (lf 2056437) (lf 6863008536317934354460))) (node (node (node (lf 13221666949) (lf 16643981384) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 1130494775330652172) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769429) (lf 7231952430489609371686) (lf 66526963769429) (lf 66526963769429)) (lf 3211529)) (node (node (lf 679955) (lf 954862082686779444) (lf 679955) (lf 679955)) (node (lf 855785096552530086) (lf 1130494776672829472) (lf 855785096552530086) (lf 855785096552530086)) (lf 15101305049) (lf 3408183)) (node (node (lf 1279038238836817932) (lf 1116994970625966138) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 1130534359763107882) (lf 1597507) (lf 1597507)) (lf 9224444023324234498218) (lf 3424627)) (node (node (lf 12013887651) (lf 9150593983432754987092) (lf 12013887651) (lf 12013887651)) (node (lf 13758980237) (lf 6789149491433807593480) (lf 13758980237) (lf 13758980237)) (lf 2007269) (lf 85770363207708))) (node (node (node (lf 1400971) (lf 14630764634) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 1130534357749841932) (lf 7449600047) (lf 7449600047)) (node (lf 52232909840411) (lf 8191327257303536304202) (lf 52232909840411) (lf 52232909840411)) (lf 3195157)) (node (node (lf 12147925125) (lf 8043618185729653817398) (lf 12147925125) (lf 12147925125)) (node (lf 1531963) (lf 1130531060557086752) (lf 1531963) (lf 1531963)) (lf 1603338648727339076) (lf 3178821)) (node (node (lf 8117414157133615939724) (lf 116556688949312) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 46734412161093) (lf 1130514569493037112) (lf 46734412161093) (lf 46734412161093)) (lf 69826572574827) (lf 15301959780)) (node (node (lf 1026919682161262724) (lf 1053962168028708954) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15034056848) (lf 7969660049559096819724) (lf 15034056848) (lf 15034056848)) (lf 2039929) (lf 119858310889516)))) (node (node (node (node (lf 1335429) (lf 119858981978166) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 1103473177297993736) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1531272257522401300) (lf 7969876226739257507860) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 1941693)) (node (node (lf 647199) (lf 8043618180232095678508) (lf 647199) (lf 647199)) (node (lf 12282388643) (lf 1103503964429336596) (lf 12282388643) (lf 12282388643)) (lf 15101304989) (lf 3244321)) (node (node (lf 118757994430600) (lf 9150593966940080570422) (lf 118757994430600) (lf 118757994430600)) (node (lf 12684992669) (lf 1130534359360454692) (lf 12684992669) (lf 12684992669)) (lf 16040911015) (lf 3359067)) (node (node (lf 999903581619609754) (lf 112158642372680) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 15436792002) (lf 1130525565414785092) (lf 15436792002) (lf 15436792002)) (lf 16175194345) (lf 10469572636))) (node (node (node (lf 4630618117) (lf 15435874368) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 1103509461182251016) (lf 26941055082509) (lf 26941055082509)) (node (lf 16577667287) (lf 7969741125347505913888) (lf 16577667287) (lf 16577667287)) (lf 794689)) (node (node (lf 11879456909) (lf 8264961099116549947444) (lf 11879456909) (lf 11879456909)) (node (lf 4228325431) (lf 1130504671874973722) (lf 4228325431) (lf 4228325431)) (lf 123710025195679) (lf 3457325)) (node (node (lf 120409073901723) (lf 8633995063081749282874) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819316918) (lf 1103478677137915946) (lf 12819316918) (lf 12819316918)) (lf 136905372803303) (lf 3539301)) (node (node (lf 1008894837821505680) (lf 1053967664244621384) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 99740291233317385788735498) (lf 1130534362850115672) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2056439) (lf 819740902544556060))) (node (node (node (lf 1188989885118226436) (lf 125358016593996) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 8707709976289488486540) (lf 1130500272888872972) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709622509781) (lf 8560118003799113007142) (lf 123709622509781) (lf 123709622509781)) (lf 3178765)) (node (node (lf 12013756563) (lf 9150539922645040398388) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287311014) (lf 1130500274231050272) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 6913040483) (lf 3440955)) (node (node (lf 86322065875085) (lf 119852807815232) (lf 86322065875085) (lf 86322065875085)) (node (lf 11880144581317376901187) (lf 1130511270421233712) (lf 11880144581317376901187) (lf 11880144581317376901187)) (lf 16175177963) (lf 3449251)) (node (node (lf 55528894341157) (lf 1080980467258097748) (lf 55528894341157) (lf 55528894341157)) (node (lf 15906480325) (lf 7969903241739952013320) (lf 15906480325) (lf 15906480325)) (lf 8523800679) (lf 9150566931048665137180))) (node (node (node (lf 42334217805837) (lf 128658162139236) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124835161333678124) (lf 1130491477332590612) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1558295504352788506) (lf 3211543)) (node (node (lf 152835740385298) (lf 8855274924974350483510) (lf 152835740385298) (lf 152835740385298)) (node (lf 1414164371814629402) (lf 1130494776941264932) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 128108474179749) (lf 3408201)) (node (node (lf 2214846491) (lf 1008926169741606976) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 1103509464403476536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 69826438324327) (lf 837764098019508268)) (node (node (lf 1324087980348203042) (lf 1026943868799320160) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 5839167571) (lf 6272586616372495335436) (lf 5839167571) (lf 5839167571)) (lf 136904835801273) (lf 131952938975276))))) (node (node (node (node (node (lf 155653) (lf 12080185396) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 1117024657439916144) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295916691) (lf 7969741114352389636108) (lf 14295916691) (lf 14295916691)) (lf 1121530463204868280)) (node (node (lf 112711552966797) (lf 15436071014) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879678096) (lf 1103475377126588436) (lf 11879678096) (lf 11879678096)) (lf 122610245001371) (lf 3162395)) (node (node (lf 10805747849) (lf 981884780365217846) (lf 10805747849) (lf 10805747849)) (node (lf 102816351084699) (lf 1103483074781839396) (lf 102816351084699) (lf 102816351084699)) (lf 9003074085041038983332) (lf 3260747)) (node (node (lf 4228112411) (lf 1080987063388209216) (lf 4228112411) (lf 4228112411)) (node (lf 125908377247941) (lf 1130514569895690302) (lf 125908377247941) (lf 125908377247941)) (lf 110621361578709332567638062) (lf 102263910547514))) (node (node (node (lf 1335443) (lf 119859250413626) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 1130500272620437512) (lf 129204227498147) (lf 129204227498147)) (node (lf 9003002018649834406036) (lf 6789149501329412243482) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523604031)) (node (node (lf 1302667) (lf 1116987273641525292) (lf 1302667) (lf 1302667)) (node (lf 1482805) (lf 1130534358286712852) (lf 1482805) (lf 1482805)) (lf 53332690034775) (lf 3162407)) (node (node (lf 50029725442067) (lf 954865381221597242) (lf 50029725442067) (lf 50029725442067)) (node (lf 69823350956091) (lf 1103486373450989606) (lf 69823350956091) (lf 69823350956091)) (lf 57731273498697) (lf 3162463)) (node (node (lf 53328528777233) (lf 1117009263874179144) (lf 53328528777233) (lf 53328528777233)) (node (lf 1477237858288345156) (lf 1130522267282505802) (lf 1477237858288345156) (lf 1477237858288345156)) (lf 16175145137) (lf 774704902110019612))) (node (node (node (lf 10000343173) (lf 13690830920) (lf 10000343173) (lf 10000343173)) (node (lf 103915460059301) (lf 1103466580496564236) (lf 103915460059301) (lf 103915460059301)) (node (lf 53332287348821) (lf 7969903254934091546656) (lf 53332287348821) (lf 53332287348821)) (lf 3227907)) (node (node (lf 11879587985) (lf 954862082686713908) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730989123407855654) (lf 1103500666297057306) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 122610177982622) (lf 3309873)) (node (node (lf 8043618172539877081226) (lf 8265123232001670463546) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356228129) (lf 1103489672254357546) (lf 35738356228129) (lf 35738356228129)) (lf 1925227) (lf 3244399)) (node (node (lf 11208532131) (lf 9150539935839179931724) (lf 11208532131) (lf 11208532131)) (node (lf 1053962173263995018) (lf 1103512766159634536) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 2056403) (lf 837755301054070812))) (node (node (node (lf 1138699) (lf 125358553464916) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 1103492968776024076) (lf 4228259887) (lf 4228259887)) (node (lf 16711885015) (lf 8191327239711350259754) (lf 16711885015) (lf 16711885015)) (lf 3162383)) (node (node (lf 10182836931262867980292) (lf 9150593965840568942644) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023607) (lf 1103489671583268896) (lf 66524816023607) (lf 66524816023607)) (lf 15369789603) (lf 3244351)) (node (node (lf 103914654638221) (lf 8456306752) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663171) (lf 1130525564072607792) (lf 1663171) (lf 1663171)) (lf 16175177933) (lf 11543085067)) (node (node (lf 125906229436579) (lf 8486511197877514797142) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731147) (lf 6124985642184786214924) (lf 7449731147) (lf 7449731147)) (lf 16712130791) (lf 9150638988642703196188)))) (node (node (node (node (lf 286731) (lf 123157382692916) (lf 286731) (lf 286731)) (node (lf 15436529831) (lf 1130484879457419272) (lf 15436529831) (lf 15436529831)) (node (lf 14698569923) (lf 7969849200743446724620) (lf 14698569923) (lf 14698569923)) (lf 2056429)) (node (node (lf 7527046286980976582794) (lf 136355548954736) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3691421747) (lf 1130504671472320532) (lf 3691421747) (lf 3691421747)) (lf 9224362949183415074970) (lf 3293467)) (node (node (lf 14563844233) (lf 100064014368822) (lf 14563844233) (lf 14563844233)) (node (lf 9224218816401005428890) (lf 1103492970386636836) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 15638257891) (lf 3391829)) (node (node (lf 6375858207) (lf 125352782102592) (lf 6375858207) (lf 6375858207)) (node (lf 1026932878448541828) (lf 1103509464806129726) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 131957436268774) (lf 116557561708628))) (node (node (node (lf 1089541) (lf 589888) (lf 1089541) (lf 1089541)) (node (lf 1053944578930204810) (lf 1130507969201946632) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1761367) (lf 7969822186842263846938) (lf 1761367) (lf 1761367)) (lf 1040481)) (node (node (lf 2214731789) (lf 9150611975841031946284) (lf 2214731789) (lf 2214731789)) (node (lf 1387139475112755220) (lf 1130493676758532122) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 69825364451407) (lf 3326247)) (node (node (lf 85232590831888008332066826) (lf 1080966172667019322) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705591) (lf 1130514568285077542) (lf 69823216705591) (lf 69823216705591)) (lf 66527500738633) (lf 3318163)) (node (node (lf 87046201075363972919820304) (lf 117656200593480) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 50032947060803) (lf 1130531063375659082) (lf 50032947060803) (lf 50032947060803)) (lf 679987) (lf 774704906270769180))) (node (node (node (lf 11074117765) (lf 15301640264) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 1103472078054785036) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769431) (lf 6789167522324991524902) (lf 66526963769431) (lf 66526963769431)) (lf 3293443)) (node (node (lf 172051) (lf 1080962874132135988) (lf 172051) (lf 172051)) (node (lf 135802102669479) (lf 1103472079396962336) (lf 135802102669479) (lf 135802102669479)) (lf 15101321437) (lf 3506485)) (node (node (lf 15944730714125) (lf 9150593969139103825978) (lf 15944730714125) (lf 15944730714125)) (node (lf 35737953509409) (lf 1130525563669954602) (lf 35737953509409) (lf 35737953509409)) (lf 131407411765419) (lf 3482023)) (node (node (lf 11476983971) (lf 8265105231896812109908) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 7969687068957837836296) (lf 42336231399437) (lf 42336231399437)) (lf 1728691) (lf 1053928081825726492))) (node (node (node (lf 614411) (lf 14362329174) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 1130525561656688652) (lf 7449468971) (lf 7449468971)) (node (lf 16711950553) (lf 8191327247407931654200) (lf 16711950553) (lf 16711950553)) (lf 3293455)) (node (node (lf 12147925139) (lf 1116991672091082804) (lf 12147925139) (lf 12147925139)) (node (lf 16711622839) (lf 1103503965234642976) (lf 16711622839) (lf 16711622839)) (lf 1876069) (lf 3408193)) (node (node (lf 6936696433977169445004) (lf 1008922871206674496) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15235375299) (lf 1130507972423172152) (lf 15235375299) (lf 15235375299)) (lf 15906480301) (lf 12483387450)) (node (node (lf 810742502000967812) (lf 8855446081551400173658) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 16174915729) (lf 7010429357724455305228) (lf 16174915729) (lf 16174915729)) (lf 16577781943) (lf 11543248940)))) (node (node (node (node (lf 9518817198302440800260) (lf 102266795671606) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 58827026571307) (lf 1130491476527284232) (lf 58827026571307) (lf 58827026571307)) (node (lf 1531272257522516036) (lf 6789149498030877360148) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2007261)) (node (node (lf 253963) (lf 819749694476828716) (lf 253963) (lf 253963)) (node (lf 12148170915) (lf 1103492969312894996) (lf 12148170915) (lf 12148170915)) (lf 14832853149) (lf 3522845)) (node (node (lf 14564139169) (lf 9150566945342316298294) (lf 14564139169) (lf 14564139169)) (node (lf 12685107357) (lf 1130525563267301412) (lf 12685107357) (lf 12685107357)) (lf 16040911075) (lf 3359063)) (node (node (lf 12819095707) (lf 131949851967552) (lf 12819095707) (lf 12819095707)) (node (lf 1753282) (lf 1130514570298343492) (lf 1753282) (lf 1753282)) (lf 1974385) (lf 94568469331996))) (node (node (node (lf 4630585349) (lf 14630469696) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 1103500665089097736) (lf 26941055131685) (lf 26941055131685)) (node (lf 12618104422856315822162) (lf 8191327230915257237530) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 991297)) (node (node (lf 3288604689) (lf 819754092523339828) (lf 3288604689) (lf 3288604689)) (node (lf 9002857884217955877012) (lf 1130496975293464602) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 105785658228184424395685918) (lf 3260715)) (node (node (lf 120407194837147) (lf 1053944574500208698) (lf 120407194837147) (lf 120407194837147)) (node (lf 96114251522628260181950494) (lf 1130525563401519142) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 13282196226605860044872) (lf 3391845)) (node (node (lf 10805813393) (lf 1026943867054456904) (lf 10805813393) (lf 10805813393)) (node (lf 99739700883462732043010058) (lf 1130525566756962392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007267) (lf 819740898383806492))) (node (node (node (lf 13221798021) (lf 1032264) (lf 13221798021) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 1103475376589717516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526426865737) (lf 7453313359374526644262) (lf 66526426865737) (lf 66526426865737)) (lf 3227913)) (node (node (lf 10403094675) (lf 1008905279020531764) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 1103475377931894816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101304993) (lf 3178809)) (node (node (lf 88521223397525) (lf 112155286896704) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 1103483075587145776) (lf 5033730115) (lf 5033730115)) (lf 9224444023324234301610) (lf 3473779)) (node (node (lf 15235113123) (lf 1008922873220038740) (lf 15235113123) (lf 15235113123)) (node (lf 121509793849541) (lf 7969759126551875895304) (lf 121509793849541) (lf 121509793849541)) (lf 2007253) (lf 918820090991411228))) (node (node (node (lf 1663115) (lf 136354475212896) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 1103466581033435156) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275530) (lf 8781623067663315697738) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293461)) (node (node (lf 14295408773) (lf 8264979114614571089974) (lf 14295408773) (lf 14295408773)) (node (lf 34638576115755) (lf 1103512761327796256) (lf 34638576115755) (lf 34638576115755)) (lf 1603338648727339044) (lf 3195205)) (node (node (lf 8117414155484147122316) (lf 1008923970718318656) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55530505183301) (lf 1103500668310323256) (lf 55530505183301) (lf 55530505183301)) (lf 62129856929871) (lf 16644137080)) (node (node (lf 1026919682631049348) (lf 1080983765792981082) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 16107798672) (lf 8191020978444014092300) (lf 16107798672) (lf 16107798672)) (lf 8120901689) (lf 123156845821996)))) (node (node (node (node (lf 1597573) (lf 123157516910646) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 1130494775062216712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117112149942421) (lf 7969903248337021779988) (lf 117112149942421) (lf 117112149942421)) (lf 1810621)) (node (node (lf 647215) (lf 8633913990591875072044) (lf 647215) (lf 647215)) (node (lf 12282388627) (lf 1130525562193559572) (lf 12282388627) (lf 12282388627)) (lf 14832804045) (lf 3277089)) (node (node (lf 118759605141652) (lf 1053942376819408950) (lf 118759605141652) (lf 118759605141652)) (node (lf 851282596235411612) (lf 1130496976098770982) (lf 851282596235411612) (lf 851282596235411612)) (lf 16577781927) (lf 3440987)) (node (node (lf 1318945) (lf 963886874261880904) (lf 1318945) (lf 1318945)) (node (lf 57730333745221) (lf 1103509465208782916) (lf 57730333745221) (lf 57730333745221)) (lf 132507192074417) (lf 123155772080156))) (node (node (node (lf 2483200005) (lf 15704342592) (lf 2483200005) (lf 2483200005)) (node (lf 1351104630041640972) (lf 1103512759717183496) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14967038163) (lf 7969759139746015428640) (lf 14967038163) (lf 14967038163)) (lf 3162371)) (node (node (lf 1187981) (lf 819754096684089396) (lf 1187981) (lf 1187981)) (node (lf 3825655847) (lf 1103486372645683226) (lf 3825655847) (lf 3825655847)) (lf 123710025162911) (lf 3178801)) (node (node (lf 6862900449933387776138) (lf 954865384040333370) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819316894) (lf 1130500274902138922) (lf 12819316894) (lf 12819316894)) (lf 136905372803301) (lf 3408231)) (node (node (lf 1335331) (lf 1117018059967332424) (lf 1335331) (lf 1335331)) (node (lf 120410282221763) (lf 1103509466953613406) (lf 120410282221763) (lf 120410282221763)) (lf 2023651) (lf 837755296893321244))) (node (node (node (lf 1188989885118226436) (lf 136353133035596) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 8707709974640019669132) (lf 1103483073171226636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 136903762043093) (lf 8781478932684030279718) (lf 136903762043093) (lf 136903762043093)) (lf 3195149)) (node (node (lf 14161240211) (lf 8265123228703135580212) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220161190) (lf 1103483074513403936) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7181475939) (lf 3506491)) (node (node (lf 103914386186389) (lf 123151745351744) (lf 103914386186389) (lf 103914386186389)) (node (lf 1614019) (lf 1130514568956166192) (lf 1614019) (lf 1614019)) (lf 15906726117) (lf 3187075)) (node (node (lf 55528894275589) (lf 1117009264277127252) (lf 55528894275589) (lf 55528894275589)) (node (lf 13758931085) (lf 8191327221019652587528) (lf 13758931085) (lf 13758931085)) (lf 8523800631) (lf 981870489130188828))) (node (node (node (lf 80999653353768227677749252) (lf 131956697071716) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124826914795126800) (lf 1103472078591655956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 122610379350219) (lf 3227927)) (node (node (lf 152837887868946) (lf 9150422830154240180278) (lf 152837887868946) (lf 152837887868946)) (node (lf 1414162721943142426) (lf 1103475378200330276) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 9003074085041039229124) (lf 3490121)) (node (node (lf 270367) (lf 1080983764853276736) (lf 270367) (lf 270367)) (node (lf 97926681115943859833552900) (lf 1103512762938409016) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 61030076833871) (lf 837769595577647158)) (node (node (lf 1324114368627269666) (lf 1035951068054077536) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 6107603027) (lf 7969687071156861091852) (lf 6107603027) (lf 6107603027)) (lf 1121531563521933528) (lf 136350985551916))))) (node (node (node (node (node (lf 286725) (lf 112162266251316) (lf 286725) (lf 286725)) (node (lf 12215181474) (lf 1103458883646619656) (lf 12215181474) (lf 12215181474)) (node (lf 14698602707) (lf 7969759128750899150860) (lf 14698602707) (lf 14698602707)) (lf 2056427)) (node (node (lf 6346382602072256233604) (lf 131957099724906) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16107577516) (lf 1130496974890811412) (lf 16107577516) (lf 16107577516)) (lf 120410684874907) (lf 3195163)) (node (node (lf 12416458901) (lf 1008906378532094006) (lf 12416458901) (lf 12416458901)) (node (lf 9224227824150620029098) (lf 1103486373316771876) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1892455) (lf 3293515)) (node (node (lf 6375596059) (lf 1117015860944044096) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 1103500668712976446) (lf 125907840311429) (lf 125907840311429)) (lf 110621361578709332299202606) (lf 136348770959424))) (node (node (node (lf 1597587) (lf 123157785346106) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 1103483072902791176) (lf 129205167038635) (lf 129205167038635)) (node (lf 9002984002601856041108) (lf 7969741122048971030554) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 69826438225983)) (node (node (lf 10604380298) (lf 9150539918246993887276) (lf 10604380298) (lf 10604380298)) (node (lf 31339638464533) (lf 1103469879971020826) (lf 31339638464533) (lf 31339638464533)) (lf 69825498701915) (lf 3227943)) (node (node (lf 50031738724379) (lf 981886979388473402) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356211759) (lf 1130507971215212582) (lf 35738356211759) (lf 35738356211759)) (lf 66527500755017) (lf 3211615)) (node (node (lf 53330676293661) (lf 981902372551442504) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 1103503968053215306) (lf 1663051) (lf 1663051)) (lf 1085498367919587504) (lf 8043555121041219354652))) (node (node (node (lf 11074084997) (lf 14227767368) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 1130488178260787212) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106603593) (lf 6789149506826970382372) (lf 48934106603593) (lf 48934106603593)) (lf 3252619)) (node (node (lf 1319057) (lf 981883680853590068) (lf 1319057) (lf 1319057)) (node (lf 105015777091763) (lf 1130525562596212762) (lf 105015777091763) (lf 105015777091763)) (lf 1843297) (lf 3375413)) (node (node (lf 1286173) (lf 8634058113476532584506) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 1130511270018580522) (lf 35738356162593) (lf 35738356162593)) (lf 61030076604459) (lf 3285391)) (node (node (lf 11476967587) (lf 1008918475173527628) (lf 11476967587) (lf 11476967587)) (node (lf 8634058123378647646346) (lf 5460866824533992112136) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2056371) (lf 85766739329052))) (node (node (node (lf 106507) (lf 136353669906516) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 1130514566540247052) (lf 7449485359) (lf 7449485359)) (node (lf 136904298930389) (lf 7969903263730184568880) (lf 136904298930389) (lf 136904298930389)) (lf 3211535)) (node (node (lf 10182981046450943836164) (lf 1008905281033994292) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023605) (lf 1130511269347491872) (lf 66524816023605) (lf 66524816023605)) (lf 15772475619) (lf 3277119)) (node (node (lf 121506840682637) (lf 1008918473160097856) (lf 121506840682637) (lf 121506840682637)) (node (lf 1728707) (lf 1130531061630828592) (lf 1728707) (lf 1728707)) (lf 16175177901) (lf 11543863340)) (node (node (lf 125906229502117) (lf 9150593984532266614870) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449862223) (lf 6272559594774731063308) (lf 7449862223) (lf 7449862223)) (lf 16712130775) (lf 1053928083168247836)))) (node (node (node (node (lf 286739) (lf 125356405981236) (lf 286739) (lf 286739)) (node (lf 126456052375714) (lf 1103466580228128776) (lf 126456052375714) (lf 126456052375714)) (node (lf 1744981) (lf 7969687075554907602964) (lf 1744981) (lf 1744981)) (lf 2056413)) (node (node (lf 253969) (lf 16107159664) (lf 253969) (lf 253969)) (node (lf 3959857203) (lf 1103486372243030036) (lf 3959857203) (lf 3959857203)) (lf 15101305051) (lf 3375389)) (node (node (lf 14564139157) (lf 1008906378532159542) (lf 14564139157) (lf 14564139157)) (node (lf 9224227823600260169882) (lf 1130514568150859812) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040927463) (lf 3424597)) (node (node (lf 10805829787) (lf 1080992560946430016) (lf 10805829787) (lf 10805829787)) (node (lf 1026937276495052932) (lf 1130531062570352702) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16108085482) (lf 1053962168901124186))) (node (node (node (lf 872488965) (lf 13690830912) (lf 872488965) (lf 872488965)) (node (lf 8633913990596238000266) (lf 1103489669972656136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5973401683) (lf 7969849208440028119066) (lf 5973401683) (lf 5973401683)) (lf 1040449)) (node (node (lf 3288473613) (lf 1053936879261270060) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 1103473178505953306) (lf 101716973625493) (lf 101716973625493)) (lf 69825364451359) (lf 3162411)) (node (node (lf 85232590957989897477251082) (lf 1116994970222854202) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96111964126363120197550110) (lf 1103500667102363686) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 66528037642313) (lf 3342687)) (node (node (lf 10625756967207516225552) (lf 1008926169741606984) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 58829979623499) (lf 1103512764146368586) (lf 58829979623499) (lf 58829979623499)) (lf 1666396739890462770) (lf 810733699129049116))) (node (node (node (lf 13221601413) (lf 15435874376) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511117) (lf 1130493675819008012) (lf 103915728511117) (lf 103915728511117)) (node (lf 66526426882121) (lf 6789194543922755797030) (lf 66526426882121) (lf 66526426882121)) (lf 3318163)) (node (node (lf 1812111379) (lf 1116991671687970868) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841255) (lf 1130493677161185312) (lf 105015642841255) (lf 105015642841255)) (lf 15101321433) (lf 3522869)) (node (node (lf 18143888187405) (lf 9150639005135377612858) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362477601) (lf 1103509463463952426) (lf 4362477601) (lf 4362477601)) (lf 129207851638955) (lf 3359091)) (node (node (lf 12013854883) (lf 9150548947436481200212) (lf 12013854883) (lf 12013854883)) (node (lf 182524098199620) (lf 7969714090555602108424) (lf 182524098199620) (lf 182524098199620)) (lf 9224480056518695862450) (lf 1080949679992602652))) (node (node (node (lf 1155211) (lf 123159932829786) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 1103509461450686476) (lf 4228243495) (lf 4228243495)) (node (lf 1117015867454570708) (lf 7969903271426765963326) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3326223)) (node (node (lf 14295408787) (lf 837769590544482358) (lf 14295408787) (lf 14295408787)) (node (lf 16711622837) (lf 1130525562998865952) (lf 16711622837) (lf 16711622837)) (lf 57731139264549) (lf 3547567)) (node (node (lf 8117288054694580748428) (lf 1080980466318344256) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 1103489673193881656) (lf 1613893) (lf 1613893)) (lf 1957999) (lf 524299)) (node (node (lf 1026919682631049378) (lf 9150593986731289870426) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 16175079569) (lf 7231790286609372577804) (lf 16175079569) (lf 16175079569)) (lf 16577650871) (lf 116559775957036)))) (node (node (node (node (lf 1138821) (lf 12214337590) (lf 1138821) (lf 1138821)) (node (lf 58827831877675) (lf 1103472077786349576) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531272257522515988) (lf 7969759133148945661972) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2007229)) (node (node (lf 385035) (lf 819749698637578284) (lf 385035) (lf 385035)) (node (lf 12148170899) (lf 1130514567077117972) (lf 12148170899) (lf 12148170899)) (lf 15101305045) (lf 3178785)) (node (node (lf 14564139145) (lf 981884782781349942) (lf 14564139145) (lf 14564139145)) (node (lf 12685058221) (lf 1103509463061299236) (lf 12685058221) (lf 12685058221)) (lf 15504007335) (lf 3277145)) (node (node (lf 14966579355) (lf 136347898544192) (lf 14966579355) (lf 14966579355)) (node (lf 1884354) (lf 1103500669115629636) (lf 1884354) (lf 1884354)) (lf 62129856913457) (lf 98966515908636))) (node (node (node (lf 1409392645) (lf 15033172032) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 1103503963624030216) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564384979) (lf 7969732118148251156512) (lf 14564384979) (lf 14564384979)) (lf 925793)) (node (node (lf 9731940489) (lf 7822239241346715402292) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 1130500273828397082) (lf 1499191) (lf 1499191)) (lf 105785658223678075989245982) (lf 3309867)) (node (node (lf 102814874558611) (lf 102263037689914) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309471) (lf 1130531060959739942) (lf 105015911309471) (lf 105015911309471)) (lf 132506789404901) (lf 3457381)) (node (node (lf 15100813469) (lf 1117015860944044104) (lf 15100813469) (lf 15100813469)) (node (lf 99740291179273090748661770) (lf 1103509466550960216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2007251) (lf 8043600157037493141532))) (node (node (node (lf 1122313) (lf 116561923440716) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 1130496974353940492) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526963769417) (lf 7969822193439333613606) (lf 66526963769417) (lf 66526963769417)) (lf 3260681)) (node (node (lf 12013707411) (lf 1116991671688036404) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287311026) (lf 1130496975696117792) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 15101272225) (lf 3277113)) (node (node (lf 88521223397517) (lf 116553870278720) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570650179) (lf 1130507971886301232) (lf 5570650179) (lf 5570650179)) (lf 9224435015574619766954) (lf 3506547)) (node (node (lf 1351717) (lf 9150611997831264501844) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 7969786148149640167432) (lf 112713566560397) (lf 112713566560397)) (lf 2007221) (lf 9150503880653881835548))) (node (node (node (lf 1155085) (lf 15033417824) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 1130488178797658132) (lf 62126769446957) (lf 62126769446957)) (lf 1558297154224275482) (lf 3326229)) (node (node (lf 14295670933) (lf 8486340043499488362550) (lf 14295670933) (lf 14295670933)) (node (lf 34638576050203) (lf 1130534359092019232) (lf 34638576050203) (lf 34638576050203)) (lf 1603336999258325028) (lf 3293509)) (node (node (lf 8117414157133615890572) (lf 1117010363385823296) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 55531042054213) (lf 1103503966845255736) (lf 55531042054213) (lf 55531042054213)) (lf 69826572574823) (lf 1032203)) (node (node (lf 1368103) (lf 1117012562812010586) (lf 1368103) (lf 1368103)) (node (lf 16107962512) (lf 8559955859918876213260) (lf 16107962512) (lf 16107962512)) (lf 66527500640313) (lf 126455380754476)))) (node (node (node (node (lf 1204363) (lf 136351656640566) (lf 1204363) (lf 1204363)) (node (lf 90068884532267570048622602) (lf 1103475376321282056) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119311307415701) (lf 8191327227616722354196) (lf 119311307415701) (lf 119311307415701)) (lf 1126034063100707004)) (node (node (lf 9961593105864873607178) (lf 1053936877918748716) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 12550824099) (lf 1103509461987557396) (lf 12550824099) (lf 12550824099)) (lf 14832803997) (lf 3178789)) (node (node (lf 118759605043336) (lf 1116992771602710582) (lf 118759605043336) (lf 118759605043336)) (node (lf 1564735) (lf 1130500274633703462) (lf 1564735) (lf 1564735)) (lf 9076870068535266394278) (lf 3473755)) (node (node (lf 35736342749213) (lf 1008922871206674504) (lf 35736342749213) (lf 35736342749213)) (node (lf 48933166948361) (lf 1103512763743715396) (lf 48933166948361) (lf 48933166948361)) (lf 16175194289) (lf 125354795368476))) (node (node (node (lf 4630683653) (lf 16107044928) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 1130534357481406472) (lf 97318390292645) (lf 97318390292645)) (node (lf 16577716439) (lf 7969786161343779700768) (lf 16577716439) (lf 16577716439)) (lf 3187075)) (node (node (lf 10805715081) (lf 837768491032854580) (lf 10805715081) (lf 10805715081)) (node (lf 3691405351) (lf 1130507970409906202) (lf 3691405351) (lf 3691405351)) (lf 123160269373654) (lf 3211569)) (node (node (lf 8043492070650799079562) (lf 8043744288718243676218) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819284126) (lf 1103483075184492586) (lf 12819284126) (lf 12819284126)) (lf 131957033582820) (lf 3342697)) (node (node (lf 2617548835) (lf 125352782102600) (lf 2617548835) (lf 2617548835)) (node (lf 129206375243971) (lf 1130531064717836382) (lf 129206375243971) (lf 129206375243971)) (lf 2023635) (lf 7527109337371195686940))) (node (node (node (lf 145140366778372) (lf 13691240524) (lf 145140366778372) (lf 145140366778372)) (node (lf 8707709976289488437388) (lf 1103486371706159116) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564384981) (lf 7969903258232626429990) (lf 14564384981) (lf 14564384981)) (lf 3244301)) (node (node (lf 945853788618653843) (lf 9150566944242804670516) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1515577) (lf 1130504672277626912) (lf 1515577) (lf 1515577)) (lf 15504023779) (lf 3522875)) (node (node (lf 121506572230805) (lf 125351037042752) (lf 121506572230805) (lf 121506572230805)) (node (lf 13624713411) (lf 1103500667773452336) (lf 13624713411) (lf 13624713411)) (lf 15906726093) (lf 3219847)) (node (node (lf 10773132750418740527108) (lf 8412697199984778100822) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15906480269) (lf 5682263784414951669772) (lf 15906480269) (lf 15906480269)) (lf 7986798679) (lf 8855446047466539712540))) (node (node (node (lf 81000833945388945089052676) (lf 136354743648356) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494649641645491191824) (lf 1130493676355878932) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 122610379350171) (lf 3277079)) (node (node (lf 152837888065554) (lf 837769594705231926) (lf 152837888065554) (lf 152837888065554)) (node (lf 103916399648923) (lf 1130496975964553252) (lf 103916399648923) (lf 103916399648923)) (lf 9003074085041039229092) (lf 3162443)) (node (node (lf 4228128799) (lf 1117012562409111616) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289283) (lf 1130534360702631992) (lf 117111747289283) (lf 117111747289283)) (lf 69826438324303) (lf 102263910039610)) (node (node (lf 1324114369164140578) (lf 1080987064327864416) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14430150867) (lf 7969714092754625363980) (lf 14430150867) (lf 14430150867)) (lf 1121531563521933496) (lf 11543756844))))) (node (node (node (node (node (lf 548869) (lf 116560312827956) (lf 548869) (lf 548869)) (node (lf 15436406946) (lf 1130480481410842632) (lf 15436406946) (lf 15436406946)) (node (lf 14430134467) (lf 7969786150348663422988) (lf 14430134467) (lf 14430134467)) (lf 2056411)) (node (node (lf 7526974222789667537028) (lf 136355146301546) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16107577488) (lf 1103478675661520916) (lf 16107577488) (lf 16107577488)) (lf 9224371956933029675210) (lf 3244315)) (node (node (lf 14563942549) (lf 1053942375476887606) (lf 14563942549) (lf 14563942549)) (node (lf 9224227824150620029082) (lf 1130507971080994852) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 61029942616103) (lf 3457357)) (node (node (lf 516127) (lf 123153758814272) (lf 516127) (lf 516127)) (node (lf 1026937276964839618) (lf 1130522266477199422) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 132507192090855) (lf 9329164352))) (node (node (node (lf 1597603) (lf 131953878499386) (lf 1597603) (lf 1597603)) (node (lf 837764100167843978) (lf 1130504670667014152) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 9003002017000365523092) (lf 7969759136447480545306) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1040505)) (node (node (lf 1187857) (lf 8634058105779951190060) (lf 1187857) (lf 1187857)) (node (lf 1387139475112869924) (lf 1130491477735243802) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 69825498701911) (lf 3260711)) (node (node (lf 50031738707987) (lf 1008908577555349562) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823350956087) (lf 1103489671985922086) (lf 69823350956087) (lf 69823350956087)) (lf 66528037642341) (lf 3244383)) (node (node (lf 10625612834976808796176) (lf 1008923970718318664) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 50033081294923) (lf 1130525565817438282) (lf 50033081294923) (lf 50033081294923)) (lf 811091) (lf 8633850931400998748188))) (node (node (node (lf 13221568645) (lf 14362001480) (lf 13221568645) (lf 13221568645)) (node (lf 103915460059277) (lf 1103469879031496716) (lf 103915460059277) (lf 103915460059277)) (node (lf 66526426882133) (lf 7969903257133114802212) (lf 66526426882133) (lf 66526426882133)) (lf 3260675)) (node (node (lf 1450129) (lf 1008905279020466228) (lf 1450129) (lf 1450129)) (node (lf 101717107957927) (lf 1103509462390210586) (lf 101717107957927) (lf 101717107957927)) (lf 53332690018337) (lf 3424565)) (node (node (lf 18143888236565) (lf 981886981804605498) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592305) (lf 1130514568553513002) (lf 4362592305) (lf 4362592305)) (lf 1630363545429098570) (lf 3309935)) (node (node (lf 12013838499) (lf 9150611993433217990732) (lf 12013838499) (lf 12013838499)) (node (lf 1053962173196812426) (lf 7969624018563054534664) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1859795) (lf 981870486714056732))) (node (node (node (lf 221195) (lf 14228111444) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 1103500665357533196) (lf 3154468903) (lf 3154468903)) (node (lf 15101272277) (lf 8191327243009885143088) (lf 15101272277) (lf 15101272277)) (lf 3244303)) (node (node (lf 10182981059645083369476) (lf 1026919679543509044) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1405158271937331252) (lf 1130514567882424352) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 15504007363) (lf 3309887)) (node (node (lf 103914386137229) (lf 1117004865827602496) (lf 103914386137229) (lf 103914386137229)) (node (lf 1859779) (lf 1130534360165761072) (lf 1859779) (lf 1859779)) (lf 15906676941) (lf 12080734260)) (node (node (lf 125905692565637) (lf 1026938371241181270) (lf 125905692565637) (lf 125905692565637)) (node (lf 16175079629) (lf 6493920523659648335884) (lf 16175079629) (lf 16175079629)) (lf 16712130743) (lf 1116978477951549468)))) (node (node (node (node (lf 548883) (lf 136351522422836) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 1130488177992351752) (lf 1400875) (lf 1400875)) (node (lf 48933972369429) (lf 7969714097152671875092) (lf 48933972369429) (lf 48933972369429)) (lf 2056381)) (node (node (lf 385041) (lf 16644030584) (lf 385041) (lf 385041)) (node (lf 3959873587) (lf 1130507970007253012) (lf 3959873587) (lf 3959873587)) (lf 14832853205) (lf 3440925)) (node (node (lf 12416458889) (lf 954863185017077814) (lf 12416458889) (lf 12416458889)) (node (lf 12685107381) (lf 1103500666968145956) (lf 12685107381) (lf 12685107381)) (lf 16577798375) (lf 3490133)) (node (node (lf 12819112095) (lf 128651317035072) (lf 12819112095) (lf 12819112095)) (node (lf 1026937276964839556) (lf 1130534361105285182) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16108085478) (lf 119856096591962))) (node (node (node (lf 1409359877) (lf 14227767360) (lf 1409359877) (lf 1409359877)) (node (lf 1053944578863022218) (lf 1103492968507588616) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6376071255) (lf 8191210137324945391642) (lf 6376071255) (lf 6376071255)) (lf 991345)) (node (node (lf 2214731785) (lf 1116987274044571692) (lf 2214731785) (lf 2214731785)) (node (lf 9002857885867424759972) (lf 1130494776270176282) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 105784551419033653416149022) (lf 3195179)) (node (node (lf 85232590957989897410068490) (lf 102263037624378) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251527134608856825886) (lf 1130522264866586662) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 13282160193960349040712) (lf 3514795)) (node (node (lf 10805829789) (lf 1053962166686400584) (lf 10805829789) (lf 10805829789)) (node (lf 58829979639883) (lf 1130534361910591562) (lf 58829979639883) (lf 58829979639883)) (lf 2023669) (lf 8264952078723155656732))) (node (node (node (lf 11074183301) (lf 16107044936) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 1103473177566429196) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287332425) (lf 7010591501604692099110) (lf 53332287332425) (lf 53332287332425)) (lf 3178761)) (node (node (lf 221203) (lf 98964502741044) (lf 221203) (lf 221203)) (node (lf 135802505322663) (lf 1103473178908606496) (lf 135802505322663) (lf 135802505322663)) (lf 15101321377) (lf 3359031)) (node (node (lf 1279039888305635348) (lf 1053944575842664506) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11806208975238511067168) (lf 1130531061228175402) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 9224444023324234498250) (lf 3391859)) (node (node (lf 15235080355) (lf 8412724220483030745172) (lf 15235080355) (lf 15235080355)) (node (lf 13758980293) (lf 7969732104954111623176) (lf 13758980293) (lf 13758980293)) (lf 2040053) (lf 1116978477548437532))) (node (node (node (lf 1269899) (lf 128657491050586) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 1103512759985618956) (lf 7449468967) (lf 7449468967)) (node (lf 1794139) (lf 8191327250706466537534) (lf 1794139) (lf 1794139)) (lf 3178773)) (node (node (lf 14295474325) (lf 7896044233139708969014) (lf 14295474325) (lf 14295474325)) (node (lf 136351858475188) (lf 1103509462792863776) (lf 136351858475188) (lf 136351858475188)) (lf 57731139018789) (lf 3457347)) (node (node (lf 8117414157133615939732) (lf 1117009263874179136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 55530236715075) (lf 1103492971728814136) (lf 55530236715075) (lf 55530236715075)) (lf 62129856929895) (lf 1138752)) (node (node (lf 1026915284114751620) (lf 1026940570264436826) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16107962572) (lf 7453151215494289850380) (lf 16107962572) (lf 16107962572)) (lf 1117028512710705334) (lf 117659287601196)))) (node (node (node (node (lf 1204357) (lf 117659958689846) (lf 1204357) (lf 1204357)) (node (lf 58827831894059) (lf 1130493675550572552) (lf 58827831894059) (lf 58827831894059)) (node (lf 1531270608053633044) (lf 7969786154746709934100) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1941725)) (node (node (lf 385055) (lf 837764092986343468) (lf 385055) (lf 385055)) (node (lf 12550856883) (lf 1103500665894404116) (lf 12550856883) (lf 12550856883)) (lf 15101305037) (lf 3211553)) (node (node (lf 101165808386184) (lf 8855446061760190873654) (lf 101165808386184) (lf 101165808386184)) (node (lf 12685058205) (lf 1103512761596231716) (lf 12685058205) (lf 12685058205)) (lf 16577847527) (lf 3342681)) (node (node (lf 14966841503) (lf 1008918473160097864) (lf 14966841503) (lf 14966841503)) (node (lf 1884374) (lf 1103503967650562116) (lf 1884374) (lf 1884374)) (lf 7584210993) (lf 10469507100))) (node (node (node (lf 2483134469) (lf 15301640256) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 1130525561388253192) (lf 24741897609229) (lf 24741897609229)) (node (lf 14967054551) (lf 6789149504627947126816) (lf 14967054551) (lf 14967054551)) (lf 925761)) (node (node (lf 10805715085) (lf 8043600170231632674868) (lf 10805715085) (lf 10805715085)) (node (lf 34638441930791) (lf 1103483074110750746) (lf 34638441930791) (lf 34638441930791)) (lf 123710025195735) (lf 3326251)) (node (node (lf 120407060603027) (lf 8043699252721969889338) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015844192414) (lf 1130534359494672422) (lf 105015844192414) (lf 105015844192414)) (lf 136904835916005) (lf 3506533)) (node (node (lf 15100813457) (lf 123153758814280) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385855918090) (lf 1103512765085892696) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2007219) (lf 8633895967397272535068))) (node (node (node (lf 145136608681988) (lf 123158993305676) (lf 145136608681988) (lf 145136608681988)) (node (lf 8707655931444491223180) (lf 1103478675124649996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12691792317210438565960) (lf 8191183122324250886182) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3293449)) (node (node (lf 14161191059) (lf 8265096207105371308084) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675685277862) (lf 1103478676466827296) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1013431976714764448) (lf 3359035)) (node (node (lf 103914654638235) (lf 117653516124224) (lf 103914654638235) (lf 103914654638235)) (node (lf 6644392003) (lf 1103489672657010736) (lf 6644392003) (lf 6644392003)) (lf 9224444022773874507946) (lf 3252619)) (node (node (lf 55528894275619) (lf 1026937271729553492) (lf 55528894275619) (lf 55528894275619)) (node (lf 14832738501) (lf 7969876220142187741192) (lf 14832738501) (lf 14832738501)) (lf 2023543) (lf 8634058096983858167836))) (node (node (node (lf 24740152582149) (lf 126459138850916) (lf 24740152582149) (lf 24740152582149)) (node (lf 11215908654132681342992) (lf 1103469879568367636) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1558297154224209946) (lf 3162391)) (node (node (lf 7822230220957683957892) (lf 8633913996089433210934) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414164371814629418) (lf 1103473179177041956) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1603338648727093284) (lf 3342661)) (node (node (lf 1302559) (lf 117656200593472) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 1130525564609478712) (lf 55531042086981) (lf 55531042086981)) (lf 69826572574799) (lf 1138814)) (node (node (lf 56628540137507) (lf 9150612004428334268512) (lf 56628540137507) (lf 56628540137507)) (node (lf 1728595) (lf 8781316788803793485836) (lf 1728595) (lf 1728595)) (lf 136905775456441) (lf 128654404042796)))) (node (node (node (node (lf 1335435) (lf 12214845494) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 1130496974085505032) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510330671253) (lf 7969714100451206758426) (lf 121510330671253) (lf 121510330671253)) (lf 8523735135)) (node (node (lf 1187979) (lf 1116987273641459756) (lf 1187979) (lf 1187979)) (node (lf 12550824083) (lf 1130531059751780372) (lf 12550824083) (lf 12550824083)) (lf 14832738461) (lf 3195173)) (node (node (lf 118759605141640) (lf 102259413745722) (lf 118759605141640) (lf 118759605141640)) (node (lf 35738356244535) (lf 1103483074916057126) (lf 35738356244535) (lf 35738356244535)) (lf 1908841) (lf 3490139)) (node (node (lf 53328528793629) (lf 1026937269984591944) (lf 53328528793629) (lf 53328528793629)) (node (lf 57729259970569) (lf 1130534361507938372) (lf 57729259970569) (lf 57729259970569)) (lf 16175177961) (lf 136349911810076))) (node (node (node (lf 4630814725) (lf 16643981376) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511147) (lf 1103463281961631756) (lf 103915728511147) (lf 103915728511147)) (node (lf 1108007568621101266) (lf 7969849211738563002400) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3195139)) (node (node (lf 11879456905) (lf 8264979113515059462196) (lf 11879456905) (lf 11879456905)) (node (lf 4228309031) (lf 1103489671180615706) (lf 4228309031) (lf 4228309031)) (lf 123160269373598) (lf 3244337)) (node (node (lf 8043618172539944263818) (lf 8634040099078023069754) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015844192414) (lf 1130504672948715562) (lf 105015844192414) (lf 105015844192414)) (lf 136355080093924) (lf 3457387)) (node (node (lf 2885984291) (lf 131949851967560) (lf 2885984291) (lf 2885984291)) (node (lf 981896882577490058) (lf 1103512765488545886) (lf 981896882577490058) (lf 981896882577490058)) (lf 2023603) (lf 8043618171436002656284))) (node (node (node (lf 145140366835721) (lf 119860995244116) (lf 145140366835721) (lf 145140366835721)) (node (lf 3288719403) (lf 1130507969470382092) (lf 3288719403) (lf 3288719403)) (node (lf 136904298930391) (lf 8191327237512327004198) (lf 136904298930391) (lf 136904298930391)) (lf 3260685)) (node (node (lf 1220629) (lf 8412724202890844700724) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 1103486373048336416) (lf 35737953558581) (lf 35737953558581)) (lf 15772459235) (lf 3162431)) (node (node (lf 103914386186381) (lf 131948912115776) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161584323) (lf 1130522265537675312) (lf 14161584323) (lf 14161584323)) (lf 15906726061) (lf 3416479)) (node (node (lf 10773348923200854310916) (lf 8634058128869695373398) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8707854107422429315212) (lf 5903624713299868942348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986798647) (lf 9150593952646429409308))) (node (node (node (lf 81000834017446539126980612) (lf 15301853284) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124835161333678096) (lf 1103473178103300116) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 122610245066955) (lf 3293463)) (node (node (lf 152837888065566) (lf 954863182198341686) (lf 152837888065566) (lf 152837888065566)) (node (lf 105015911276715) (lf 1103478676735262756) (lf 105015911276715) (lf 105015911276715)) (lf 9003056068993060733092) (lf 3195211)) (node (node (lf 6375612447) (lf 119855223881792) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311491) (lf 1103489673596534846) (lf 125907840311491) (lf 125907840311491)) (lf 69826438291503) (lf 981886982677020730)) (node (node (lf 1324114369164197927) (lf 1117015861346893920) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 14698586323) (lf 7969732107153134878732) (lf 14698586323) (lf 14698586323)) (lf 1121531563521802424) (lf 100067638165556))))))
set_option maxRecDepth 524288 in
private def p27675 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21be238886e99cf00c40578cd780ae0274673864e8feb084403682130fea332c0df818f0326065c0bb860f0c1609541198b7d19ae01b430386050166229c67d8ae699af181c3028cd7114e34ee6548ae699af09ac0348cd70d7618f433186ad043634dc1a588a10afa027269bcb7707ca027266bc26b00da181c30282770696229c67d8b709997063c0c9819702ee182459d8ab316962b541328067019e0f940598b9f813a199c322867b1a6e0ce25bec2c904092a8e3a28688914f09ac03486070c0a0f8c2a288a704361abc3208665013a02cc553847115d91fd666582030d3b009c1ca43c58c0a1fdc3fe85790fe9084e30486050d390846307860b0c121814108821300da34ec69f83c504aa1a760e5822e878b182419c82110462084c69d8b1904822d440df8d3f1a822df415a8d1f15ea05ec6a280f90cee18f434e8aa30cf2190431f806900da351c1e2803119ad0f16303860503be004c2758351078a2ebc1a9838b173d2a8e015804903ba0a945514d47837e01a41ed83d1173e2ebc01f83530025351606480cf1a2e2b226a0c60905920ce269fc6091a7e05dc19d4d3f966e18246a08b671a8a0cec108821304822d4413380690c12065c5e08ce1013a199c32286a51a7d35161098d1f15ea02bc51e8d43808231fa324c6490cfa03e26a0cd3b16322cdc0de821300da0844307860b0c1218141398255045e008c68b8ac900ce350c6a080b31a3e2bd26a1c21300da336c67080a5032e2f026a0c2610c120274333864506721a9415a81f89a77084c1088609048a092c5a88b6700d2097c67b8177032e063c5e08af519c202cc04e86670c8a1a9469d8b371a7f33b469ec2b5067134ee67b8177042608441228b5100d2092c5b3825f032e2f04670818f15ea02cc04e86670c8a19ec0c98ac9019e070c69cc2051a6f0ad407c4d099a121a8a0f9c60703e633aa69ac5c50b720b5c6654d31830203e268cc1551a491f960178056842f1d6c35142138426028c67b421394e2347c57a80ab00ca183c3068d3116a2084c67b819703262f0456481710292033c670817b0c0a346404e8267166e081415a80f90cee19e431e86410d2a1a140d4812b0252129410b87e4842733dc53882111a3e2bd40118d17159205246988b510c1e182c12d81c3166e099c01380ab02f601943038605032e0f1c5e08baf19c2033c23882129a671d743424d3194e208446978d1f15ea02ac0bd8065046218243038605047a08bc58c8023004e00dc68b8ac9029201ec32c863d0d060cec0cb83c717822ebc0678471025534be307860b0c12181412c825d1a5b01c46964cdb8c12336a696c1c5045d07ce67081f28423347c10847038eba1992109c12b0d0a1904332809c842333c467f8b5100d22bd40bd8cf70142028c0cb819317822b246708ce5019e084405580af14e228f4020808907920f441ed8baf173e11c41a9812b07661a243a287028423033c03486090c0e181468c809d0422084c4a78129128a1a0c252863d1a571a540d44d19819e3462694c09d19ce1a52693c04100c1349630486071a4701bc09f4ce599ca05240368a709a4302841414d1f8c1234760c7833a9a2307046884d1b819e027468cc6630cca199c31e86410c8a1a54342867b035204ac25180fa9a2f064c6674d158006015a689c0cf1a2303e40fc8d0f8cfa1d143534d0d81f2015c685c6771a131d6c32742e985d2332a683c6971a0b1d743384d0385d207b2680c7610e9933fe304860519fb01c41154cfb87a20f0a67cc073078d33de304833a99eb19fc0e081f919e719343544cf18ffa18b43f54cef8d520274326866a83e731f45e041ed83da00640f94ced838207e2675c27719d3027435d8ce78eb6198a672c145028e05245518a7119c701240424ce18c0e18141f08cdf99522eba3f8ccdd16311fbe30385c30b721ff43f884a9094a1fbc3f98461087d33760e1820499b7028419d4cd98c66228266bcc7f1479335600d802703d5334e0238c7e99a302d40304ccf8c12181c666c06f0285332e3048338997b32f436b4cc98ba6116c2ff4cc7839a073c2e64cc5824a053a661c0df023133060e480288d9f1d843674cbf8ba60ff422e849d01de108a65ec7610d8932ee1fd84148ea30fb4052471f8ea216b2386c7590e191b6e38f872f0db51c663b087189973173c29c85fa996f030c14147138ec21c4a65ac68f0d8f1d643634cb3888a0fe42094cb1802e00941c44caf80e207141144cad838a090c1134cab86c60efa654c07306c60f1a653c27b194b1a8c3ad86ba86171824188830a9947182418546df8eb61b7a650c3950bd20e4a64fc7450cf932761ca850f8a16143c2e641c9838e07242e64c9b8bd20e5264cc0730c0a0f1a64bc5bb0b8e10fa391c75b0e45227e44f83111259180e2e78602992b133c1fa4c938c0a18244a74c91817e0182647c0c3050d0efe03983be927f16e421f893e991b134c30e4c8b89961872644c3f5190f028425f4c85946211c451b493f8c0a182449f4c83887e17a464041e980e60d740f44c8186b60e5263fc0c100c131f60c884cf097d07a61e783be83c707a40f1802898f7127c18c861c98f3127c30e47338ebe1cca63bc519121931d606d813c880710042018028921b072c106481b88961134486481798ea0b8c40d844b102d31d6418844b1069) (q (ReplayFast.packedGroup 6 0x36ae316883a8e171d7c3854da9851a0aa26d3c28d05f136961e38b829b4708bc5a04c938c0a18244838da3192522b630286091b4922763028609113622b4191889c9b4b241c494491b8c0a182467681f919b62aca483c605120e0c7c195898e920f181448d8323120d280631b8a009b470c9c47b4da184fe164c2c44d9f851a0a9a6cecd7d1705363e5c183e3171d35b603786050c1208aa6a4c193067d016e1cf803300b535160c68d1899b301bc303860919b1338e03786070c1200b40178a5f151e33660698159028132f6147832b05f129d605b8d448ff318142cc858c8ce319c43ae865085d309cc17482110c8a1ff43fc8a74994f2acc2a28ac0990b32145074a758c4e1fea174c2e90c0a164428c8d34915f097c1308b1a8f530f846c3476381a6345a174c27305d2229c68f860f0c1a18146538cf70326065c2c8876302de03bc08684d70fda1fec3f787f308a22eca3b1c7a90ec61fa44578a7502921fbc5764a758fde2b12457c7ef14d51fa605080a319c51d8e28c8ad1155e051c54043c5878a1d8c520814714891d8e0a6814914e90f1653c8aa702962922174c60f0c1a16c42e183c51a3e22bc08a810908460ba46538cf70142064c0b78d650f521d8c05687ab816629223b1ccff0fda1d8c3f480e115091ea63d586270f51329e30482eb067122be1e28d1f0c120cec6bd819719fe1d8c3f78b4a8ec7098430285910b1a14142c98ca715e11af615681ea878b0f1408786bd078a22bc0bb8ccf004a01bc3038cbd042233fc30287630a8a0f1c0bd8ae6997b18143fb48af821e35e231ec28d19790f1630287f70d7a084467f863d078a1d8e0bd8ad48c7b1af4049808d042233fc1e2863d1a910f1613081f50c0e18142a283c50ffa14142b88ca91ad91af6457821104c2181c30287f70ec615c42be8ca919d2363c35e80b3021e33626c6c6091a7933662a28ae68e07027438186ae8d5b1d6c35648af8c120ce41758cd9115d35de6c68d7714a9366e1f18d7d1a8629926ccc02d00ad365e303860519522d1a6cac02d00f9364e3ab86a49b2302c40568a069b1f02c435e854514611fe630285c10b721ff41e287f70a3a14e42b887f89b1b08e411a8afc9b0b1a645cfc7570ca5229e32280631b02181c5cf817b0312361456840638c121814031806700d22abc58d8193114d36060598d8115a12e7e3228d7f042236241328609173d362e0a281a69b13181c30283e31b0f32a45954d8598fa2cca6c1c09d1aae04026c0c0b1021e286a6bfc0c9019e35fa65ec2a7197a0be236bc7610dad35fe68b8aae9afb181c3028ca89af702cc0588a128d7b33fc05980b115aa19060878a1e8c7b33fc0c98ccf01a62a14692814504ca18243028d190672295415a803500f6196432d863d0c821a8c35e81ff04f615bc2ba88ac9af305ec0c08aa693bf10bc4ef4d7784662932680c75d0cb533a6674827a8e6316b468087308c3f187c4f84d75817635ce02580849ae30ad419f4d6f8eba1aba6aacd550d4935b65958a3115e202c46534d6b82f2052404e807d1ad3198c3ad86589acf02b411c827a9acb01b402080849ab7183c3068041008605ca67dc6670139336e0dd822e95e307040fd4add80da181c3028cfa914f333c011822e910b346456c47f58c0e18141f187a399522d6a322c7f51a5e33fc10886090c8a295468e87a28f4b03240678d1715651e8e59d80ad00ca09943048ad5067605dc0cb81931696336c559464584221fd43d28d2f0c1e1834304806904d62b7468f833906760ad40bb8197032605c444282350f460f9405682350c891e8e5768ac515e205243d1464584d601a404e86670c8a19ec303860501f2003406788a719522b02442ca4914d6291405983e51ab5209e4428215104d358e0228c7e9ac3015c00180f88d871b0c04e4d5f808a018256ec2110fea182452c8d1d15b935763038c7c9ab7033c3244d598cf603e268dc07301492b7613580690c122b6419d80ab02ee065c0c98b6319b62ad23d2cd2f19fe183c30686090c0e18141648d1f067e08140518177032e064c01381bb038605c41e38add15b22ad452c8b0116762d8c5ad814908e208dc3d24add9a962b7468d88a7046608d45264d1b84ca2b9c5328ac1174e02cc66dc14907ca346a56ec60f0c1a05c43038a5515fa2acc56a8b47169608e40a484710f491fd63fa81c316fa1fd4108860919b633dc0bb81970326063c19c82b515b9354e6ab809c8c93192404e4d4f8eae19ea56ec06d0426070c02582071aa6144456e4af195da0d2c5bb4add9a96182c30386050b4a32a456e8d3706962b545788ae70b2a353a69bc605107621042b8883c95bb099456e8ab9019e02cc07c8d371aaf19ec6aac7570ccd192632486689aa7352c56c8ab516762d8c13580cf07ca03e433d86450cce02740578d5180c2288a361c66b04fa193632686c29a9f15144424d4d84ca33aa6a5c06700d22aca3fac6090fea0cea6a4c18115653516036816119c51b4e15282e701f21b4c665c75b0ced1fd6307860b00da084c12a8211014205dc0cb8193031e332c034826b0fea2c045558acd162602cc1f28d1b14fb01b40a28147010a012453e47f5842201b41098ccb04d601a40c78193032e05dc050860f0c16095430386050fea2b6455a8b6307ca339c511804101120f445ad8d3f8a8a) (ReplayFast.packedGroup 6 0x66c04a8171028a02bc0bb8aaf00ce033c6eb867d0cf61d143ab86690d0e04a4095820d15ba2caa106c06702ee17142dc84711666065c16d8b2519260c841d7809c812b05dc05186070b8a16e43028609032606540c68095041a29e416d8d45164a2ccc5688e1b1c3a2c6c6b6822f0462008c0138141078e0514595806b1ab20d147018b1d1c02379c3a28a510cbe01ea6acce1b1a8a069c6e5869b01961d14540865f19b201ec5284a798c0a378c7128d591c3229e26acc06900ca01ac52a8ce395ba2d1a53ccde3041a06340c9817719c62d0456a80af1bf202743338a790eae000c6ac4df99bc61814138826316a236bc59d4a79831a378c56a80af03262d0410681770142028c30386090cc6199c3ad87570cb21a5433d80f91bf203241a28141167605141418a79046201ea671ce13041a064c0bb8dff0006338c07c82691aa537fe709820d032605dc05186070c1237fc0a08023019203e433e87450cd20274134826b040e14645c74e13831a01540578d7b0152384c56c4dff831a01547158dff032638ac71881451c4a08346d5818d02ee027433186670cd229e43ad87570e8a38a434a867b0dca08d410a80ff15b22d540d484a7066538c6134825f16a938ae0a2819302ee18147158e1314f20274134826b1c5f36bc5c74a79841a06340bb86630cce1d6c3ab86950cf603e40658a791bf238b631c81a894f3292466c8a789c2736ac0c68605015e292456e8e1315cd38ae0a2818d1c5208c409f4e29815208340c9817700f6197432d87570eba19ec33280ff013a10ac134826b171e389e28c83969c4b378c106818d032a064c0bb80a10146181c3048b8915da2d2c057806904d2389404e86630cce1d6c3ab86590d2a19ec6fc80f9068a032400180cb16c6050454d8283028a3364118807b14d538960ca86070c0a388a106c095031a06540c981770c0e181415a820d16662e245768de3169601a41348cdd1626339c711ce1f1c4332a45d34e1f8c0a0f8c7058bc0864b15145d3420d812a06340c981770146181c3028609041a35145928ad10f52386c70e8b1b1ada08bc1188023004e05041e38145165601ac192875d0cb601ec5288de7163a0d141318cea864b199434b809d064a069a70ec0951c361ea40c98b251a8a05dc034826919ad386e016802f14a2336454047a98c0e18143d4420d8c0a083470cc3e51c16338270bc0af00ad38561388b509c2715147024e1196820ae459f4e0f868a09fa703cb8305722dc2106c2b5041a381c66e86070c0a32a45864e0d9bc6337457e4e07841a378c15a818d032605dc05186070c0a081401383c715ce2e0c5a380691c0d08366f182b51b5606340c9817700d608342a28b4115aa09c466e8e0999ce2bf2106c2b51c12083428c87f1856a1fc2106c605041a16440e18b189c1301ac6f1818d032605dc3028e091c1714642c84e09971e2bd45a88e0784d2339a0fac0a10c4a16142c98286812b063402a81f5012a37fe0578d7b15b1025604a81771bfe34461368d0c99b7028c302860919da07e466d8ad49a1b358439586a903f200340028d0c83eb02540ca8177014618143048dff04da34440fa8d610e561aa467681f919b62d2a6b0c6570cfe3582688cdff04da02540c68177015e02a45248cd91bce29e456a80cb1a2107d66ff826d012a05dc30281f50e8a19a435381f903fe002c282809d0b2220661f28ce083eb37fc04a81930b8a16e40fa82db10323804703881e9aab35540ff4e07831a18143128e059b5e2bd240cc095032617142dc81f505b6181c40c4dff812a064c2e285b903ea0b6c0c6819502ee028c303860919c62b845c480af00ae193c32986550eb61d5c3a286770d32380407c80ff122a03242538dfe9c07181c3048915064623c2700c69b0cfa05dc05186070c1203e407f80c9094637fe0a08145035137f604e83310cd237ee3a286e49bf305dc05186070c1203e40d380c91bf137de0508dc2812b06340c980a30c0e181430482bf19c62b8405780570c9e19443ad875d0cc6196c6fb809504c2099c5aa8b411ada379c117823114be008c03d8df9828a05026fbc193031a2b840578195171205dc303860519522e0c03583e1013937d61f08d9c9be70afc5aa4df184ce070403486050cd21a9c04e82010a0a15ec2c88ce1178137be067818100d20bd415f81291bae37b66a786869bd7324c4944d2d8cd6086435ac72b0d692c063028609160234b459d4de99bd22b226f0c1c51bc137a617a8b508b37166c1434de780da18143048241045535a66b4809c9a8b02bc0548ad11a8a29426f2cb3b05ea2d526f1c07104253786302860900e208f41164ddf9b0a069a5bec1c316f9376e0548dda9bbb02bc0548ad9159a35cc5244ddb80f601646eccb9f0cb9375e06780f89bab0bd410c4dd3894627e26e8c0c31b9f063403780a49b9b01a410c4db19b62027209fc06f0c1e183430386090506028405c813f199e034c0ba4dcb815e05ec0d380f91b93353c34c4dc78e8a1aca6e2c4cd0979198635a872b0cc1370e2d182869b8302e412582829b7f14441cb4dbd81f2003410d4dbb8c52263a6b9c06d0172092c6b94db98d6a004c395864a9b6f353c07d4db58b72170c089843e9b67005c0208175028134a669481aa9b631d143344daf8b3a16326d5c6051b5622226d6c66b0139))) (q (q (ReplayFast.packedGroup 6 0x181c30283e31a7507ce0318245057a0d3c15f85c50b720c7416d86eb04da02c41aa81f3150224ec5e04a81857e2a04375493b80ce09b4304893b16960bd4409493b82ee028c30386050c1208bc115802704620f1c67583e3174d07ce13682bf01620d543758067012a05dc051893b064207cc31283e51bf907ce302860903e637a448dc23104550d5630285910b1a14142c9835503fd1bae136809502ee028c30288a712361a8c352875b0eae1aec37183310c4a2b242c68593041a2ad4058827e8643181c304832111e10d3e04a834f157a018c1608cdb057a1baa3afc54516811bae303860519522e0c238883286af098430285910b1a14142c981fb06ab329413f434f80c6025468f8d11154d0af60318095166a0b0415e8abd1a3e2a9a160c191032e2b8215ec063166a336c12286051a22344c15e826104de38bc6f942bd95c2344c15d8b6b05820af46d180cf06aa07ec354872b1afa2e0c1f08471069d0d562828db5072d0d3e03381770cd6192c345809d025602c40a28dff069e004c375835506ae1d3e3af874f0b59344e6d181771a261814130826f1c5e2d52688c24500c618143048d1f06720ad449d826104de381456c493b82ee24ea66dcb891a3e2bb259ac2450b8a16e418e82bf05b62cbe304881f16530c8c4094a81857e09b40bb81911277375c33e87450d4e336a479c7570cf6375a453cac503222a9a3fcc4d5087d0c8630488fd094a06c4479424580c6025430385c50b7218145578ad11a3e064416d8b2516660c8412287a98c0e1824701831f064e251a190c06315a206445998d1f164a17142dc82db012a2abc05186070c0a18241908b1b045e009c1e38b2b08e20ca63038609120625fc19589248643018c56881911666347c5928095155e181c302860905ea2494122c4711b0d018e1228d8d00c508363028dae80c70ca410682450642065c59987a91afe018c04a8aaf015e05dc3028dd71b9619f40a4874514a219a46f3809d163609ac6d78b36865309140cb820d06422ccc6bf80af02ee2c7469a88a70ff22cd4194805f00ae016c1d0802b005a00bc5948b2f14a22a041ed835b083a0e22194c64f0ca61d6c3ab86770d3203ec0d686070946129c43843219b1a0c82122c20d015e02540bb8329048a351449d8abd16aa033c6eb8dcb0cee05140a4875b1b2a297c32780591ae600c4583493b82ee0ca412280af1a210916194819b012a066410680af02ee2abc59280cf1bae24ec6e5867b14a205140a3875715021b8c3f48245163609a4580c2f506590ca60cd8095033208340578b01155e2c9449d8a51065205140a38a810fd2091404a8aaf164a2c6c17a8609104109161188de7048a2c7457c82631b8b00c413b8057173e1afa194c93b14a20254557820d015e05dc05186050c12069c2bd869b06520bd43a28b1b0d8208ac6f3823104ee2c7249dc095155e019c10680af02ee028c30286090292069c2bd869b05ea1d1458d865f045608c4016807a8af7033c033893b02510836304820d056a0ce42bd8b01857e2c046d18d95012a2af406780670336066405781770146181c3028dff00b2193c3ad863b0cee004c07d835108560f1c25e8b83098a37126ffc0a1014600ac016803314be37fc5c04dc5812a2af403380af02ee016432786530eb61d5c31d8699002606a41a98e011701368e05186050c1206ec0e08da29b2b066c04a81990c0e36545c0839d170e10dc6e24d95812a2af40678067015e05dc0508df101f619dc3ad86590d2a38040d484c507e20f241ed8d9514bd380605080a3028e05245478a5f009237fe1ed80869be310ac6fc4b01812a182415a8339057e2af4067819b033202bc0bb8607028a37c40d486990eae194c33d8b0101f610ac25e84cd170e0e745c08df986b60e4a6f8c60f0c1a066c04a81710c120ad419c82bf157a033c0cc81770c0e131425e842b01f619dc3ad864f160237c421b8b869be31314050839d07e20f6c5c04b01815e017a49dc6070d0e1a143ab875d0cf61a5c3e1c0fb035210ac26284bc8af7182410682b5067202bc0cd809502ee183c3068aaf164a019c06782b9063e0c9c590857b028a05bc09480ef021a1a1c342893b165e1d5c3ae867b0d2e03ec22181a88af7025455780a1014618243e1814702922a045288049021a021c59783db16520e7449a420d815e02540bb820d06422abc0338dd70cee19f43ad87450c9e19a42bd809d16022be46acc03100ad2c0605780a10146015c015802d14a235cc0428b1d048a22ba2bdc6070b8a16e430287a91666065c16d8b251c06324c1d78d86864302bc04a81771a8a0c8455a857b1556378455982671a1915ee057809502ee18140de8d0d1ac209bc3958ac90d522c02190c1771a8a0c840578dd70cee1d6c327857b1b3229626a2c0af04c234322bdc1771bae19f43a286a70cee1d6c32780af0c0a15ec686805704de00140188a79160307f4282859094f32d446f08b188af705dc6eb867d0e8a1acc353866900ce02bc05086050382099c04e82010a0a0a0c2c88231043608646f8857b05ea065c5c7420d841a183c306819b012a05c4190c1770642375c33b875b0c9e19f43a286a7015e05dc3028d0d00ae0984133826f000a00c458081fd1bce14142c88b50864302bc04a81771a1a09841338ab51bce2aca106c60f0c1a) (ReplayFast.packedGroup 6 0x49c0c781911b1a1f0c6a68d9d013a19a433587450e561b943a38a7d1952194c17a8827174e18941978333056a18dc10585050b09209e17a86050c12209a329cbc108e2337a093c06302ee181c3028de9032e2a543e18127163232a46888d8f05ea15ec3294b199bc6344469d47c38f8609a41358d11171d1f0e6f18b411a222aaa093ca95012a018c6f18d4b02ee0274332875d0d0a049c0678128824f37a454a8b130cce1d5c33d86630eb61a540cb81770c0e049c17a87c315c12c4e33387570cf6198c3ad8695032e018c6f18b4116262b5254acd1314fa2a54329c65315e92a560318de31a76026c0918125028a15cc04a8d4b02ee02840a3814916320f8c6be8a9514ca35cc3f48b0d046200c40df82190d621d5c321867b0026380607d83511bff10ac1c94b198292026c09181250c0a182466f8ce514e20ebc1d38231049624e410e8b191a8e1ac43ab86429a77365c1f18b509a2737a40cb80631bc6344c6ff8aab1a7537fe6f481971a2604940a2809500c6378c6a581770142028c3038605013a198c33286670eb61d743ab864f0d2a1a1435786ff0cf633846548dff15ea0b0457385770a8a0ed410e83c900f208c40458a489bff048c0928145032e05dc30380fb1bae10ac15a84bd098a06b46ff8e010a8a0d245c14e01812a018c6f18d4b043e324c0028d9500b137fe1a48b8e99c302540318de31a9605dc04e86670eae19ec331875b0d2a15cc5a08d9715aa2d446708dfd9ae638226f4c573012a018c6f18d4b02ee18246a68d9d033229f4108826b013a199c6dac7570cf634da6cec6070c0a083440c8e2299bf181c3028cde9b1b181c3028b89195211c45c14d4d9b2e11c45a54d3f8a8a2e0a69ec0cf025534ee5a0826b171d34de69e8dd69a07018c6f18095194f36ac6538ac8877315141dc4b13812a018c6f18ab302ee2c4a670c0631bc62b5404a8ab302ee183c3068a5502e205243ed8b4b1627375c2bd831f034d1f6e303862508e21f6a555c2691c2929f61068572929f10ac453c0cf01f519161608b89031e2bb22b9c0630ae6229c5aa8d110c89229e0318de30ae62cec04a8ab505ea181c302860919522d6c6888b67104f1514310894e8aef09a417a800f002204bc1d8821e8ae7018c3028e0b0ae602540318de30c0e1814322857705822af45c78b41171234fc6ce45778aee018c6f186451afe15cc04a86050c122aac32988a7154e2b5417a892f12521514413465387c6194a453c1910ae6018c3228de31afe15dc55580951a9605dc04e86630cd21d6c3a286bb0dca338431288a716960bd419682b519ba29f45894ce1812a018c6f18d4b0c8a35fc0bb809d0cd21d14372857706620ad419786630eb6193c2b98aab19c235647064ce1812a018c6f18d4b02ee36ac10a8d4c955702540318de31a9605dc57a8b511bd206445e08ce1013a198c334875b0e8a1aec372832d0fe229f611982768aef025403185730c8a0d1c2bb48278c0e181431287f7032234ea3fbc6070c0a3882329c6070c0a24ec1f281911c4115de6f186070c0a0b0455e8b8f16822e246ce854508e218b44f8457380c6378c051860f0c0e182c30286530b1a19144138a7d0ae60d145c78b410b2a2e342bb802703860f1c12a8b830a8a1fda2bbc89d00c515ce32980630c0a1634322860f104e29f46f18d7f012a182c30485770ae62b245a8889704aa070c0318de3012a37a45648177040a0ad419688f30dc515ce04a80631bc6352c0bb85728aef02540318de31a9605dc5c7857399d618142b98577131d29f6302858d04ea29f469b8b8e94fb09d4304882104ea18142c6809500c6378c69b8de8904f018c30286530b1a19146f180950c0e182453e8827132625ec495898d042a2acc5a08127024a0cac6e548279bc618143048345104e2d0253ec0631bc61814329858d0c8a35fc04a817714fa352c30286090d86264c495898d0afa37a45c74a7d868a2e3c53e83e31b3929f604a80631bc6352c0bb8ce88ca7018c6f1860f0c16344c32285a51afe194c12a8a4d8386227628882068ca7164c0cd809500c6378c6a581770c1e18343298199149a01d4016817114fa08d444e8abd1b2a05246ed489d8c120d1444b889d0d8622842be8ac894fb183c306819b012a01d40b880631bc605dc5598b4102920d14067857b1b960cac3e846538062015c32987570d7e09ec7078233168129360cd80631bc602540bb80a10332340c5838aab149a29f457e82f50af5340e03185c50b72070c10382050a6a340c16a4d878cc6027244bc34505ea225a6bfce3104c62d0269ac09d19d2198c3ad86bb1c1e2d041198b069a27018c688c6051c1533d6058859d15b12d962868b6499df33bc1378271164933be59b826d171d336e1a2897e966b11c45ad4a81872e0fd4375c5a30a390c860bb86070c0a0c8430f8d3f1705187e31282f506920cba190c6070c0a18241908ae0869f15144a2432195ce0af617a854508e22512122ccef03f507ce2a2861e80c717142dc8063048a0af41a7831d057e0b6c37581f3166a02a454082bf04da0c7404a817703320c845b18a6b1bce375c67a8b4a8643033c15f826d01461814304832105ea32940ff81f90a0a06ec2c8822f16a218944854ca582ee1aa4352872b0eae19fc3718101066212a41944b35857e09b40bb8d0c9277)) (q (ReplayFast.packedGroup 6 0x27433487450dca0cba30fc0af1a3e2b9a2b9cb470c120bd43128783014a031c322434780c611c45d78819030a019c33680b101522d6c6f38a64865f001c304857304d6061430482f50c4a187c3c1832f15ce0294061834716b519b6302860900e2084c1178b2b004e06ec1378245012b14141ca4063800e018c30280950b19018e3368ba700c6019c00386050b1a16745b1804b1696060412f80b10c0a16442828d111666070457882450d4a0ebc3ab86b1043d1af635d86bc8ef302c40548a588d7b0d1c13f466d88e2001c30286090cda163404a85728cdb11c403180070c0a16342ce804b0d7a025400386050b1a16740258645014a2d6c307860b0c1219b235ec4711b2d19b60368a6504b208d43bc464596b62d1c307860b0c12031405d8ae70b0b299412c8127846a225a04ac6070c0a049a025c60f0c1618143048071045608bc05281c50095018e04a80070c12018c19d8b88812b001c30386050b1a0254093c073024e0f0a04ac09508e2001c304857386762e0a031c0070c1e182c302860905ea018c5a5412787d6029204ac0070c1e182c302860905ea3534031c071045608bc0e2858d014a1674025c0bb04b9001e3028095000e02c4054804b156a291456e8daf1a05012e03186070c0a1824025818f032235f40938d110ae616145c48ba717820bd41a745858ae6049c6be804b031e181c30286090b0a25144a386450c4a34fa322c1270c12181c2c2894700c634440258645127a10bc2538bb909aa250a322c177012a018c6f18d4b024e012c0c785731a2219b434387570cf6253a2c2c57300c634440938d7d009606440c786070b7218142e182f5171e2e0c2a28585087e277c5c345858096063c0318007016234442b982f5171e02a46be8b830a8a297c6f18de5024e0284303860509aa26bc1f883f507b6168c5c0839f171915ce0318d11024e012c0c8818f1bc6181c5a08b4b16a218942b989b107260e5c1ad8511168a0e7c5a7457380c6001c6888de316a2012c0c78b4103222d2c31280cf024e02440bb842b096a36dc3934127800e02a46be804b0322063c05880631bc616e430485c31b1a353417a81270ca615cc5d386250b0a10fc5d1842f12811616025819100c6001c05880a9024e194c0c78d8d1afa15cc5d3862514ca2d6c6f18d4d05ea028430484d5126a0fc41fa83db0b462e4c1cf8baa8ae7012c0c88063000e02c405481270ca6378c6a6818f1b1a0bd42e285b90c0a18242e184710a8a15cc5d9893f036224a44a48c9308960b54175894c8ae7001c0c880a914d602c45b180a10c0a182426a893307e20fd41ed85a317320e7c5de41278c0a049c2c641f3969629542388ce2824f167452c8b6315ba2cd2025c007015202bc0318de30c0e181456a8a4915ba2b9c0938af50a8a012c18e886f0c89012e00380af0152292456e8ae700c6378c56a812715ea151430386050c122b8402582f506a6251457283ab07b624e2025c007015e02a45248add15ce018c6f18ad5024e2bd42a280b115b2023c04a8d4b0c1e18342e285b915c20bd406781f31bba2b340b781c30496012c66e86bd05a907ce01881bf1b72087a093c007015e181467a858c800f018c3038605000e32a46888d02800f15cc04a80631bc6352c0bb8127000e063c0c887c31b3a027433286690eba1d1434287291a2218143038ca90b0a19b4067812f05ea2e240f98b828cdb15ec5c745858c0e2d045a58b510c4a12c431c897e8af7033c17a812e800f049c04a80631bc6352c0bb86070c0a18242c281970f8629f40038ca90cda34f4342875d0cca02746c782f5128e25142bd857d15e919b603181970f8602546f18d4b02ee34ec589809c800f29f42c28197024e02540318de31a9605dc30386050c1205143d280071952363c06782f5128e2514097857d0d0e2bd466f875702920ea4321867b14e2375c49b8d470fe1001e0a287a514fa018c2c281970f86049c04a8de31a9605dc05086070c0a027433186650eb61d7432786850d5e1bfc3368ca9019e04bc17a8ae1170636541dc800700b12a562bb83b88f4b29f40318585032e1f0c6f18d3b19c11616093809500c6378c6a581770c1229f42c287c3042209ac3d28a95025636d43434a9580c6378c2c28a7d0f8608441358ad50ae605dc3048145029229546b98afd0062015c327875b0cee34da2c2ca7d00c615cc6ce8127012a378c6a58177013a19943ae86850b0a084469e80cf0c0a181c6548573152a02540318de31a9605dc04e86670eae19ec332875d0dfe049c5868ae71c020ee2586c6050c0e32a40a2809500c6378c6a58177013a199c3ab867b0cca1d7437f81270ae6052407d842b19ca0ee45328d7319ce2c32672c35107252a560a2809500c6378c6a5817715aa05246fe8a548b0b19a43a287290cca1d7437f86af0d0a352c0bb80a10c0e18142c2812d0256003c54a82f5171e32a41dc8b82952b19a43a287290cca1d7437f8b411b2e2d2c5a883b30c4a0f2425884c507e116160bb80a10146181c30281450b0a19b454a8ae11952051c0a48b83151e297c2a28049076e0f240434a958c0e181430482f5128e251465483258c4a0c92336caf5171e339417a8231025e003410c45858c0e2d0456a8b4b16a2189425881a512fd0cce336809c824f15cc04a80631bc6352c0bb86070c0a) (ReplayFast.packedGroup 6 0x1994333875b0eba1d5c32786850dfe1a943bf878f164a08446548b8315e20ee428283530f4b32045c0478f929a019c03182f51a2a04ba3bfc325000e2cd419280070efe012c58d477f929a04b4677877f025a1e8c03180070c0e2d443d2834f0c4a1e3c05280c519b62b523bfc0710f461814304877e8f8708b41188ce88eff08bc3e1822a825b253419280670c0a2be4718809d0cc61d6c327812d164a07043f88589190216645c0805b171904b6033809d0cca1d7435786850f46018c303860905ea251c3bf812f025a00340a28219046208d41198897013a199c3ab86a50cc61d6c35d860519da1fc41938da095f30c940038af9166b012c5a04af9929a1e8c03180670b8a16e4131809d0cc61d6c35d8a950b2609fc16d87a8952b18142c6494d830605e453c8baa912f29446ba8af88f8706ec11888968f47048c192806300ce2d540c1894d16ce09c404e86650cce1d743ab86850d5e1bfc33d87a30f86378c54a8b3a8f872d540c18063000e2c743e18b630f1a2c660258b3a929b34441928b550306018c03380070c0e18242cb8b1d013a199c3ab867b00961f0c6f28b3516c524d617a82bf11e11e8e30386050f4524ce1158b40912f019c04e86670eae1a940318ceb03f20ad43d447c3800e181c261842b112d1e365aa8c9316cd0c9603180070c0e181419287c3163234444998211018e02943c7857d0f1924ce031800717791f0e3e1894d1a3e35745d547c3800e182419d83251bc6018c03380071a221f0c04e86670eae19ec3228933177a12d2322c211018e191449a4bbd8c0e18245de44b58c0e2d4425a8b409927181c30482f50c4a251a499cde300c6001c3038933069d2ef617a877f0c3d0d3e30386050c122d2c5e08ca905ea0d3c5d34bb99b9206b25d5c183030a2e225ccc64f00bd0c96003860906760c925c9cd55013924de1338cec864b0c940638063000e181c302820d042232a449acb83014a1d7e303860500e21d7c3c6432580c6001c30385c50b7218140c18325126e12fc10684c505b61ea449a8d89057e24542be8910926b181c49a8c7d0cee2bd43ad8ae4926f181c302820d10322f041f18e20864b060c0338325041a33bc49b4577898610ac197432580c6001c303820d064a2ccc59b84b58c4a031c3c780a4864b060c033820d19de027433487450e52018c30386050c1232a42bb84b505ea25141928946896b001c25a8b8f96962a060638b0c896b060c10680630b8216e431284b5096210ac26280c715011e0e0a487da8aef060c033809d0cca1d7437f86af0d0a018c30386090f06337c06382f5038215dc1d9877f025a08641e48079028a08c40458a70968b0bd459ac623128d2c3603880a4878701cc1e14add8502029225ac625096922be3128870874f297c6f38b4080c7001c3048063074e22bc057833b14f122be003860906762c344578de3074e181c3028b55195234446bf8d8f15b92c36457860700c6001c25f80551aba2c346a084cd023d2c364578d11000e19141d38d8f16192b9634a81ac915f048c457856d074e181c3028ae5162732a46c748af874e08440918063074e181c00384c3097e0834262842b00ce18145928b5514f232a402588af02f22e0c5a08add075e033c0e080fb0cee19f43ad87450d2a1acc0d48125043d2c363e18adc95cb33bc56ec0630c0e001c261842b159b019c067818114fb02746ab80fa94f3181c63e8ae0929b04846bc49398c0e32621d3c063000e0e9c05780b10152252449c894c93bf0afc4d7c54511ed25363038c7d149125263038c7d15b124f63038c7d15aa379c52443c796a2379c53843a79afa0f1c17a818300c6019c0038607098612fc21584c5074e033c07d86770cf61d6c3ab86950d0e04a463e8ae7035a05241a28a6516b624e6036861e8f0319b459543a780c60f1c49e8607000e12fc17a86050c120e9c1d789390f02250e1f480a492830b6c6f5493f868a24a249ec063078e09a40338183126d1fc62828244865f060c033832e878f1fc430380730c0a0f1c0138609045e0e946cb47f18306018c00386070d7a1fc449e83e31a7601c41098c7d1b120afc5738d450c3e2d6a49ec7f100c6060c1388067126f027433387570cf624d600386071267253c26148979be603fa437c1fb000a015a3d2c27100ce060c00386070f4a2c6a3f8c0630d7a0c7430385c50b7218143048b51175e01c41098b370fe20ebc16d8c7d1926033c15f8af511ee04946e547f196a201c41098b37063a33bc0c18067000e181c3d2c4c3019e0afc2158d828f07198c3ad864f1ab229e235ecd11000e060c106859700962c6c336c2bf1a19165e131826d16390eae30384c30856060c033804b16360cbe06782bf1b05018e303860519520cbc0038063014e02a4535806d0149018e1978ba700c62e24091c00719ed018e031832f1782048c6f188271695048e031832f17820f8c033818304e20274332875d0d5e2ccc0918b4b0a8a0bd40e0821e82470cbc0318bc107c6019c0c18271013a048c5b1859704e20274331875b0d79048e03886650eba18fc331875b0cb20cbc03386050c12379c115822f14d608c40dd802d068e01ec1d5812300251916039861f818e0292108c211171d0d1e016807e865f18143038ca900c611c45d78819030a019c0038347168e09ac2b98b830c3e)))) (q (q (ReplayFast.packedGroup 6 0x28c459582db057e0f1c5a3857b8af608ba1e3cbaf0b8216e4302860905ea23f447b85710af223e437588f4864b083467780770146183c30685c50b72181430482db064a06441e38de11bce08bc0b8857b00ce001c3038605143628f45098a17140e0afc1f18037029202ac3db8d6b075a1ed21e3c077064a06442e285b905b6083405086ff1a4e17142dc82db0c1e1834302860902e20f1c17a867d0f4715146f5467d8c122cdc57a8a71057e194e0a487b0878f2d4458d8a5515aa0afc0a486210f710c962e285b905b6083403b80a30c0a18241e3822f0af6001c3038a1b147a321451b82bf06490f1e1e382f50cfa194a1e3cb5116360afc1e346538c0e181430488f711e21514329478d800e183c3068a3d190a28dc5098c93143e379c0b887838f06281a343c2bf019e09b4303860905ea070447888fd040212a434386a88f0304240b7477b85ea26ba37fc007143e0bd437f457b817e15ea03bca8100ed15ee00c8060825b35a403f407780ee25340c38abc80ef352c003860f0b8a16e4305860505b60834653857b00ee28ac5c18b25042202fc2a2812d05762dac0878061008601140208d5b078a096c5838a5f046e1e9a3bcc0071456181c3028d8d00c2010c0208d5b078a1f5a096c0071456181c302860911ee244409287810f6d01de2e285b905b604b430386050c120bd403b8b2b175e070406782bf11fa23dc3128579174e080426186a908561a1e395867f020101de2e285b905b604b417a86ff017e01dc15f87788cfb1e3c1d8c471057e2cca03bc2f50c0e1814304877b11e223dc1d784710a8a0ec40678b3717820704261842b065e040433e867b0e8a1d5c32386b30d0e004c10c8129005601dc1188145010a29c23c0cd5b00c11de64138b368dff001c30286091436277c51e457b841a329c2e285b905b604b40038607143e2d045a38b1b16a202fc15f83e3078e130c215832f18fa2b540558d2714a90f1e3038b4b1a9a0c963128914842717142dc82db000e181c3048a1b1456321449a412f88e2001c3038609168a28aa096c12d04d2099c592412d84262d02091cb2b056e2dc2031c219001a07040978b2b08e22cca003c12300c6001c30386050c120c9455e806f028600946d283251b5604b45928de3168215146888210874f027433387570cf634e2096c325025a06240bd8a79171104b6096832516aa018c55e86070c1201bc003814301a62a3c3bc87e50c9e1d6c33b866304c201ac064809d01f60f8421584c317110c966be81870f460c946f183c70c0e182403780070286034c0648025025a1de455580550dfe2d1c03483a7013a20642bd8ba68dff1e8c1928de3078e181c304806f000e050c06980c9004a04b43bc8aab00aa01ac1d3809d07c20f8c5e0857b898631f421b8118874f199c3ab867b1bfe03ea192c187025a1e8c67787c30ef21e043d18cef025a1f0c6d586ff064a0edc1f083e3075e15ea192cd6d00d6181c304806f000e050c0648779013a198c333875b0eae193c33d83a7064a1e3470d80568f1b01ac04e86670eae1a94331875b0d7608c46d5827b0ade0afc0ff4325864a2c7237fc6070c1201bc00381430192009437f878c8f87018c56483c7156a2b04557806b07c6061c05880711b561814304809d0cce1d5c35282bf172607e42b781bb0f851fde1a281a68fe32d6c59d854516cd1e8e688812d0fe201bc0038d250c0e18240a180d30f451fd615f81008f47001c052860f0c1a1e8a3f8c59700c62ad455780b10f4b061c33647a3818a02ec0ba4779800e02bc05888850ef119167188d7f167504b6303860519520834003812d0c891e365a88b37030e0afc0e083a70cfa1d14353809504011bfe303860900de001c0a180c91b5601ac1f1854516360afc07c867d0e8a19a404e80af01522b5468c8a548c8b001c54083c6825b183c30686070c1204b21e3c063194d0e9e59b8325857e03e2109c26d163504b60378d250286034c05280b9018605d2031c123025a02c4057806304260c941d389490f1a2d8a1d3c06304260e9c0038644874f0c9417a80630c12181c411432580c604b40588213015e181c192894916aa2d9c4578b62864b04b405483a7025a02a4057893d04260f1c00380630c0e22bc5c74213825a02c403180070c0e18241068b1916aa0bd4411412d824604b419280630c0e181430482130dfe20641db87a305ea25144a3857d178231f457a834512491e8e09686ff0c0e181458946ff9a22084c09680990136001c30386ff1bea2c945c484c30856033c07d86770cfa1d6c3a2864f0d4e015c57880330a0a1e923bfc23511311bfe03186bd8b8a16e41a7c2db0f1d084e096832500c6181c2e285b90c0a0d3c40c83b70af60f8c69d807104261fdc63e893b19520b6c5c18329868a0ca22bdc60704222f0463e8af5068a20ca1dbc7f516cd0d3e192800700961af45a0412d82461e8c192806300ce181c302894d025a378c6bf809d0cca1d7434286af0dfe1dfc1a7857b042232a45c1875f0a8a0ee41db800f00220f24095821b028a08c411a8a5f0176022a2bdc94d00ce15ea1a7c77f129a019c3d18325025a378c6bf809d0cce1d5c33d8063000e181c3058b511682253c261834f0c4a36fc2d28b4f0b2a27ca3c7c7a906511dfe688812d929a018c03386070c0a04b4677809d0cc6) (q (ReplayFast.packedGroup 6 0xb6c45682bf11da242c17a857d0ae22d1c48d86c2842706ac051807700c617142dc86050c120b6c109822b04322b4457a82bf165e0d5a10cc2310b8a16e416d878f0b2e060c0338219068a02cc45683af19d508662e285b905b62c745b38df306920d5a109c5c50b720b6c2cb86050c12084c10c8ad115aa2bd415f877a84331e3c0c18067068a02cc45683af013a19a43a286e5043215141d58b1a8433060c59b8b51057e2c02109c6050c121fc46f28dea835701dc03185970306019c0038607035628c45ad8baf15ce0d140598213174e086403a84bf065e1a6c3a286691b36027210ccb5b15ce02cc033860f0c1a181c3028a6502e205243e887cb097e15f42628d2884272b9c5d7818300ce181c30488190c4a02744bf892f0cc604943ad8695034d06ae03b8063000e084c10c821f0356350c50943ab857e0d5e310890a8357165c0c180670c0e0d140598357166e36240d5809c86af02cc1a281830c0e12fc261842b065e1a643ab867b019e1fd2197c4c50359087e2cb860f0c1a181c0b884bf09861314215821f15a22bd449d8a49015a0cba10fc18300ce0d14059835714a2052410f43578306019c10f814914e20f8c197421f8c0e1814375421980c608646a180070c0e28f45098c85146e0d14312897e8433183c3068171043e183c306817104322bd457684710fb60b0408483c4843f0d1410f832514d60d560a486210fa1087e3038bc114e211c40a487c68433001c51e8a130f0628da109c597000e288c58e8ad9076e0c945b18d430c0e29640558576825f18ac3e84127800e18143048a3d143e284c2a282f5127d018e03b860f0c161814304806300e208ac11781c504ba049c05b80a50c16183c03b860500c601c4304822b045e071412e8127016e06ec2cb85c50b72164416d85051a4e06440038a1b190a28dc3d481fb019e0afc652412780ee181403180710c1208bc0dd8019009602840938061000e286c5098d7b068a0d5a093c019000e3542031c18300ee17142dc860500c61644282812716562d1c097819105b61a1c5d3412f800e28c40508ae71a4e04ba093c60500c616342c885c50b7218242e1812703220b6c10c821f05ea084c0888cb9087e06c43c7847107622ecc47d881b11dd087e05080071a4e287a10cc077075615ec3d8412780c6028403b85c50b720b6c093835505ea349c00386091436288c5098345057e23b2093c60f00ee17142dc86050b220b6c3c785050b2e060c033860d0c16182412c817106aa0bd4320821915a2049c528421995e2070435486a50e561d5c33586b1043e08641d782350f560272320c5c50b720b6c3048b1d15b237cc3298a5886ab165c59d8b1b15aa0d1405982bf06a90c9623886bc80c701dc00385c50b7218240318a3116b62d1c17a8325021e0b4c5b881230b0b0d044764325800e06865188ae71a8604be5a38b5b0c1e182c304858480c701dc30381a118fa19043d8857b025e0c943d882f5018a181c63e8597030611c4031875d0dc219f41a0810f16ed19f63038c7d03061bfa031c0670d0a1abc33e8062825f181c63e8007025e28da2bdc2f500ee165c0c180670c1e181c30586050c1209643bf857b046a02b444c889b08e20ebc599809d038234b23bfc0070c0e1824642877f140d1ec63038c7d0e07001c51183c716c519063038c7d07572d2c23882c103e7001c32041a180ee165c0c180670c0e181430481a116362c7456882f5068a02cc4948925075e11c404e8b330357198c25f875b098a2b920d0c0770b2e181c0f984bf098613142158703017606ac17a81a11a4e001c30386050c12284c6bd834512521edc49241a180ee07cc2cb8607098612fc262870303560bd421584cd15b22d7c35e83ab065e1ec40d08dee8f6318143048929075a24841ed83e716b2162448f839b16c90eae2e285b90c0a18241d789408357181c25f84c50b2e18143048b3b15aa0d1405986bd035624a41d783aa8357060c03385c50b7204940d5869b0e8a19a404e83af05b6241a381c42b0306019c307860d0c161814304825902e21ed417a81c10f861ec43eb8a49046a02b444d8219075e1c0a3ebc2f50f621814304834501661edc49447c385ea10ac30386050c122b6452c80ab02921f043df87b7875e0cba3dac18300ce181c3028b3b14aa2b540a480ad068a1bae0d587cb0f8e1a6c1d78db0869f19a404e41f380ee165c0c180670c0a182437581f305ea0d3c35e847115da0d140598929075e027433487450dca1bfe1d88b00869f17142dc8b6308e20d3a0f9c0750b8a16e459d8ad503e60ca616d83288dd7183c306860b0c1209640b886eb05ea1bfc3d8847115da049c53547b18c0e18244928899068a08d452446ff8c0e182456c8a5916c6052423887be8dd7181c59d8a5515aa2d2c0a4834508e21f1a33ec2311aca29d40a28a9b019a04a22bdca6b078f11c4192c10f058317142dc82d30f1d01de302860900ee028c160820d194e08bc00c800718fe283a160c0770146001c3028609064a28ac160857b16810b06192820d1b1e08446778077164a368c5c18007145605dc05085c50b72151416d83c70582349c0038a2b00ce297c055809d0cca1d7435780610436011411b8b06878f001c51586070c0a06646c689110576043c5b5432580ee028c00385c50b721814304820d064a) (ReplayFast.packedGroup 6 0x2b845aa817b0246042403580b304c22a3c0658115170e08346928195171237d4108c42f14f9083630680071456183c0d5ccd102e904fe0258007027e28c40918c7e827f012c2e285b905b6018c3c785971b5601ac1d78187027e028405381ab013904fe02580630b8a16e416d820d027d06ae03786070c1234940a181450192061c33186670eb61d5c34a867b01f20afc58e8ad11b021fda09fc78f1b560ebc035859700de001c30386091436288c6bd8a13057e061c1a2809d0cc6199c3ad87570d2a19ec0938a0b01a6362c0a04127819603e2031c04b1ba2012c0038063024e28aa031c063009604fc6d582050032008c66780a100c2018c6f181aa827f012c093813e841b048c030413f856a018c6f1804b000e28c45098a1f00d605f4134820d147a0f8c2a280c703e628dc312813f050e08c42c985830e861d243ab86e90cf61adc6de41f380de065430f4063809601bc303860900c606340a1802303e61814304822e83e7012c03186070c1201bc0c68143002e030c6d580610357001c5188a1f0a8a083451e40638096018c5c1800714562b8459285c50b720b6c037860f0c1a16c430386050c12170c0d58de7045e008c6678141032a05d45c4810902162dac5c385ff09ae10fc15d8817098e24620d5cdab1682151410682108343032c3694063809617142dc82db00c6049e6488123808601bc307860d0c0e18246d940639b5601bc00386070c0a182450d8a31142609b4035817d057e083451e83e30a8a287c6b68de11bce08bc1188a17140e008c0558037025a333c1d68195122a189451b404b8096378c0318d11194d01de15c881480c7048c025806300ee17142dc812705aa2d546f18b410c1e182c10281c3160e09546ae82330fde2e22093c1230356018a03bc007145601dc05e860f0c16378c65b8d2704b5048e0d082f5024e018c0f9810f0b8a16e430482d50f1e35740918b5b16e2381c2c241238c12048c40941f380c6012c6f18d11000e181c51e8c7d04310686031804b1bc6049c59d85c50b7207cc59f834105aa384440a41278096018c1068de30306049c0d0860f00ee182c65b825b0082030c03041a1800e28c44138a3c824f018c0258de3000e183c2d886070b8a16e43048a1f00ee2bf40878103019e38446eb8b3f055e0b54542867700760a943ad88b1116e19bc09280e280ef043c03b412388e20ae45bb40778b8a16e416a8cdc80c7012c6f180070c1e182c302806300ee28ac5c18b551682344410885450182018402180450082356c12a8d77078a1e9a03bc0630096378c00381a10096018c03b8127043a0bd40918c7e843b03046f18b3b16a22b541a28d2715aa183c306817106aa2952093cd110095048e30686070c16181430480430082356c02383c507be1efc3e083ad0f7901de6f18007144634440934063800e018c03b8123145501de031800700ee048c5184213803231fa03bc20d00c6012c03b8123817e18343058061002a006c02080470c3e0e4c1ef84bb07e101de6f18007147a209c50f40638096378c003806314562e0c5a080bf041a08442a2877880c7012c6f18063174e08345d781990ae5018e5d5804b1bc6352c1068aab0f1a02fc141823100c62f045a5854505ea048c10e82b511e61ac2031c47103322ef46f184b48097181c0318c7d00c6012c03b8ac5156a2abc55e85c50b72170c10982d315720b041a082b7121612a425289010ff22412109c007021e283a031c04b155e2b040358077157a165c55a8dab0c0a1824553817d068a02cc0318ca7159201c41f1809d0cc61d6c35d8ceb1c1e08c42b7822d03760912031cabd1b5617142dc8063075e0ca2031c06b00c6164c54a4063816605f41a286050c121b0c118806319fa2aca031c007141e08d46a18a448097181c0318b83009631f40038a2b017a2c9430785b10c0e17142dc8b8908e206ac1698b6b1abe040c58382af151e0a9415d88b68357001c0878a2a8097018c592807716aa09845c180670c0e2b840bc80b30096363c04e86630eb61a5435d81ab04262dac1a5827f0b260cbc644421396aa2b840598b2504c20274332875d0d5e08440038a2b0182087c0308b41002a084a10fc261000e28ac307860d0382151410d8231046a297c3c08d64835708445c1800714562e24238875f0356084e060860f0c1618143048d5f00c20064020825d045906ae0038a2b17062e2423880c104221d7c570817900ce2d540598b2504c2363c04e86690e8a1b945a083210149012e5aa8ae101662c94130800714561814304804b0182357c58381bd152a164c0d580a30b2214140fd86a30eb61aec13d8231046624ca0d5c0b302f2001c5158607097e130c262842b019e03ec33b875b0d2a1aec0d4827b028a05241188d6514bd012e570817900ce2e241f081ab0332012a0d5c007145603045aa80b304c2027433387570d4a2d040d58d5f1a6906ae13086050b2616242828af080c7181c0d58c7d00c5048e302860905ea1e8a031c1ab00c601dc00385c50b72084c5188b5b175e2e9c312810f05a62dc409183411215084e0d5806300ee001c2e285b904261c0c1928a371666043c1698b7706820adc1ab4219800e287c6428c93146d084e0038a3d078e2f020d5c06300ee165c0c180670b8a16e430286090356028c1098b2b16b62ebc57383450166))) (q (q (ReplayFast.packedGroup 6 0x13f2320c6410e390bee14682fa88f30fec23c47b1860235223d5c06b07c619a23d4c49109151e9e02680868f470ab402781f08f1f06040c38189185d1c1e06287068f1b06443c1c0c501491dee01a80ab0ef61e06093877f999619623bdc14d00f51de6131834506591d862ea85d103e11d7e27283b08ebb098c1a28dad013a0cb23adc041010d1d662b583de8eaf12041aa4755857203e234bc07b0d2e06a23a9c04700c11d36202848d096e121a379c55b0de51d2e09d8d2301b6121a3a4c42f02011d1e28985170b991d161b383650b991cd615f873488e70fec2394743894606a23a0c343056d1cfe136866c8e7b06f46ac8d0903f11cd60fc86a7193e050a071c0cd01c51cbe0638dc28e5b0164395cdd900f91ca62ae85008e3f332c695471789be13ea37fc33b067a0c4c37f4715808601822d0c5a10c391c3e2ce82868e0f133c0dc470385ea060c09446ff852e328a37ec19701491bee0cb861e8d2f340434b40e380760a9407146f7857615ba379c4df0a011bbe68781fe8ddb36140d446eb98e60f9463846e980c604aa373ce2d034d1b9607d8d0f0401086664f857a816f167c05b82188b3f167c30e46e1856a0bba36ec35b07111b56013838a8da707240f746cd8b9e1872361cccb0cdd1af63348d2a8d73104407246b781f637b409546af86b60e6212bc49b0c39094e12b861904a50cde17883368d271a4c32e46a986b60e2a352c35b07191a8e13d863704ed0d860b181650c390b061b0835f0b99094612882c08d43015c34fcd0b0add1a6e06283f08d272e7c02b421987ea08641f942d9926e1a9c64f856e85a30b442df82d883eb0f940fa412d80ca04b2348c17b19cd1a2664d843e8d0f01a46ea468584c6383a1dcc06b07711a0e0328dda824f05ec093467d82f603ea33dc17b1a890d1e03283468253019c094407f80ca01fa040c0650101086e034821a8257019c095407b80ca01ea1dac06b07690ece03583b280fb019403e46778eb21c7a2bbc7570aed19ae3ab86a08cd31d6c6c345718eb615c2333c75b0e8119963ad86fc8cc71bb436e465b8dda1b32329c6ed0d25192e397870e8c8f1cbc37d46458e5e1a421acc74b06b1190e3a5873e8c831d2c383463f8e961cd22bec7610af918ee37487488c471ba439e460b8dd21cb2300c6e90e2d17fe37486f68bfb1cac3a345fb8e8a1ca22e2c7450e2916c63a286d48b5b1d1434d45738eba15ca2cbc75d0de516363ae869e8b131d542d645858ea616b22bec74d0b590d6637783588027192c009457b8c8e004a2bbc643002515ce31f80128ae318ec00942b7815e0ada2b7c0cf1a61155e2f28cc88aab01c4656455381820fd22a8c0c519290226036808889fb174427e42b38baa0aca1e0c0730781153e3028550845f01c4117422780e2089a114c071045108b6038822c860f182418345038b9e17ea211c5d30845122630384888a0318142aa448b8c0e122a243c607090d021e0368086810b01b4042408b80da022a27dc5d109f513fe2e88502896b174427f44298ba21402213c5d3085110962e984248843174c21043c78ba6109a1e2c6050aa50ede3028556876318142a742b18baa0ac2157c5d5055d0ebe2e785fc8757173c30043578b9e17fa186c60906190c263048308860b1824182435580de31d209ec06f027904ee037813a828301bc0a0432f8bc632e2194c36307250c960228c90800f001c5114321800e287a169c007140d0b06127861c856f377c02b422b8aba187210fc6c90e961ae210ec0b10fc908661ee8c8c82db159c30e416b82da186c0b542158ad60952108c26301660d1413b41ab8d621d5c33d814383060afc6eb413f9b8e1a22091cd61013b1cac373407781623432031c75b0d05012e003860f0b8a16e4305860900c604fc16a8dab009628c45c18b5b16e2381c1a088ed00ee378c5a382150356350c12c40778b8a16e409f82d500c6012c5ad8b8316e20d040918b2a8097027402580071456181c304806f00ee06340a141ab8c12224c448832311290276025806300ee063404e86070c1201bc0a1c143002e31fa091c2bb102901de031813f00ee012c091822b0096048c037860f0c1a181c3048d250286034c0d540778b8a16e416a80071456288c513834100ed083603280ad047200dc03d413f80c6012c003813f021e28c4515809d80d606346928153028a34640038607144636445038a0b04c6061c01a820d00f6196c3ae8665013a0f8463e8a36841b001c11882351ada287a09fc0630096001c09f8de30c8a08345158b8315c22d540bd810900d602cc54780cb022a2e1c10c81951712087c10842198096001c10c8a2a841b018c02580070c1a16e42e1820d14622d6c5738109068a04545d1821d032a2e9c26b843f085e131c4b9421d800e28c410cc1230c1e0862106c063027e378c322804b041a048c084821d04570284030421f87c2387a10ec04b00c6183c6f18645041a048c10cc60d03563492106c06b000e288c6bd8a13030e0d141068a0b019608640ca8a3707c2027433186670eb61d5c34a867b035a03e407d82b509461e3a10cc00700d6181c6928145034e1a6434d87570e8a19ec33480fb013a10ac1f084c3146d08360038a1f1446183c3058cd901a6281c12c8ccf046a06544508623146d04fe031804b000e04fc5158b83164a) (ReplayFast.packedGroup 6 0x272264ac35d0781324e26e853509f932262c885a490ef0d8c1e047bf8c121efa292c52510ed277625389dc990b3214316862712f932164bf863313e931f6424863910552e0663e862d170131f64b8863313b531e663c89878c6218cc313898698f331e4316863913fd31e64ca862b13092d6e63c863316b531e6475862d119931d600d81f098e706bc0524c2f892e1b325e0c36b06ba13ea0e9c1d3038a13f25dec2df103d266e225845513352ece20485cc975f189c3e84bab84e204b25d3c5af0c392dde2e7862e93032604316863913f126064c5862b13012546316863312a127f65af88e596ee18b447249d993b225c4314896c93b318b431b89d89327264c4e9c62d0c72274a4c9c96b0c5625c24c1c9830c6e18e44fe4983932618ac31489829327264c31a898697472ddc472862d118d2e4e386841691c318dc31c88e0971f231c500c635119526364c6862d140126366dd898c971b0e140f3842897132a645468625154123a647486290c6e233a474c8e90c5a232a4fec9fd0c5a260a5c3c44f08a226ea5c1c1a5029d2e06313896e96ef18e431588ce96e307441174b6b839608ba4d4c44f08a2110c4d44b67831a06e25b2c19301492d8e227845111a92d7e4668b5b8c4e233a376c0af0dd919861f186608253098c094469781561a5a576c0b315d9253e308894e8d1701943454b59815e06a239ac26d0e6901de13080768187030c0dc4b3b80da2cea570c0cd15c12b4601b8ad09493174c524474983121d2240dc1b51035225606788948eab061c3aa468784d21a1a342c0b30d090ee61f183b88d0700b43414b1b832a2c6a572c03515c92d560cb833c922302ec488470783221c1a3dac5610f690d1e05483468f97156c3e540db832a036a511c31514451d5e0ca875696a319542d684c903512d3e31c82b6969710dc6fc4b478046005c0f84b4589be156c27e43b7876e153a5a0c0bb01150846119821095f3013c07b494195f2250460f4b3f892a108a296c5290a59210e425852d8a5a21f2240c37706ea210a06dc0db09012cee05a80a4966f343c07f4b35837a09b40fc475b816a1d6a0f7c1c503dd2cce1ff8488902706544094b2f8b9a0b04274c4e900512cae28683948fcb0c543f247938f261e740ec8794956b126418c8ab48e8305f43a0420983860822576c14d15d919ae32e866b03bd2c9624d83c688270fec2094b1d837a299258dc48302792c66268861c962705ec0598a7c960f07ac21447b1856a1ec2580c42b0cf92bf623783b295f305340a38bfa95eb0f440434af18b8e0e22576c23900f51e9613087a495cf061c39f4ae5829a02ac03e4ae1806a052c0724ad9856a03fa56ac2bf0cf51bb6376805695a308e403f4ac988c20fc2562c1bd03f12b060cd8116957b02c4130866914fa193c68a4a078c9e015a27bc1d90556281c27b4ab984ce2bc2349c693068d2ad62b2861c956705ec0d64aaf8ba617441c64aab89ba13f2553c02d19ad2a6e15f826d11092a562b1855907812a3e26c84f0950b15a430e48278632209a53cc30f0c3929d6249861c94e326bc6d447e58ad207943f282ae929f18544a74a6b803208123bcc17d0ef12996130824494bf0c441834a59837a09bc0fd470586ba0efa35ac0cd029604aa345c265015a33ea240c481199919861da85810bfa1c12094c2f5046a1a2c0948003001a1982345c68b15461ad432f8687000a01ea52ac31318f1198612f866094a3120c655471d8302033c0a386b68c87190c38e4a4987fa17b42e64a458a7a140a51ec4db09e128de0c78b0c9463186430b817102de012404445558aaa1bca3fac4fd09f6014c3fa4a2b863215ac0418258944f119c2e347ef8fde1ce2511c06d00e215a40f2825a943f11a41ab4a1b803e081250bc45f1289284e23583568b1316243258412941f161c2d24a0b8336053a503c63f0d91280e14582a893e7125422c87da93bf0aa44d7c65b0e21264629d8502929f1d8412d494d880a122a4a4c02d00b237641a349478c661e1e3138786928b17941ab494182962ff249fc5e508c60d5a49ec1cb040d24ee1cf893589de212a499c05b1253342c07c491b809a022242ac86310aa0dcc42241d183a2074c2e649198386081a488c7f70632021a483c3c119f2124440b490580d60f84334418b84da062c67d4901832623e6180813a91ef030c47ac18f014923ce2d1828491e3064405248ef847a22c60e282268c5f18bc45886290c5a2642458ca030c6e2652317c62f0c4e18cc4c9455d961a02940378ca2876f0edc2ae83be915f11c41d94661846a01ec3308dcc915b146410446b9807a1ae22c1c5450b05226e6548cab0aba153a338c39d082219c402c48998196033c5ee46718ce2039244bc3530ae6194244ac181025237b407d48938bd61732448c437072d22160bd8d5301fd209e24f808302e9208e17682b089e71364279481b88d6126426b4819892a108240bc4050911204e069813a8ff3156430e438f86c60e521c3c38700360e3a3fbc0bb01111fd61ae83888fe3140c2dd84fc8f6b14ec3da47ef8cb60a9a3f2c5c90851171e24783ff084510961fe842486bf171c27e84fb00a60d7c1c447db87fa108a3ebc5ed05a91f2e26f83b08f87138c01447c189c6138401447bf862218723dec0ef0845054607081508f6f08942a747b589be)) (q (ReplayFast.packedGroup 6 0x27cc24a845900a2108217bc32b051e0bda69ec4e51a791a8e11c80ad1b261afc3514dd18b0e1d7a6e4c6150c2605ba6e3c26d03fd370e24d84269b7b031426b4dbb88ca140a6dccdb9154a05345214db98296051c5234db7872636d600d80609b672fc46068149181d36c600b8060909f21f4427880e8a53214443e8529111519ae01b82390cd62b4250dca1b014936be01880589b5b16b43604dab80420e2a6d2c02d00f5368e0e882269b43331c6a64d9d805a01626cdc0a107e5365e14782f89b2b065409d4bf980d2019c5fc4d91804e009415082c0977305ec5dc80f89b1f052401b807c9b1b01140f881eb0ad213ea6c5c1cb040936261b183989b0f03845014d8188b6140a6bfc5cb0b7e10fa392c4af025634cc3924d7b80a633fa36dc6db08e91e0e0c6806f0f0515ee1a9803f0af535e601780cd028e02bc0958d4100b135de0c4842f1a7535d6066817902551cb61ce83cb0e592d66263817f16b119c601786709ae7060407d47818f022b92599c0bb07a2021c00d83be8e17123c59946f98e161be26b5c31f1b4d1ef624e87bc88670fe42194ceb8f6e089467547b78abe1eda6b4c519040d2bb601a8aec80ef0aec03b4d578bca355a69ec5591a791d6604187588477127411d4b8d8ad62e3259dc19716752b460568ad085a7123416944e38ad2138a158c30f056135962f382eb142507d613881f48ebb05f43ae4d5d82f634ea437c6a70caa21ba6adc3e70b0e0f02273c4e70725355e22f85029aab03846d44d53862a18726a8c05107112cfe2338b3e9a9b2f2c616873f184922de036807307bd17c62f8890b05c2233a171c2e3116e23126a5cccd0b961f5a45bc2e112050b8e17282e3116d352648e899505be23aa05ac0b50111351e270838109f504a605681289a8b13fc27e84e1071117c617182e5117511262f884489a3f347c0254d419a661942271c4e303c213f2656c13701d205ca40bc0ef036a119c26b816b01b6108a174c88f195a189c44742d3896e205a003c00705d20b4a513c0ef144d34f62c3854e976717a45d94cff80e634f2183c197060d2c1e58383c0941f014c27d43218ac214d450742e999fe0ba411a832085630a441584d3f81420fc23b1c17102ea01bc67480d30ec601440258d3d86ba00a269dc0cb01f5345e05781a699d3009c0118d17127324e40254b2986d20efa4cdcc29068a307a490c91f06e22482099c133091104c60988335035e0662496c85110ca113c43948fb91f624b2454c82b05ca200a193c32716522052404c8091061201e4cd8806852b17b45d9429385260a540144299853233a2451c8a31152113c4524ce9853600a2193c32706562082404c2e5101124b6496832b1211207640e880a911f2044674888e9a7317b4204829b0b9934de31588349a6b17b416b48d591aa25844b7844f1309235646a845308a2256a698c99512c6114c4b848fb864e0c8c47d4c7381aa035c2e64bbd8abe181430e499d832213020d9c1b318e51d6624f875892ef124c243497390222ef4420481d92e620d23ffc7ff103a203a46cc4990c391ffe4ce87fe889b258c22689768be323642f882e1089134b631688ea9393028419e484f83b21fea2aec3ed0ab9149e2958527109d26fe1bb89c892bf26fc316895e938327043168960922718b441746438c5a20ca2a3c5470c8611da274c5e90b9a139c27445ab8b5611d233bc97d05be244a2edc28b0bb619da695c719139934a633286588fdf178c3f74d27935e105a386c70d0d89349631688748bf70d3c2fd84ae8557116c3ed423b81de11a4211421f83b208ec10f82aa9a330dd4209c41313990a9e0ec82a69a2b116c1974d138e8a0e62688c9650c5a27124f5c63713d5324e1fc85888e1b1c6423a44138e361c342094b63831e33ba25ac4dd096927962b08c92939b0fec23a49cb8032009c1c448938ba2137444949b5938a0dc44db48e386fe10a246cc2e511fd1ffe3ff82e3100123564da896a91a3234446a88e3089e2362468c9cb16c6115446849cb91a6114c46b49b588aa25524d4c99d103b207416f883e933b0b94170881493370b94417497385ca21ca45ac09f07e9112646c88c305c622d214fc4491352266c14f4449933a25cc224499d93962744226899c889326d422289e4853f273422489a2853b0a7414f80289a1309b439e4d0799f20f7a681c0e51a0e06a21e6c3ad079933f61fe845b08410dae1b584fa965f1824014829d165d33de024808499eb15943df49dd894a2772677c061023d33b61148ca293c312a44f04ceb8b920c12674c2e51081339e028838a99cb18e43ef4ce38ac2137429a84fa914325a403c88a099c317a42e64b078ac22c1a14bc297061925ce319844712e529563048a5499bf270431589b499b7014c1c64cd985ca20da1f4c3e90109277e4ef84189937326c39b4cd188d60cba667c8010c5a20423e1c28b0bbe15f21c2c4ff09fa0e143e142a785160a9a4c8c4630bca140a3f0c5e5132104be3f0812f0f911f8631686390fc1282e3228a0a999b17b421f47ef8a720eba27ac1d909b20a2c16f87ef09e92c1e013801b160d3326063828291cf239c31588de960f0dac1ae8b06993303845d7cc990c662eba65ccca7111e32b6316883e994f18cc3138840994b16ac20b4c9b8c96106264cc7e70c5a1f3a4e4c9670c5a) (ReplayFast.packedGroup 6 0x2c340c986a1158d00d601a82a5147100d62e785d5006a0bbc3ff82a5144900d615a839b0ede17442d985af0b9e174c2ea856504620a94519859d0c3e05dc7178a050f3a0ca41cb846d07260ec4517851d099a06c401380250036253c11783cb03e204c401a80f7141138be51d85d10b6609041258a1d0a9e28542778d99145e151443c4d9987a221da5d5c5cf0baa0bbc3ff8b7893af05dc2158e2b1a86092c1208b43161228b45cd80690b3a0e845ce8b9504d610dc5cb879f1a760f945488691020e2b8a4a7c0270036253a349c02d015217442e9838707921a4a3cfcc9f0caa0e8415285cf0ba6275c3cf824b1c562c245ca80311756015c23680af03622b8a5d5c2310cf234045d585d10ba62e6c1c38e2b07920d1c5364bab993e195433f85fd0cf2163415282310742275c3cf8241049638ac5a18b09172a00c40df859d086e015c0ef8b9d172e02bc29181f515c6063c5bf49d7993e1954431c0a91b311e7e2d985af0c2a0a042b2823114c2299c6408dc90b3a1474029879504b51e760bb842b054a03fc3ce8a6d073e28123cec03906da0a942e885cf0ba60a0411886791a0216043ce837106e6275c4ea479d80fe0d1c0558a1103620fc22c0c67f0bfa19e468080a30c261594118859307920f7c03f83470b3a0e3c1b1808f012202ac51d85050b0228442a1878d031a241a3cacd8b056a072c0bb80710f2a1e74215846107e20f244318dc900a228243cf8a3e90c72984516879f868e1dfc07f479d8b66173c2e985d51bf20ca4236839315220ec42668025003608bc09880f68f2b0ad40bb85cf0ba61e046fc846d14c206c43ca47818b5e16dc230843707e20f2401a88f502260b5201ac0df056a045c1648035149628145378a4714d229741f282710c4a1dd43484035806a1e045798a1115d62b7c05483e517550a962d985af0c2a0a042b282311c02350c030804304b6006c0238e2d054a2984548859d072a14743cf8d8b172a0ad408887958ef62b8a152c2310502018402185650c2a350c700825b003638b41cd8061003600540218d430b6616bc2ce861f072a0e4c0bb851d1b160ad40408a67152e218c3bd8ae88103018400d8393085600ac00b80431a86380430985d10b5e16dc30a81150222118416a817507e224041e4808114f628fc53b8a7309de05243ce40818baa36e4717865d0102292c52d82a50f2938be6a78d3a9c5b350c2d985af14da2a742ce8395072614742158d8b00760ad45da877b02222bba715c04d1b91160e13585829c530c2c0c983049c4b06c426b4e23832a11f46914e2190fe148c42947f58fea140c2668e1c9a6f18b469b487590ea18e442049139226219a70ece1d1c3f18e431588409c3b349441a47f58bc61fd270dc62d106d386631688149b6720ac31688528feb22441cb843d0a0511ee3fa838687a70f4c23d870499c30ff46704941928236ca70ac015003e07c2709c06d003a005403780f7020a05c263dc56b18f51dde102851c8edf1dbc31687769c232f842778bec9c1f12342454e0d829206a21c2c5670709382e013802505411ea62b384fa8817009420587a91b2a121a704c7cd0c521f42379c07100e61bca703c2dd1a86045a6eccdd9068d3816065818901f5380e0e18d68807700ec2e78c789bff032c07e4c998b462bfa0fec1bd03f900ee01d85cf0ba62e024ebc62713ad00ee6ff803b036a173c64c4dff8baa173c5ad403b8882037c01d81189a0b17442e983868fdb02bc02c403b8f3e00ec20887ed19a62e6a3f6c03b08221fb420880df0c26174430a85cf0c2217546a18e010a8205d466985a3161234145304793829a1e4a3f6ccd315c500ee3cf85d10b9e380c01d8aef1a8615042d18a4703aa18542e9861115ae097411c87ec807737fc01d8e029a0b053412e8792807737f401d85cf0ba6032c6ae86791a0a03940d288d49c07380c70080cb1aba19e46828d43149600d40a680e49c0317542e8804503e207140f686150c22350c19282589bff13146ff8e011c07358c5654e018182357c6a18061149600ac7014dff8882184c66980c109ae13143cf85d10b9e00ec6ff8d431c0238142d185409c0b29b4701c0ab1a0705346814e0183aa037c30985d10c2a174c30885d51a8601840ba825d002e1e4c6dc814d163629841ef88549bff334c2e885cf0ba62bbc571854107ce21526fec5d310c109f6314827c9beb0f4405d83f28e631cc42784df3837a37be13081fa9bdb02ec1ed87a68f8713643e14deb9a0201f26f4c1871a75112622488649bcf184c5c3c1b10976135a4fbc6130362065c26b48d190c60292451c5d50b9e174c46885d1114607644e7c9d5170e27da22ac45308a926ce2e885cf0ba6267e4d98b87133d115622a89ce9bcb011c3524dc98ba2174c35241b3836602940ca8dc890c716bc2da8191087d200e2d785b5087e064408c479f8882218c3cf845308a2379443185d50f33200c07087989bcb037c6f288488f3f173c22088630baa203c070879f01be214422788731bcb06d4309861502ea378e6a1811890c717442e785d310c6219429588448a8f0eb42a34de1886e0ca21b4c36908fe33e2110c22106151b5600c86d49bbf15a40f28aaa860f06541834ddd880a2ca230bc6170c3205c26edc1c30f45340e065817b1a0502d602080b49baf24e41ae804a9bab))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4c58d8a9882631e642b286150022075412d8613046221e4098824b02ea0a92125c5d50b9e0bbc03882810226234430f859d0b6616dc2b2818d031e297c1998b6b06520ec2098ca5b0d060514152401184961a7c11e8565026217442ea869f1c2a092c2b8879900220ee42ce8a6f07ca1e3453443b98f32004404885710d3e092c11e894f04621d844a48683079205141e0859d0e0e0ee45d683e517490ee61f183cb17390046125869f047a253c2e885d51c2a15c430985b30b6a1594008859d0a9e0ee45318cf90c3e06340c8848887731674537823d0aca16cc2a78a530ba2175470a85450c3e29bc30985b5031a063c0c88a4309122974534862508e227c2008c23101522524125869f047a17442ea8e150022294c530859d00d200cc537826b00b2193c33481770c3d00461e4824b0d3e08f44a7857101ba08c42c987610782221c1e58b430b3a2e742a2826b005a019402c86830c9e051435686650cce19a4383821b0b062e5c00884ad0771221e2e985d50d06051457c82a515251d8611e85b30aca16742a7469f849615c430a82810aca08c412d8a4b00ca02a4016879900b21a0c32781450b3a1c1c58b8b1107ca06243348271146e2c1215ec04901ed0a962e985d50549092e125824115f601b42b886130b6616dc30a85b50aca16742a78b170c3e36643c688f7031a38a4585848716222c1415e8aa88ae315c405780a915963704523469d80a203da2b8c5710b4600d42ce85b30b5e15942c9869d0a0a147434986130ba216cc2db86150baa1d841c98329004e006c1d8820503e22c5c5848b0b0d3e09041178a4b07be0c1c19a83cb16222c1431289988ec305dc2158887038633743b082b5005601643278ccb01fd221e2158177162a2c2434f8d8b056a03fc685805a8d3f2c5c2e885b30c2a174c12d8afb0a9e09ac6cc8b0b06a615144dc89a106ee198234ec69f0d3a081a34fc5a3006a167434f8dc1047a253c1ca469f962a2c5c57b8507109915c62e885d30ae20e1a349c5d10c2a1754140856515ba2c340368e1504b515c62d180350aca08c41e483db026208f44a48a4a81bb17442e785d5050209cc00b80c9168e1a4c06e80d30ae20bbc08280e9056a1a7c5548acb030215bc0578c9f0caa326401a8b151b3a24cc5258b0907b6021a34fc025002e17442e9838d0d2600c42ea85cf0ae20bbc15a80dd020a034c2e88b47110e1a7c4eb4887815e168c443469f8baa173c2b882ef056a037406986930d3e174449d8aa28d3f17542e7857105de0ad406e810d01a61a4c56187990d3e36ba551c39d1b5e193c66585a30ade2b1a4ebc6a1157d15c62b888a98b4600d443cc5d5115221e2443c5d115962bbc49d8ae28ae3221c06e80d3156e17542e88b4716061a4c00e80230c2616d44eb819711ee2dd42448adb015e2abc5b68aa30ae2193c0de8ccb163e15bc5b7c2b504092abe0128017155d15c6349801d004603742ea85d1168e2c0c0698ab713ae23dc56d80af0302019c01880c9004a2a8c3278655199615c43a180fb06a605242158b6f14b60e6465482411a792a8e3cc8dae8e87060464f8aa30b5a03ec3a1812a93af16bc2db82d516d2081458f81bd0e69037634980550baa17445a380c90b6e173c2da888702ee03740c6811705de0ad44eb8a7b159600bc07c8ba9815e2c8e64f85a30caa00d402c49d7910e16dc2da80dd0baa173c3498055031a045c17782b5019200c42d1803513ae193c02e49d782ee332c07c4887803a2b7243cc5cf10a121ce07c8803993e19543cfc05d0f33168c01a4795856a025c04681870e7a2e141648b2c8eef173c2ea82ef0ffe2dca225c03b088f173c2258dfd088e21ca225c5cf0ba6110c22588648d270a046d885a3006a1a4a2c0c58114091a4e2d18a390baa17445a38a15002e00942e785d3071a28b4277895d0c6626ea31dc5cf0baa0bbc3ff8a24866716bc2db82da854b1e6442241318ba218542e9825b129e336a096c93d1232096a01ac0350b6616bc2e785d50b3a04b417787ff16da372464080190eed04b6098876f006a17442d985cf0aca167430f812d048238ac4eb854f16862e741948b910a8a21e42958886825b1dbc30f859d054a00d42d985af0c2a0a042b28231025a28b46e48c811bf2014c028851d04b61e54401412d8ede187c15a80350c7637e4194839314c22e44199812d129d18ee0988177056a00d4215879f01fd0cce098876f0c3e00d411881930f3e1a4c2b78abe825b08f409883a10ede187c2ce82a5006a16cc2d782810aca08c40968b9d176e32043ca851c825b00b405480650ede187c0bb85d10ba60f8c591812d06660f2431d838707e22e545bf84cd172e07d43128e20964709c41378b850f2a2c8a098c2a5006a17442d986150ba615941188b9b14722eac1c38dc91c5616741e483cf00320054015805314da2f0c5d483b10c3e096c05483e3045e05dc096833504e22e2a01ac5b30aca08c401a839d073e2ed45d5859d056a04c40868113153a2bbc06581270ef6327c53682410496153c5a68b151b3201a40df857b175104c601a839f0b3a2f0c5d585af0b6e0b54098806d0482092c47b86fb169a2c545778bbb00d209ac3cec3e50d2104c601a839f14da02a42ea8bab056a00cc2e885af0b6e1854140856505aa04c412d894f1c2a0e4c3ce861e8263) (q (ReplayFast.packedGroup 6 0xad400880d0810301140ee40358b4600d42ce812d0186066c00885d10b5e16dc14082310d26028c0bb80810262080c6488dc90c7628e451d8a15145228b416a84ef021a26f45048625054a06cc51a42038b5e16dc1188019003608141c982d5022a04342308a0907e20a9404187808263357c6e081dd140a013c3bd8a0881031a4c14080811abe2df410181dc81031a4c0bb85a3006a004430986150502159411881310032006c10282c90406334c020810b02ea096c7168081054a2a42101c01b072610ac015817700220a0408b846101fe0124028858107e104c62e88c911b9228e450a8935145904b60cd8281025a04c438a811a8263066c08f412d8186066c00880dd0c26174430a85cf0ba6175417782c9025a04645148e131bb6285409885d30baa08c412082bd143a05640df83b9141904c6008859d033628cc30a856504b6187c09886130b6616dc30a85cf0ba60a7c19484d707620c1c5b541318b9e379c63c412d8baa173c17780c30b6618542b2810902622a5c2d18cd3006a2a74548876f1a8604b4101861f03be36346f38a7b09de26ca098c109046207f46a1813083fb00ec21581df8726006c64841dd8ba217540e181f0837314640aac0270731030e0088231018628640aa810914fe1dec6a18a4e82ab16bc2db85cf0baa2c7c16b87fe824f18ac44740c38186004430985af0b6e18542e785d30baa08c409382ef05b60554502877b1412384c0868a330b6616bc2da85a30b3a187c37d8a390a3a28ec4fb8ccd146a141c21784c713c505562d785b30502168c2ce851d027f018400d83948263299c3bd8a96824f00442d785b70b9e1754140823105ae1ffc31d8a5b0ef61c5454440c3802216bc2db80c305ae03466a1863a818716dc120806d002216bc2e785d505de0b6c30f81931a86287416c8a0c8023168c06180af027e17542e782ef01a20b2415a81310482004401880dd046200d46d7864f0ca2332c10b858d024e1cf40fe80970a0a06f449b81df169a03fc277842b0d5e2d0a093c5d30baa049c2b78a7f155a056415e40c3827e17542e782ef01a20b2406182b502620904008803115a62b3c49b82170c9e1e7a068c0c30baa173c09f82ef056a004401881b9021a034456f8a77030e032c43940d1815e004418581bf0baa173c09f82ef0372043415a82dd006208c40bd8447151a05541348a730b4600d454e8daf0c9e19443568ccb0b1a373407c80ff03ba077c34982f301a236a427681950d8a2a64218857c888f02bc00885d50b9e04fc17782b500622c8c093430b8baa173c09f82ef0372043406182b502620904008803115062b4c5d481268373030c2ea85cf027e0bbc15a813104820044018805501ba174c08c82bd02b206e409880550baa173c09f80c300220bbc08c85d301ba0af40ac82b5046206fc22380af0615111e56f83b915490c2e09880550baa173c09f80c300220bbc08c85d301ba0af40ac82b500620c2c3508aba861700440df813100aa17542e7813f018604642e980dd057a056417782b504620c2c56183b9849615ba185c17d026201542ea80c30232174c06e82bd028a004401886ed02fa00442ea85cf027e0bbc15a8031098a111c59180fe83ab015466140c3826201b414080c3036202920aac1bf056a15bc33c867f1ade33cc343830a818704fc2ea85cf0226041417782b50262090400882810462075454b8a83088e06fc061814502aa29cc2b788950cfe0bd4679830b951a0b2449b8a7e8187030c5b38177031e29cc07f8a8d049719e46b7868683ab04fc2ea85cf02260bbc15a813104820044140823108962d240df80cb0f2a03e433c8d6f03aa030c5b3818f15861a1c5c241d584822d242db823102aa0c2c56186871a3a2e1209fc13103aa0a0409f85d50b9e1ffc03685af0b6e23d416a413f8baa174c06e813103aa092c120801104622cf40df8a89077205140aa81af156e033437f8b690d0e04fc38143b98baa174c06e813103aa092c54483338b4600d4152424b82c20af20eac01103aa22a42e885d30b460f9c5bc838712762db20eac1d515b602bc008813104822cf40df80310462015c328858d03be092c68283328497092c1ed8b6c86672db4125c4ef0b462de20eac13101ba174c2ea81d5057a381a0eac5d50b9e1ffc15a881d002204c40188055028a045c0ac81d5154a200c2b741d5806205ec5a741b995622b4c05786a082631e642b286150022075412d80dd0ba617541408231026206e412580f700a20ccc05486831b3a193c1dc89010b4612b40a48aef09122b8a256cabf09122b1a1dcc0a900ca168c2ce83b909122bbc5e18b8b029209c40be8b0d158e19a40ca83e5177512262e8893a877301945bf8b9d15c605f413881490cd22afc1f281f3172d0cce2e88a610b4624ec536424b8062184c30a85cf0baa05140b88683148e02bc02c864f0caa332c2d6824b14ba05f43a081a914b61314177810d056a299c22380fe8497064c180833a8373041451b85af0b6e173c2ea82d50ffe362c52d8b69163e02a415f8d0882631e642b286150022075412d80dd0b6e0a041188131147e167403280a90d06367455081450c9e092c53b870715320f941998a73030a19a41388a8d031e34742ae81b886671c1c4808b8910a5092e0a28065029229cc4808a8d02fa09c433487ab07ca) (ReplayFast.packedGroup 6 0x2fcc33e83e108560cca0facccb012201145f1817703ea080639f8bea83eb063c0c9819717be22645f9867d07c210ac6c48bee83e702cc0588bdf017a2f120e7c19511321d520e6c0b11ab1055602e839f19022fb205fc18d0501011e2ce8bf6808b07345fb8045178a011c0aa80be808b073c5fa8295056a02f45ef81cd17ee05dc1098207008a17ac28a8be7016609942ca81f317d20ae41a580ff04fe193433f41f397ee099405e8bdf056a05dc5208a3f05920b1c5f585cd068a1a1435d86df066218945f9843b05e5073e109889c808f05dc5e280bf015e011c5f8826f01fe327c32a805f00ae0e840188bf5149a2f820e6cd69014200640308bc5017e066c0238118817f2f7c0c78beb03222fcc0c68bdd017e081c1028d690a0a0ad45fb856f07ca09c433f82010bfa02c40fa40bf97be063c5f5818d17ba07340e58be5061a0bd40d8808f904a18e44104047978a02bc05f8bf71ad2070c0e58be117ca00c402b864f0cae332c326804717d6023c10881ce808f05dc0c98047113203ea05fcbc5015e05dc1058155066a000400180310c922f84132826b017e2f9c0f98be4866b05540578177066a015c0048928866b05dc05781550d42335c5ee827103262faa137cbc508562fc42178bf3032a06441378e2717ba2f7c5fa8bf7015e29340aa86a100622f8215cc42b014236da14ac0a105ad09be0cb8191011e2f7a0e7cbf5039e2f9a105c3e507c62fcc6f08bee83eb07d45f34155856a08146c581c317ca2f84034826b041605541098bc484170ad4102801904160284030808f0a222fd20fec72f17cd073e050859a817f023c5268bf4811f023c5fb80bf056a146410540bf811e2fdc5e280af02ee02fc5f0803100ae193c66580ff0856389a05fc08f1c062fda047cbc5015e2fac0bb808f017e2f740ca8bf30c4a07f45f38595039e1a1415a86bf19ba2e7c6ac8be083fb2f1405780bf17ba06540478bf307ca07f415a8cdd17c21a44113cd8b00d22f920fecbeb17e618941f280af02ee35842fe81f50a0a24643ba869117c1073e057834502460cc205fc19b02420664033808f0ada2f145208a3f03fa009c0e781c3039603745f083990a361a4466383e3017e2fba0fec0cf011e2f1410083e317de07f41b181770ede2f145208a3f19ba0ad44998bed00a6320467f82990a2a0a541c94201819e019c0bb83a6811f2f14047826b04e209945f28beb17ce072c0c98bdd03e607f65f0803116de1a820f9ccdd066a23ba0e2c26f0a0e09143348005140d05560c7819717be1e745f940bf88fe0edc1b440478a3210ac0aa4045817e081c03081c505920b1c5fa804717da04545f8839b17d6011425a8e11017e0a1c141895d0b3a2fdc4de862506462fcc49881f314bd071600d8505017a2f7c0bd876f056a290451f811b0a32187c1c9851517ee10ac21b80e301fe2fcc166867f17d617f40fa41b3857206f413681f90d4e364c64f8cfb001203e205ec76f017a06cc4788bf2836707140d982131ad107165fb820117d61894250811117e210bc08881b30402084c102886b1afe043c3eb41b397c607145fb81fd17ce06cc5fa850704de04440878bf117d217d415d81ff0d56188c669850717da0e6c29883251c2107f60d98bf50a0e09bc2ca811117e2043c5f485f5057607fc35586230a660e6c0fe41c597c6153c5f381c517ca1dbc05e810f17d2089c052454f817a1c3a0d9c0bd03662f8c6da8488836708045f580bd00c2006c595818717ee06cc1c942d98ede029213cc6ef01fd089e12f81770322063c0c68bf317d62f741a082f50572226419686e31a9e0b620e2c0bd00e228dc5f580a504da05dc0c8818d17e60afc44c82d90cfe02743268cf3158a2f8408781c517d2153c5f3834103fe0cb428282f10b1e089c2c9823104f1153e11e8cb685b31d2416c4201817a063c03080150149002e0c382bf001633ec6c18d93001a0802005c00900161b9216dc25f05b513be6658ad918ed0cfe18080db032e0cfc5208a3f127a17ac16685150b9906ce21580c109da06cc25644ed8d4e327c07f80fb057e22645f5806f16c912b652c8d5f17c1124e00681fa891314441ca4447818e2f9a218c2f10773051409d43b182fa098c334433780d209a467d433386522fba185c26104ce2f9c5408be485e71d141c942c1948228fc6ac805717c200ac0e1803300520b045f642db84660cdc6e642d982222fc216bca6b00c10a9666e8be0850315bc5ee4241879e3252101c4cf098107f66698bec83671414099c3950263006c63f412d8ac628c2071c439086a173206ec43b087a331a068c15b0c39030e1888e28810325bc3e780e1119900d624981328023004401a80811422030c0828113141228cc01d842f01ba28d2061c081002200d450880d10c75020601a85cf0baa020417787ff15b6030c0888776818717542e780810ffe0bbc01a8adb01862a2401d842f16ea03760c886928103030c01a8081021e045453b81fd15d10206040803515b603462d785b701a1020604080c30b5e16dc08d80d185aa063c3494081856a030c01a80dd0b5e16dc2b2811105ae0b540408d43159629dc309861504b605d44808aa51b7215bc36180e281870a0438a403580220a0401a82b50c761c5401a82b50baa173c3ff82ef0336184c30a8a89018605d419940c3806a))) (q (q (ReplayFast.packedGroup 6 0x1414215886f193e19f2002c047054a01145e2817717ce011c0aa80a7001a356432786570d5a193402f8be5042200145f5405f8cae19340bb8be7008e05544868c770a222fdc5fa85950d0a27245f5404780020ad40238be302aa01145e280c5018e2f7c33d8be6808f0ad404c8155014e01145e2805f17c203140638bdf1ab2062c6b080470c9e226432681cb199603fc2158dbf17ea026c0aa80c717ce03145ef859507ca1a145f9833f17d5017e0aa81c3008a081c28c8bf704160242004c05f17ed00060e28000800b06fc16d400181ba00145f1800102aa029c0228bc519ae000c018864917c20ad466e400182aa029c0228bc5001a01a40338093000200245f28bdd00ae0c043278ccb1ae203e2002c0dd02aa063c05f8004838b055405fc17b017d00160bb8be702aa029c0228bc519f6335c55e8d93000a10ac0fd8505072d063e0aa80a7008a2f14034806701262f945ee87b11a1903760aa80a7008a2f145f5818701ba1cfc5f140dd81ba01145e2818f00620a920c7cbeb030e01145e28155014e063c66b41b3808a2f140198155014e011402b8bc4831f03745f5818f17c60afc3b4418f844e037606e8bea831703e46858d5881bb0554223818b00ce2f7400482b5030e05540228bc5004600340628bdf068a03e46e5867f028a027406e418b856a061c0aa80a70cd233ec34a8d4f030e05540538045178a008c00680c5018e2f7c5f3856f068a1d745ee84311a2d05de0638155801a0b62091c47d027904061e783f281fb099467d40dd82760bc43bc404782f60ad45f381f3004600340808beb068a048c07e80dd05960b1c16080471251048e5f58be500de2f7414b82f50ed504060cd80550592045a07ec17b056a07cc17881230ef103760cd8055022d017e02f8bf2817b0d6c595409582fe241202fc76f001a187c5ef8bc517ce003402f8be3012a1d4428c858e812b00345208a3f0982146406e820680bf19ec56a82b516aa2faa011c05f00462f8c15f8beb056a003419e40238046017a048c0c50231017e00b805f18fe2f1202fc09517ce00941c9840908560e54064805f086e2fcc0c48101193e07cc2828091148228fc4378be3017a146406c8bf717ba0f94566405f812a2f9c0f98025072a14141c9809117e203f464f865510de2f8c2888bf50742017a07ec0c9085603f204ac01d0129008e0118b6e82872c041c94139857e07e205fc0c517bd02f628a851b0b99026e6b48bf6812300740488bf704ca2f9c04ac00d0c3d024604880231ad102465f1800d0615011e0bd80c9000622641dc82b6808b003406082d8801b02fc5f3800d178a01145f180a10122025404d84ad008d02560068bc5014236d404a4091801a2f1405e8bdf008a2f8c0bb8a41147e1a9c64f85b11bf602445f8811517d204e437b82bb17e62f7407c80ff032603242158beb05a209b41a1832d072e0e4c19882e705e2009c1b2862505460a843a38bf681231aac0068bc50142334c030809100360252048c00d178a02fc5f383250c4602445fa8bed1c220e6c2978593013504e60cb81cf17d502fe0228be304c200345e28177014201846af801b17c206f41c983950856141427681fa813700345e280a100c2006c00b8d5f01222fd46698e1117da028c1fa8d9b070a212c43d839b0a5a11ac5f84091801a2f1405e8bdf008a2f8c6fb8be704c202cc0228be302862fcc05f809100ce00245ee819317d6026c15f8138828706545ee819717d601145f182bf028604e66878beb008a2f8c0068bc51ac62cd45f04091808a2f8c0bb834f193e02445f98197032a2fac0a18bdc812300345e28d6317c202f45ef804517c605dc04d889903262fac0d980911535026e0068bc5008a2f8c0bb80f901f60aec048c42f17d204545f8400d808a2f8c0bb800d17ea026c5f5818f0326065c5ef8bdd11322fcc0578067017e024464f867d08561cbc6fc8be717da09840198cd6812300345fa809b17d6065c5f98193031e2f7c05780bf17ba019c0bb86551ab22f84048834e817f0f941f08bf7017e2fba048c04517c6099c1308090817f0d8c595409b808a2f8c15f800d17ea026c05f8bdf15aa07f204dc67f19e601145f182bf001a2fd40bb873f166a24dc0588be101232f945f3823d11e500360228be3001a02bc5ef818d031e2f745f582bf017e1cd433f8c9f000a33cc32a81550a0a371a006c09117de01ac0228be303ea2fcc00681770146290451f81c517ee026c5f8813900b6356402b8bed17c200ac0028df906b632042f484350a0a144c2e6824514ca0a741338be711de2f9209cc06b008a2f8c0bb80a10c9e19545cf8723120a16b40c5826117d62f9c0c781930b3a2f7c5ee83f508e213140d6862d0961026e0228be303ea2fcc1d0805f0c9e2e7c665818b17d6064c5ee842f113235ca048c363008a2f8c0fa851f148228fc1c78329194214140488bed00660e7c02c864f042e2ae45f2809b1952241c202813916e1026e272854b0a390246194838f06c602841e78d3f07e621dc4f98a9509ca11ea006c0a10122026c5fb81f517e60f845f78363001a0e7c1c78bed079e34fc6ad83f2801b02440068b9883eb01145f18177032e080204dc091013601145f1817707ca2fcc0cb866d17d5003610b8ccb013601145f181f50a0a07ec0ff800d057e2fac0c7819717be) (ReplayFast.packedGroup 6 0x19c68d8bd915ce31720e1cbdb0f4a317a094c0ad04c6060c1398b0d04a6070c6b4889b0432019c60e8c63029604a2033c06708e20f842fd42198dd62b3201fc42b007e04140878001178e0ae40bbcc9f0caa087201fc9451a961ffc604401d803e1184262842b0976133c00e8177007e05e410c8c09058e301c1a580b305750b1e188823f018e301419d8c0b06860bd43be80a48433118426781771a86047a0eac0b304ee36b40d6403f80ce008c2158319062a2ff45998247049e37b46218c3b186a31040df803f06a6046c15e80c904320ae20bbc01d099e019c00f846100460c6418a817703aa0b1c5fe8c0f1666091c127824d057a37b46218c3b186a30f40648c41037e00c444b81cc858f1314230801d02ee10ac0bc80af058e0ae433f8d4f193e33cc34c8655035a0f1c60382491ab22ffa1e3c311039a0d145ff8c0b04862df419c8c0518060ad449b42c7897601b405d80a485770b1c0d6417788560aec0bb8c9f05710aee21582c682ef131423084cf003a05dc35980df003a133c25d8461098a060408c82bb1a860484188823117fa25040d480b3180e08fc60286870676302a15dc18101be048426282bb17fa25040d480b3180e08fc1248c05037e2ffa15dc0df1bc505de011842b0572353c64f869902ee0aec0848bc7048e093c5e981bf179d0aee0008247049e30540df8c1082ef05dc0c080cf00ce0f1c0848c0f057602cc0d443c786322f1c599824f1bda2f645e7857b17ad0aee033812106322504599824f1bda306c608857b183105de0bb81090002093460b4177978e09345ea401d899e12ec00f8461098a008c2158319062a0c44118801d02ee0aec163c699058b353c15c4177899e12ec230842b02ee072c19c8c3f058a01d426781211282046444a80c105ea2c3461d42c582122f3415c86791a020b120bbc42b08c20ae433c8d0102ee04245e682c5868e0f241138c41079632ac621422799621a720bbc075024225045d7401d86320c5408d811f0086030407b801d0149007e18c8315062208c423083bb044e133c4f982d9098a334c6f686150c1e101407683fd085610f4640835b078e047c07682c5003e0ccc66381d102ed007e00f807105420b1c0bbc40b181630140bb8c0288170ae46a78699057630fc61d81771871101608f8ded102603b41fe8c1f17f605ec055843d19020d6c20282c50816007c15082c71a99102e30a860f1b420cca202c3fd0c2a183c1e3c76f09d10c96285832487770ff440c414f829e1a3c34686c70e3216ac15443a794e232ea011c02308c2008c25b874d080a10fc2f4838e8047008c63c407f815601fa1b4c31f1b2d09fe30c83a68047008c10bc5e5080a12dc22f843e8047186c188831506320da413f85e51326260c5d1812f011e038463e8023127e0b746d486c90d9618fc32583bb042e105c220844f0b4e140c3f08d110a3e026c4c043bb98fa0dc41dc862b12d1008e3168639138a26d401181f585ba24fa011c0e1130617940118da908821b2428187e1065e18fc28f898103ea27ea1dcc96506e2256a1dbc7c5089e1f2213fc45b04fe07ca1b4c99106220c64231861b076e14e41b48982876f186c186839485cb0b9440243a795ba16921b4c30d096e0da21c5c2dd12890da6202868884ff33f413f83810a6e0e52162c2c506710c8e1918da6867f04ec245433581b20502199c0ed01e600a215dc17905750cb60bc8d78835700cc0d5413984da04e2192c5d319c10c361dd840a861702ac6c74129830604a2133c49504cd001e697800685e302a46ce4147828e35d2173c55b0e2d0b8e2ac8dd085b701945fc42d987fa375216bc60f0ec50b5624c881685a714ac29242cf86b60d941e342cd934a26c425389ac85970b8c33b88dc8583013c66042bb8156383215cc181114d0ade11a8da4854b01341ae83d50715048e0ca80d302ba048a14bccab06c60e4c14ac2d307e10a0622d81f284ff17946c042718ad62952137c0a1098109ae24a81f284cf1194211424588ce1ef2113c467044d08f62b587be844f0ff46418818842f038420c421381c2053a108ccd30231082e4fa81250fcd08162f88d4883bf12442b383bb06fe0f7a09fc06501522a9a034c0c11922077c09f82d7002a17a447b878d00d210fa100c97101c21f420ffc25d04a60c4411741fd893610820fdc4d50d3507e6705874483eb136404d41f387fa1f6c21081cf80a21aa20e5c2eb127d07164c882ee838305ec0d4413b827605040ca8486836706cc42c885503660dc442541b3890221520d5c39d16b236143f6418f819a19c20c5c3e1115d05de0e081ab0d0d0556069813c825b012404340fd8aca04b207cc53b0ab21ed4029871681bb18143fc40bf862a0a4c159409b86ee13c204cc61b170d025e288838e81270f441e1409180e623c2034c5bd0b960b5202fc5d11509011e2b2856b07e5011622e87da804703845388418801b17546a94009819e1ada002c55f044a1402001c0b301f900060bb8be70002098c5f5825f17ca09945fb826117c6025c0aa80a7013e01145e28023148228fc28c8c77059a0b3c689842b058213bc327400182aa0314000800917de2f7c0028be30006193c665821706520e3c2158505092619f2004c04507c60f84004400397be00145f18045178a055405380570366000c5f68c811bf2)) (q (ReplayFast.packedGroup 6 0x72c01b41298c5a007a04cc025003603da01bc31112a2007e04c8129036e183c30a8311062a008c00e8441003e00dc04c85f3003900de01b83bb05b21e140d089a88133183c188801f036e04a40e186150c360c5418c8023003a110401b89f301be0eec16c861904620aa436286d7013207543e7897d0f0a06fa0eac2a90d96191436286d70e32189c3e8897f198a04940cd82fb09ae083c25081e908ee11d428085a7131e15142a3862f07ce25a20e1c28905160a3452488ec837f26540928da711f60686524835b053104a609481bf003d04a600f801d0882183c30a8311062a008c01b862f0252007422085bb0b920ff430781a0837f00742208c81077506de18a860f0c2a0c44011801d0882007c01b8b5e834310fc19284bb0a2609fa033c6150c1e279426e8381007f31cc160403787760db44f980df07fa17946ab8a1705ba0d6c1ca832f0a6e142c192826b18e60a240e582a103a207a4394803f055200dc467403f8a3e2634364863f147a262c3148988803f007422086150c1e007c01f80670bca35fc3a28395065e2762033cb81007f0c4418a83190046007400f80670882186c26b819b0c2a183c01f85e5142e0b746bf8745072a0cbc4748e091042060e09280819aaa32d4109403f807e007400f84410c3636f4040878501490206229882a80cf110430d84d70f8e2314033897d08a62562033c0e1124a11042f28a1703960b74082810f0672240c4bf8d55087e0cac36583f71792192c4ac839d082d00de31488ca803f007400f81cb1a62007c0e58023190a007c0e5803707f62e0201bc01f03962e0401b801f0396128418c8315175e189c317812501020f9c23a896112ce1c6c1b88b92806f007c0e58036803f008c18884a1003a110418c83150462068400f80670f7622f4492892302fa03841fd86cb0c96105c314892b07ce2482033c79700ce22cc48188ff01c204941fd870d1b51019e417832b106604941fd8182806f08c4313889e803f0b744a282cb0892007c01b83fb024a11d43908663197a019a0d0c90b0fa224bc467897f12e208041fd812508ea1c6c3638a0305ba251410241838db6365a0bec8ed1b0e22f2094c7870f090486319879081ff22ec3dc80e1121d027602984f90d49026644f8627125d01a6316820a80cf189c48440378f661eb417087ce803f23b445e82e1113d00761888023063200fc6918461062a1854307801f003a019c01b894518561ffc2308069023e046c19d80430fae0a6c07b403780ce08fc1888023063200fc691824d05b600742308c27018e0924118809d056a00dc68e8098806f11845fd8c21006e06fc262842b183e0cec0bd8697015630b407f894104d219e408488851ade34045e5821b068e02941d48073186102761888023063200fc691801d08c2019c1268bfb0492308401b80c7098a08c419c8c2d0132307c0be8697015625040848a1b1a99026600e84610622008c18c803f1a46019c11f8c27185a09a412682db17f6031c2158707020a043c6198c0d0f1e2f2c6f48d1b0152353c0908c3080d31c1c6bf8c971a9634d469c88f700d2005407b811c80cf007400f831100460c6401f8d2308c2131461480670132060c04e83410251060e1318129867630b204ec2dd056a10ac18c8315046202745e58129011a02b40598bfb183e093c0818c2103423032094c2770d7e1b046a785ad1bfe2acc6068103183d027602a80b11b8a047c08e8c210e0e2be42048ccc81330c440118319007e348c230801d00ce0ad461484c508560c541188c2b025202640c18bcb016237140db818701fe19fc04e864d04fa0cc20dbc8210c7a20020c1c10f0212307c60680b301962ee2094c26304c230b41648c2481330c440118319007e348c230801d00ce0ad430d823101322f2c087810909ae307c4cd8c0d0ef630b459d8bfa81330c440118319007e348c230801d00ce0ad461480b1013230b41648c250cf6307c6868707031230ca04cc31100460c6401f8d2308c2007403382b50856061c4cd80ff036e1c1c6a78c331a362c346188c2707c20cda033c4610622008c18c803f1a46007461484c508560ce4616826300ce30ac04c899b036e1c1c082810f18661e3c6068bcb1a3634ec0588c311a9e01ac090c3e119f50266215823104c6026460f8105021e30345e5821d1a1637a2033c2dd00cd02660be81d480cf251418a831100460c6469187ff185500fe2308098803b070c01f84610c3600747128dbd098a10ac1188d1b030608fc124806704e631b2033c1210f1e04a415d81bf057219e43408d6f0c161a1c0338c6e8387118430d801d09ae0c4468e418398ce070c632403f88c2186c00e8e2506220cec01f41298386318a01fc461003a1314011842b063208c401f8b33048e093c10c818304e60aec125812918c50aee0948c48849710ac125427398c2311c125c1bf04960ae210ccc6f18da070e0c2812988e20f8425782c50e4d00fe230861b003a38946de84c5085600fc63781850572346c3408c6d0c16019e23883e1095d00fe230861b003a135c2158315007e02b403389451a9604a41318acd07c21ffc635412980ce02b41318461128a186c00e8e251b7a008c21583151a3631a410282cb159a12ac6384067815a098c0c184610c36007471284d71b7a1314011842b020a043c64b81290386) (ReplayFast.packedGroup 6 0x98435142bb819e1d0a155c0390e590a860c2872484db02cc1d8400b84da002a14dc0c511a104964ee8124853303844ef428f8ad6023a022c45d07fa126c10583330089001e0038dd6851b0dfc3d44289862e236213fc40306662cfa040c4e309fe2d14040427d891a187210eccd91019049609289e8837f0b4c10e82d31095046e08d81bf023d09d62608195091509ce273851c84d70c446754245848a2702134c4590775095e16684a50952269a122c6270c66258a0b8c083093e05c2006c497001908fe194875e83871d1464e416b850e094a077c319047d02e612a825b01720a1a06dc49d05aa09140778467036a070c26b804d07b6036c0b5400d8ad60032127c3f90bba13642c4424b99be18cc318895a847f15ac041825a843b148442642198c6e2552109c9a3137e26ea105c37d03f908161808d2282df123406e416b82de24440b54201994a0aa20ffc319010607d62b5825c83e314f42f1835683ab17341818da28397214443e85231101070e24e8426837f010c63f41b78a52149c421887a8347377419441a1871a0e242b38aaa833f11fc594418792ea2654254897c8307222c3fd8275107d03ae06b80eb112607c20bec32f0341054617585e7143d051e0a38d4100e9053e2448511004e081a09cc187057e2cdc09c4133885e0ae2094c0a107e904964f089f88137129425189aa811f174c12b407f866a1244186829280eb00bc70b406986ee326c04d406781b6204c71184228047020c2b58d06803f111465986f90745007618c801d00d2007c03a8ce5003a01a40118075003e019c18a831100fe252c40e808e8243110408d408f8c36023c09080df025104864f681251b521b1436586d70c8a369c1a48cc4811f27b409280e11aaa1b1436586d70c8a04ca03fc639003d01d600f86390046007418c8311062a023c00f8067046221b430786150c360484412879b10c2049421583fb01c207d40c18d55033a1b1436587190dae1914325847908ea0c8c0a8841707c20f2c01c807f09661c8c32c401f80ce023c034801d00460c6418a83110c3618543078619003e249c4bc87c9130a0494090896b00ea07d46aa407581c20fec36286cb0e321914325847902a2105c1d2807506da0f7c1dc401f804620cc0cf801f0c1e185430d8311062a023c090801d1325007e0338069003a0c6418a83110462053c097861b01c232ec38487110e32194c0be801f113d05f60928cc5099227320a7c067003a0c641888441089e053c4a282dd076e247c09281831aaa131c69586c4829f103400e88d4803f072c231838b0f76007c0be89af1975019e00e831500ce2e3c18a8067003a2382090c1cb0bca33f46c8839480cf0074011831506320c44033814f024218e43d74121862a0c64188802300ce053c00e81210c7222fa090c31506320c440118067029e007409281208343116c3f081a2829f23143d681251179019e00e8023062a019c40588e5029e2312033c067003a008c18a808f0622186c0db81a311ce06fc46388bf0342236a0dfc639118a2304461844f1a3106de29d89908347116c67e81f306fa0e520d0c8d707f611d4390866306d2072c45c408f811e067e00e8c7882670c8c5c189fe825301144e8408f803a023c22080ff865e260a047c08f026603fc094801d00460c64188861b0c1e06840cf80df01c20aac4b589910a7206fa0cfc835024a26442318539128a0b741d38da90d8a1b2c36b86451b4e331418e819f034606dc0dfc63512d906de231894513220aac19281090a220cd46a641a1825203fc0478133003a068431c8991024a14e40e58463128a0b746d486c50dae0da431b8916834303fc099801d0c36037c07082ab13a5023e00e8311011d04ce00e8315062204cc45f8639117904ce00e83150266234c31c88c0826704a407f801d062a04cc0db81a1119106de18a801d01fe04a4099863911be068629b8990826704cc220832f11c211041978b8e8267049447288c70266230c1ba8413029f129446741339a2a2802094c01d004604a44bc89910a7218d44bd4129803a008c4c885390c7227aa090c63911b503fe18c801d00d203fc09087df132214e431b87dc82430c6400e80690c7203fe3e787c9132214e431a87cc80d300744c34067803a0c544fe4037802a36aa00fc0df0f7622f407080451245007618c8315003e007401b863301be27cc5ad862d13b603843f34037806e007c033831f051e00740118319062a03fc69682df05521b1436b80691b2d03fe319801e810337b40ff4037803e00dc00e862d0c66247200ec037003e0074220802306320c54188861b0252020447e8a1705ba24543dc88bb024a03fc6d481210d96282c26b40ff81be27cc07f4121894222ec14687b9122a049450b82dd1b52053c36286d706920be2040c129003e008c18c831500ce20441478a1705ba1e8443881251ad61b6436382a91aaa037c4f9886680cf04a41888828806f04a40d0813307ce0074220832f0bda007c01b83fd05b227cc1dd86a90242019a01bc1b7003a110430d84d703360684099832f00460c5401b801f0632223c319820b13b61f9c04088ea836f007422081a102660cbc0db84bb0ea106de3c4878b08a61e42099c319003a11042f681b7062a133c2208c8107760e5404c8133023106de21f8407072906860e5862e806f)))) (q (q (ReplayFast.packedGroup 6 0x42c0838c5717a230dc05782bb01de071c07140ef8cbe0f24622830b01a30f6c60040c7801e0144352835b0712159c58f8b2101a6031c62a80ef01a203da077c06f0f820d6c14980e381c637e2063c03f018e110407740d1893e0342077c753023d031e0a98b66814f00fc38a409f86a6023e1948c52801f003c01f83f0801f00fc58f8b210792003c62a820b014e0f6c028841b07b20e0c6408df9180232841fa808f065e00743698061188a2f4404f85a3189a031611c8210813f2f4404f8c58814f2c7c59081fd0b7a172c1fe82f2801f0f2420e8c5102162f44019840d007e041c22e8c3702f602bc007839f18b20ca416a83f518a6316c2d1806b07c631341328cd6813f0e84122400f815e00cc02c864f0ca2332c2cb837906a2003c0a14095820630da041ce15052101ee21c8435038501960a6871f1ab900fe05d80c118022f44431806518b603045e880c5186e02ec60080a7013e2c7c590864f0cca020c0bd809518aa01ec60980c718ae00fc628839f18b216642868b2b071e162c1a88c530a860f2c1f083b4807f1074640835b1bf202f402885170a26068421a803e818f2f4404a8c55169610dc62882d5073e316204ac39d0742314405e8c588107020c06080c5023d020e0638c53012a020a063c06518b60d8c1948b2b08c20b341254095818a30dc0bd80a7018e313405d8c0100f6304c32a85ad0c9e028404a826304be313c62580ef034e05140a48c2301a623e2077c0c7189a03141a68c3680f719542d6814d0dcd019603d8c5500ca020e62b84cd086e09ba032c0c7189a09940608bd1017630040168065018a30dc05380ee80f7020c62880c7189a09940608bd1017630040168065018a30dc053839d0fda193c03d8c5707ca05fc334407b814e031c06080bb1802031461b808318a22f44016839d0fda05b432a85ad0ca234046268b1f164204dc611814902f2072c15b807d00f6069c0c78c5318960f2411883451826067c4588caf189e013c17f854d0a9207bc1b18c9d09f504de32780c7189a099405d8c0100ca031461b80a7026e028404f83e318a629442418943190d05b632b864d0ca234045cf8c4d04ca31145768ad1041a08e460983cb028a052413b8c5318460674069868b16360f9462b413782f619a209ac065154e2f42041c0c7189a09940608bd1017630040168065018a30dc05380831696315c077c3e502fe335a041cdf908560d6c6508c81018e3134132856d01822f4405d8c01005a01940628c37010603bc1f18c53079e07a4120832308de12dc2728c2307de147438e853519ce304a077c17b014e335a041c0c5186e315421580c7189a099405d8c0100ca029c0508c57098e0f940bf86bd0bf605140a4846f05c2308a036ca9f153a1872011c5690ba20c640418023104e05c4069806d04e231ec2e082c519d213ec11783108047127c18c85d10456008a036c06d09be2e3437981e101de00a2036c37f04b1008e0da806d03be32e401183250a7607fa011c1df036a01b401182c680db127c18c85690ba201cc03688b51a3e1682011c1df035e020c24f83190ba203a40b98135026e0cec01181e9009605b2192c083093e0c6427c81e1195a008a0efc08306fe077c65487588647120c1df431f86a60f2c0c58d2900f906e60dc88ac85a718246be82d2863b065c5864317935618b44ab42e78a7632e20f0c1e703c200a20e4c561063a0b9c1ae85d10c0a137c5a2870508f60ffc18b870b194203662e681c901b235ea18ec3c104820daa18bc073062e1d443fa8c78862f0b9c38284b91a7d0afe0de82bf1bdd0abe2f185370a050496157812513cd0c1e18384c2862b17941d542d58a1a0e5a157c12505a90a1e0508286802f005c1574229845204f467640798fe601e442b4313928e1dca188c72f1455087610e887c824f049c40e430d901221a2182c80710c90b1e271802903ce0b1a13fc49508ce09fc201838108410c0e69084c282db127c0b642fb85f632e2180c0e110c90bee6b28e1c85b72234316883c8597110c227884685830b2c4334259877a1d62038c3291bf20f7a036c07100da0962111c0a116c5005600a82da81df088c077429185220b0217cc5b9174d0a460138c7480ff0a4403f420b8802082a075c0d501d502062b4808082fb116c0be41d59ada0752172c2e510b501fe037807e85cb0b9441642f589be156c382850083cb0c640f242eb81c2349c6c342119bb2218a0d2c1a512a506c60d8821082d701c4036809f02d50b861aa843e8047127c011421385ae084a16fc6270c66113216dc021071a22da114c229060a064c65142d9933e11544e742d785ae27541b88375138d0b5e1b98375138508ae302822a84fb181c13e42d59ba627ba129c25304ba157c5b842cd8bca0eba165c861094a217a157c025071908fe2ac8587047d095e028838c8137095c166809b136d0a36017802d000106b605781ac803f0dc400f41e58c0e0b2a05fc315017e288c0f287e5055e03c414642b388da315205fc1e50ad60acc05f85c911c502fe0f28a23056602fc2e48b8c85a70ce402542cb8ad2174453a428d86fe0a4a0f1c28d03c60b1a164c31301b507fe64781fe8513175414442ab87320d9421041cb81520aaa0dfc1bf03950ade05482b6858f0a341c2420583260812162c60d05ad0a36270828c857f) (q (ReplayFast.packedGroup 6 0x157c64584be813b027461b800f801e315204ec09d0012047204ecc550012304c1b1809d18a210441c9842b0f06308c57086c30571027601f875280ff01fc61b803f163e2c841e88cab06c60ca46fa83f1152a09f41b0801d168101fe05780ab17a201666a18c0080a7314c62a8bd1007e014c1f88009182600bc01f83c907a20f3c6008c51073a01fc0a2814d029630dc5b38c2280a731540048c1317a2014c1e78dc307ce31441ce84110432257a029c4c518aa00246098bd1005e015c32a85c500b231441ce841100a50166004835d03d209042e38059006e2a5423d84df070d016601f810080a7115c2158328806f2f4401b8c45007e164c2d183e70b32313462d80b104ca073432b864d1ace09ec6008231123500de02984f9006e0f9c354403789f2014c0048059070e00dc36a840304ce031a02cc03f020213e40048c13163e0f241eb83db180201640a2814d029630dc6118551031a1d2c158823d03d901660548009182600bc03e865f0b5a01640f880c681330d745788caa812b0024609842b1c09016626a8059186d01c6038835d19420e3c1948009007e2c7c59083cf10ee068c27280d902020fc44f289f3070d023e0048c13007e062469d86791b9e34045728c3680e30f3c194803f052a32aa02dc17b0012304c055803f1aba019433c84c51a0203445724059898a13340d4817f18ad00b600480751825008e0048c1307920f445728c00801f066c0048120801b11c435a4009801e002400680250726285c122400d81ae0354012808f18a200b462a8b1f16420e6c02c4009811e31440168c55007e00241ce871517a1002602d800f0012133c62b400980e2308c0168c55001e131421781330d02327c300865508ae10340118009001e00fc59082f1180233dc006812c80e3016c01f8dce80b700b401f8715023d003600682bc80b3327462c402d8012003c58f8b2100b200b46288051083a0d6c04e86a51aa2035424b856700e20e5426e8bb2805b016c007810b17a20164600802d0152131426a84cd186e315c0bf809518a60f841a983cb0132308c05381ad017e027c38040bf98a600241d9846f02aa064c627834519923132053c699013f2e7c431409982920c7a04ac00f08c20ca202dc231007e003c004810b17a20164600802d098a2c7c59084d509a2133461b8c57008e05fc34b8b190f7e052400e8c2306520e4c06983650275016601f800f0012042c5e88b1f164233dc096856b00b2311401884d5099a0f4458c8c3718ae314c1268247015e05fc1f0806b189a312c12f8cd680b3003c01f8009025a125c67b8b1f16420942004c08f18a200246008161186e0564611817902ce003c24c8145098a00fc58f8b21012a2f4401980af03521a645cf805b00b231641ce859f18aa0fcc1ee8b18812b002460081591846059c0248145001e00fc58f8b210216315404a8089156a0fca04ac0cf098a2c7c59083d107ba314c6458c5708e210bc1f082a080130024628808f801e37e450b8cb88073316c1328c4c8013002405480ab012a2f42004c0090856003c01c8145098a023c03e865f0b5a07040da8c36811f0f2c04740098072051404c865f00fa0f241e58c53195611bc04f8c230302002204fc8771956003c01f8b1f02b605bc1f94099828a003c2628c9f0b5a0ae40e08c2302a630da03fc2f101521caa03dc5930b4616646268c5b04ca359a02ec05d17a1008e0818bd0801f029c05f80a702162f4403d802318a203bc03f800f073e038c62c853908c60e5a03fc02318a200fc1e4812d01d23002007c0a701de01ec2318317001e265c0d287d2801f008c628842b013e003c053842b01e2042c5e8802318a200cc05780590ca2165c327866501de110406f837907f2105438487130652314c04c8c2300fe03dc04d83e115f903de2158441163e2c8462b843311221d5c2eb87470a1e09ca04cc665199615bc0c585e10865003e07780a700f6003c04c8463072503be0cd807b014e00fc590810b17a202bc07780f702ce05a41fa80fd0d9903de077802318a2029c0858bd10066051403d803f1802185c074807d0cba2e7c02d8c5901c614e41f8838f093e0f7a077c02318a2029c0858bd10066051458f8b2102ba056c0ac8c0101d201f432e8b9f00b631642cf80e281d300fc1e483cb1a7e346c629407b8496038c053800f020e30dc0bd810b17a202bc236842b0046314401f8b1f16420e7c62c84370b32168c1f8807b18ae316c62680d507ca09945668c2301de03a4078807e81df127c0ad859e81d32f4405782bd026a3002071c03f07e9031e2a081b718b1029e0118c5118aa029c5e8839d0496038c4a280c681c7315c4a28c550046314401f80e9186e038c1978399003633ba074c10317a20e74217831681c7008c628803f0652314c1a983e10aa62f44019839d015e016404d864f08de19941d980d187920fc2063c99d023502fe0838c36804701440078b1f16421a94011809d01aa320426e8bb318e6178c14f82b2813b1dbc02886a506b60e2434e81e3194e02fc1ca85370a6a060c1428c4c80471dbc074800f00a21a941ad838900521f040638023013a06ec27580d1007e0a0a068cc450792313433580d0813b315401f809d18b21d4c5e883a1108a212422882cb062a2142063c00f00a20d6c1c48145018e308c58f8b211696) (ReplayFast.packedGroup 6 0x20c201ec511041100e624d817c806f18dc16d403185f625ca017c04907d100b60188cd6804b26441cb401b85da287a007c49505010016173800f0ac20f9c01b802d091a00142e8827d005e009400d8d47067e35141878cf519a900be007802d0e9a0e4a016c561178200ba002c5d10ac2003c13e8607051200141f381e5005a0fb465c8b070a7600dc4bb8e0f099a056c3f88d5f023100de1ff835e805f0f9c00283c0801f0b9c00740238fc61f641d687d4801f003c009c46b1971003e2b0800f0046006c0094023941e13f2007c56107ce003c01684d7092a008c36e84fa80471384009c4dd0729003e007853500460e5a007c0230986004c1f380050786065c025800e8027174401b83e7000a0f0c0cb804b156a00b405084e3005e004c2b085a50b2213340408ce31bbe079c6af811f05de06c413f80eb15f100be29d802307ce00141e185610986065c025800d0b2200bc2d2400d8a7615840064037997200dc266832e806f15840028023197214ec1818c88802700dc0098312806f028c261400f899617442d085611a4209244f2800e805f15842e8853b1aae132c26685a109861fc41248d20805b32e401680050ac214ec26a84d3065e140c17c8c89049232da016c561197214ec23587f0801f0e546408367085100161f3800501f232e2002c2e70ac20fb426f84fb168a003c24c849509a2134c0028d5f02320ab41134005805a158426f84fb001e12544e58cb106be123417a870509a2126419080230ba2180c0178141040a00140ea85ef040e0b42017c3ed001e134426584d30de602941118198801f158426f8b450c0a174406e81c90a0215540e98243001e07aa016c5a3039216743e540239972004e29d8d56801f175453c400d89ba37e427d400980262f440168c37001e314c0358009182600fc0068c51004610ac01b8c5707c200bc1cf839d18b2315426a83f50196062401c85a314fa02c4626402f806e315c01180091826004c5e8802f012a327c32a805c806f008c0098009086e0472011c02d186e00dc0118c570322080a01bc39306ca0e5c0068c5100262f440168c37001200fc1cf839d18b2315426a81fb07ea2c9402940238012304c0098bd1005e01740078c5307c2008c1c98025001a31441a9802d186e193c33283b3031611bc611818d027a06d404d40238726006c0068c51001e314c01f8b1f16420f241e58047180100366f8800d002600fc01183f1006e0fca011c3c916422c7c01f803d1802003c629800d017a316c1f1801317a200b461b802318ae133c02a402380262f440548009182600bc0c4808f1a76308c33c814b1bd500360098bd1005a30dc0078c530012304c01f8b1f164231646fc803d180201641d08c55004607ec62b83c9031202540478679184634cc00640598012304c065801317a20bc43278ccb01f60ae46f4818900b500f61ed804d008d004e0168c370222334c62a8c51007e018c6af8c4500b2002460980cb001e314c1a9803d005a30dc035807b002615cc326867900e101ee0078c5306a60f2c0048c13082200f403e837b019600b461b81d701ce19bc03d867280fb0024609802d186e1bd4378807b8c9a332c038cd7718ae01ec2a8406380c600246098c5518a210440078c5306a600f40168c3718b20e6c6a18c0107960de43788ccb1aee1c1c62b40638012304c62a8c510822003c6298353007a00b461b803f163e2c840a281b507e2154c06583c9093e158c07283df0cea058c05b85ff18b20e6c1bc405b98ae308c627803f00de1bf202ac02d186e00fc58f8b2100aa15441ed83d70b3e00e460080a9159a308c0ab8b6680ab133c1f84047808e0fc4043891111b1011e1ee80470fed014e29c846c805b00fc016842b00a636dc5e8405380aa0024560402d8012304c6ae802d17a2016c02c402d993e195401640398b46166401c40418d0a09b435d403584ea12f2011c437099a0fc41fa8393112212f424882cf0fde11b2007c00f0046378462b4023806a30dc0bf80411802002460980ab007e0ca421580950cf2019468084c500460fc2020c3d1001e00fc5648328806b003c01a8c0107a207ea01ac00f02220024609803f006a052c6e78c22806b2f4405483290012304c0388c51007a003c0fd84370792315c03e877f0129003e004809d1802014c020800f18a20f5404c400f80fe05141b180351846003c62b81850012304c066809d1802315435c866f00c604ac23783d1077d01fe04e8c0100a6010401f8af480a7027460083a500fe014a007c09d18020f440048c13006a308c066809d1802315401f809f18a2003c0458089016a051400d8bd10d72063c1df866f011a11bc374400f8012304c04f8c51006a308c04e8c0118aa00fc007801b00820efc5e8846f073a0cb40488c36801f027c6288009182600d461180cd013a300462a803f010e051435c866f00c6003c61b8165014e0f0c23781810255029e18c8b1f1779027e04e8c01007e2c7c48d83d3192a1e9c049c319177900d604e8c01074a00fc58f8b2107a200d40a2875b010e2d045e88053003602c405783c1189a30dc2af824d191a2d9a01ac09f090a2c8458f803f013a30040498c5707a231540538035031a1d6c6f68c3717a206ac62840a7807e346a04fc09d18020f44655409387a2120c0ca832301262ccc00d815f0112))) (q (q (ReplayFast.packedGroup 6 0xf245338cdb018a2c3a001c0030001002e00080110b9e174c0058b5d086e1334236400b9b660e7c0008b770ba2175400c83c907ce007c5da800b071e0f44282851114ce2cb415f8b0f03da08c4108400b800236cc5bb801907ce007c1cf8bb5004610ac2cc8bb704ca0fac1e480b10ba2173c5d083530a7e0f8c0008b770b2614142888661165a15140058b49063a2e12011cb7700020f9c30985b5065200d200fc5cf0ba610dc23640198002000c00c4015828a04f2001c6130b6a378421b84cd006900060008db3003e000c5bb86130ba2173c2e985d50b6a00541f384d7070e00641ce8033072e0ca411f8105036a121c5c882df1522017401140338b5e16d421f40198ba2174c1c381b31729005600080331b66184c2e885d30b6a00540208363090e012c5ca8019024a0dd41604019800636cc0008015003201042e885cf00a5012e2d785cf0ba616d421f829e808316bc2da843f07250066053809e802b000401980030022184c2e886150ba618441c383db06b637e400a825719b6012c00b80b514ce2a5c02f829b15d1005e587844b14f500062e985d10082007c2da85cf16ee0e1c1f3835b19b60f6c1e78c8105c61a9400c80110c2a012c00b8613090e16dc089810d02ea08a4116806300060a34236842b01520f24019805b02fe015c108864f009e000202dc211148d010600f803300062ddc020805b07ce17442e78db30ba602fa02dcdb300062ddc00f803300820e7c08985cf0ba611b4215810d00b6004456b8aef14ee02c42cc81891a762bcc6a7826507ca01c202dc01f0b9e174c086846d085636cc0018b77006601041cf80110c26185430880af02fe016c543806d0b322a8413283e5005a01fc0408a7b056a00f453f405b806605fc2e785d308da10ac00180750c9e013e6658d3a8083044c00885cf0ba62d5c571804107ce11b4215810d152205dc6ae404182262b8c0bf801116ae02c42e785d3008211b41f8842b021a02ec5488a6109920192020c04107ca0f845ce8b91071e161c43b404182262b8c1f6801116ae164c3b7804116fe02940c98abf052e2e442388147021a2a42019c01f00062ddc6d985d10b5e173c2e985b500662ec421f839d019a0a7a019c11315d605ec0088b61009e2eec2cc8bbf04ca02c42e785d500b62e5c019808907c62e941c78329012e14142158b310dc209e202dc01116c209942e885d3070e0f3c1ed8ba5013229a2027c01116c236cc2e885d3073e2e5c715835b070e29a466d83c9015500ee222803a803f36cc04e805b003e36cc001809d073e2ddc03b842b00222d4c5bc81890b322dec13283e500222d4c058807b0c9e01f464f86130c2a18440e68d3b01022c0c026804f0011027600180110ba2174c04e8b5316da38ac1ad838719b6296c1e480c51605027600f85af0b6a10fc230809c80ef36cc00885d10ba62d845ba80770792016c5cb8e2b06b6336c53480ab818a2c4202dc5d50ba2173c2e9805a80ef2dd42e885d3070e02ac5cb401f96ee007c03b80c7176103361f38387172d031e2e885cf0ba637e46d9846d172e0f9c05fcca705ad01de00f80031bf22e5c1ce8db2803f000c5bb80110c220624063842f017e0bec00f8b5d00ee2cb40dc8dbf0b49007e2e785d308da004430985d10b9e174c2ea85b507ce13546d9838701560b94182821d16ae2b8c00f8329069614ac2438186817f17442e785d316e637e42368b6d07ce02fa063cb770b9e174c063829f16ee031c2e785d5061a173c2e9846d16e5031e2e885d307ce0e1c2e785d5061a02fc5b640038c2616bc2e785d30baa16d451a8003146610fc217803b14120a7c26b8105061a2892001c0030ba62ddc2e7846d07ce17441c38a2d017f329c1094003946a11846d9842b031217442e785d30baa000c51280bf1422041c34d8a09079234ec33c8d01018e016c51640c7802228842e885d31c560d6c66d8a0515a2285205fca251b66004451085d10b9e174c2ea819b0696045c417821d06ea02445164003831200445108b77022604345088a09016634ec33f8d4f0c9a33cc05f859914760f9400140bf802228845bb85930c22169405f85050b0e146450c82611be62ae413d8a15143a08c465740bf947217442e781be817b0e6c1cf8a3280c700440318a57149608cc52940b7802228841ce8b56816b36cc2e9808f1145014630986150c2236cc0538df91b9210ac028803b00d902a600880b10152295a055c5d10b9e174c2ea821d060a0ddc17240a787420e745cd409f972a0e7c5da404f809e077204ec5cf0baa049a04dc3751b6500465bb8011199102661f1813e812b173c2ea82e881230144352408f88a6264a025ccdb00950016002800d18f1009670f8834801b14ec4c8800d0a760092046c6cd197101662f18cb880830164020402d80b200b2045c0590d79000e02c80028113016466b408780b22c72042c0591625020602c8abc80ff0164442407d80b20d3a03dc0590cd101c602c8cfa80d701642bb401b88d2006c07a85bd0b7e108c30d882280c7018c11b82391671018e57d823515fd017e055814d02fe2d4403a405d8602203a02dc21d06ea0c1202cc76d0c5a1dd202ac01d051e017c1404053872214fa014c029053a0882026ca8915161872025c387071a01340fa404999021092023c085010e007410a403f8c5a) (ReplayFast.packedGroup 6 0x1364010874f0da2176c36c87c30d8a161401682b50af215fc2b6883b0fd600c42ac83271042008c17b8029005607dc065820f0436076c1e286b1074a01ac025835880430044009802f05160fdc010882f001e108c21080df06da00cc39c865b004d00860088021005d00ce28f8a8e8043136404d851f09e21cdc39c86470c96196c010840f00990046316802f05160ad4019882f009e20c41518010806714140008396805b00bc14585d9005a076436486c50c7e1b3c27985070c42008a018c26b0f6e089419e85c9018500be2ba862d106e001416d402180420802008c1c5002100b601082a6805700846d440298042367a00dc01b0021009e01082a880470084161401380260042010c2dd0021007e6688cb8803b140c65c401b8bee32e2009c5f91971003631680028017264465c400985b618a4001400788d232e2001c875002a32e4001801f10ba003443f80131082204400d849900561ff4003886700120072003ccb9001a21fc00f800710b9002665c800d10fe007c42e884106ee13d46b2881e800f2044005801a800732e4006887f003e217400a88110036000c0058866800732e4006887f003e217400480151022006c44484db1aca206c40f84a10516001c001886b0bc200ca006ccb9001a210200fc84107ce00da00ec8830c6e0cbc16d401b99721e841518031003a006c433837708d6038401682990bce16a4281851f00d1007665c82a3003a219c1bb8d650059007665c8465000221ac420863705b6002419788831aca177426c881f051601042168730803732e423288410c6e0b6c1978017801e000435782aa802b32e41768010801b003401b40119c3e004441a8d25002332e450b8a130bc60e5a007c00f092a21d2007c4951a6d001e1d68034800332e4000845b009200044f9845b01fd00060288001000e12541698054800f0ff42f2845b000e05f401c802700be10fa003c45b00b6006c0008007007603b407983fd047617941c8843f001e048c033801719f9003e1fe85e508b610fc02d801b0002001c01d8391066603b4079801d0476014401483391272008c00a803d00220114007802710ee33f42b582a504b5004600e80a1050e011c00f400f808a009c021400780b6179422d8a44800300041428063092a05f2000c5e508b6140c22d800100c2001a000c00f07fa08ec00d845b01be016c2f280510c1a186c013849b0aae0b7421f8123008a065c02980010612083c4c08ba3025e004410f8cf0802301e431586391141001e02d83fd047605f429e8cfd001e03b407985e508b607cc21f83910042001c00b83d50fd23654021400788b6016c1fe817d0a7a0e4400785e5087e33f4003805d00210086037807300ad003e07680f307fa08ec06f801b00b617946dd8a1704d21254007802f19a6147c16e836d02fa008429e800707b230bc18d80170ece1dc427b876480c70ff42f2845b1a420a140be8027008a10fa030c1091289017e69f804480bb0ff411d801b00b6073c20f83cf00720f64094808d00860bf418d405b88b60abc02d8cfd07020e5202dc00d092a260a02bc0a30085014e29c898280a3054465c40338066324a01ac03508e619041e6404f8066026c127404d874636ca025c36f1b65011623784be800712dc0014027891e000a005ca27001500860108026808713044a684be80472d1c011402f805e2d02016c867103e00b4408400180020e52013c027008901062918db2807b157c05c403b9c2a05aa01ac3711b6500ce2228db2805b0a8c01887a105d60fec1fc8003042e21aa000c00103f100ae000809280470004041401f8002094a00cc00105e5005e0008b2e802b00040e8401180023272005c23b0b9632fc16480db060e206a004c3731b65000e32188708003000c0008109003236cc0058441002231fc6a1802b021e002457f8a4b002e29ec56580ad098a00ec68140098c2a000400886111a86006412e80148007025400080c11b66000c5b68d63001204c41c9400980222d4c581800b07362de40a78009037a11042e885af0c2a173c2e986110b6a10ac21f813916d2065c5868255167a329c11988ab06ea2292005c0010182358c00080110c26174430a86110baa350c030825d0086008c08a810f00162c3c533801f15d1008e2e785d505d21844008861504ba000430985d10baa2dcc581804d14b6044456d801f82ea1e4a005c001022a002a00cce010001005665385d10b9e1754427400b82122a5a001c0010ba2174c6f24001802a000c6d9800b07420e74220800116ee17442e984cf07ce01441c38599016e2e7457180b102f600641cb8329072636fc2828b91004e046408f8b270f460f8c0438b088033000c6d9800b073a17442e9801516ee0f9c1c38001099e2b8c0bd80b7074201442cc8b9d04ca02c421584b719562e441f1808100fe00b459382b5007a2c2200ac0031b66174c2e7808f1259002e0018db316ee17442e785d3001628b400a829f07ce0b7c16b4015802228845bb8db3000611040058a2d017a28e42cc8a3b04ca00042158019098a133c6f384b707ce284465580b302f628bc1f18085159a022c0648015141900660018db3001628b42e885cf0ba60b641ba89928017000c5bb85d10ba60e1c1f3844b01222822001c00b000628ca005c0110ba2174c005800316ba2e541c38e2b06b6)) (q (ReplayFast.packedGroup 2 0x840038003001e002c01f400f8082026c001800f0e6600ca007c0110bbe136439d8508800f333c145804e8003244c0008007003a016400b40018002004c00d800f004610842e185cb0031008e0008df880430bec70c40118c5a004417d88148023005431688010c5a004401784eb0a0a14f414585d9005e) (ReplayFast.packedGroup 0 0x15001a0094004801f107200040048003000a386a000c0010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27675 : (runProg 6 (evenMask 217) (s27675,get4 s27675 0) p27675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h11 h20 h64 h75 h76 h84 h87 h96 h99 h100 h103 h104 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u35 := (R u99 Z1765 99)
  have u40 := (R u104 Z2030 104)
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
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s27675 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5075 u20 20) u84 84) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z943 u3 3),(R Z5870 u127 127),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u121 Z2117 121),Z6961,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3121⟩,⟨⟨Z272,(R (R Z5185 u20 20) u84 84),Z272,Z272⟩,⟨Z1224,Z6120,Z1224,Z1224⟩,Z2334,Z3430⟩,⟨⟨(R u11 (R Z519 u3 3) 11),(R Z5434 u96 96),(R u11 (R Z519 u3 3) 11),(R u11 (R Z519 u3 3) 11)⟩,⟨Z1487,Z6360,Z1487,Z1487⟩,Z2611,Z3665⟩,⟨⟨(R u11 (R u7 Z716 7) 11),(R Z5632 u96 96),(R u11 (R u7 Z716 7) 11),(R u11 (R u7 Z716 7) 11)⟩,⟨Z1746,Z6572,Z1746,Z1746⟩,Z2848,Z4408⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5102 u20 20) u84 84) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1054,Z5986,Z1054,Z1054⟩,⟨Z2183,Z7316,Z2183,Z2183⟩,(R u64 Z3220 64)⟩,⟨⟨(R u71 Z320 71),(R (R Z5246 u96 96) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1282,Z6166,Z1282,Z1282⟩,Z2401,Z3491⟩,⟨⟨Z599,(R Z5510 u96 96),Z599,Z599⟩,⟨Z1555,Z6412,Z1555,Z1555⟩,Z2668,Z3741⟩,⟨⟨Z772,(R Z5668 u100 100),Z772,Z772⟩,⟨Z1838,Z6658,Z1838,Z1838⟩,(R u104 Z2920 104),(R (R (R Z4920 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5126 u20 20) u84 84) u96 96) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,Z6032,Z1105,Z1105⟩,⟨Z2242,Z7464,Z2242,Z2242⟩,Z3320⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5340 u96 96) u100 100),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u11 Z1361 11),Z6272,(R u11 Z1361 11),(R u11 Z1361 11)⟩,(R (R Z2452 u103 103) u127 127),Z3548⟩,⟨⟨Z650,(R Z5558 u127 127),Z650,Z650⟩,⟨Z1611,Z6460,Z1611,Z1611⟩,(R (R Z2718 u84 84) u100 100),Z3818⟩,⟨⟨(R u1 Z823 1),(R (R Z5707 u100 100) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1920 u103 103),Z6708,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u121 Z2958 121),Z4975⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R (R Z5150 u20 20) u84 84),(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨(R u7 Z1135 7),Z6070,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u76 Z2275 76),Z7674,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3378⟩,⟨⟨Z459,Z5400,Z459,Z459⟩,⟨Z1398,Z6316,Z1398,Z1398⟩,(R u121 Z2541 121),Z3608⟩,⟨⟨Z689,(R (R Z5596 u96 96) u100 100),Z689,Z689⟩,⟨(R u65 Z1695 65),Z6522,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2809 126),Z3881⟩,⟨⟨Z897,Z5796,Z897,Z897⟩,⟨(R u7 Z1992 7),Z6887,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3034 57),(R Z5041 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5079 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z5958,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u121 Z2125 121),Z6997,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z296,(R (R (R Z5189 u20 20) u84 84) u127 127),Z296,Z296⟩,⟨Z1235,Z6130,Z1235,Z1235⟩,Z2344,Z3446⟩,⟨⟨(R u76 Z586 76),(R Z5441 u96 96),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1497,Z6370,Z1497,Z1497⟩,(R Z2634 u35 35),Z3707⟩,⟨⟨(R u11 (R u7 Z723 7) 11),(R Z5640 u96 96),(R u11 (R u7 Z723 7) 11),(R u11 (R u7 Z723 7) 11)⟩,⟨(R Z1760 u100 100),Z6592,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2872 u103 103) u127 127),(R (R Z4512 u100 100) u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z5114 u20 20) u84 84) u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1072 u87 87),Z5994,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2188,Z7349,Z2188,Z2188⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u7 Z335 7),Z5296,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6238,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2413,Z3505⟩,⟨⟨Z620,(R Z5517 u96 96),Z620,Z620⟩,⟨Z1564,Z6420,Z1564,Z1564⟩,Z2678,Z3754⟩,⟨⟨(R Z780 u12 12),(R Z5678 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1874,Z6666,Z1874,Z1874⟩,(R u57 Z2946 57),Z4935⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1113,Z6044,Z1113,Z1113⟩,⟨Z2247,Z7561,Z2247,Z2247⟩,Z3324⟩,⟨⟨Z387,(R Z5346 u96 96),Z387,Z387⟩,⟨Z1372,Z6292,Z1372,Z1372⟩,(R u64 Z2464 64),Z3568⟩,⟨⟨Z654,Z5568,Z654,Z654⟩,⟨(R u64 Z1616 64),Z6478,(R u64 Z1616 64),(R u64 Z1616 64)⟩,Z2755,Z3825⟩,⟨⟨(R u65 Z847 65),(R Z5752 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,Z6739,Z1924,Z1924⟩,(R u121 Z2962 121),(R Z4984 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5163 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),Z6090,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2284 76),Z7755,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3386⟩,⟨⟨(R u76 Z467 76),(R Z5416 u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u76 Z1423 76),Z6334,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u121 Z2548 121),Z3613⟩,⟨⟨Z696,(R (R Z5607 u96 96) u127 127),Z696,Z696⟩,⟨(R u65 Z1703 65),Z6534,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2816 126),(R (R Z4131 u20 20) u84 84)⟩,⟨⟨Z910,Z5817,Z910,Z910⟩,⟨(R u104 Z2071 104),Z6891,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u121 Z3058 121),(R (R Z5057 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1025,Z5970,Z1025,Z1025⟩,⟨Z2151,Z7091,Z2151,Z2151⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z306 7),Z5208,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1268 121),Z6138,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u126 Z2382 126),Z3456⟩,⟨⟨(R u76 Z590 76),Z5484,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u126 Z1535 126),Z6390,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u99 Z2649 99),Z3715⟩,⟨⟨(R u71 Z740 71),(R Z5650 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u99 Z1805 99),Z6606,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R (R (R Z2877 u87 87) u103 103) u127 127),(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5118 u20 20) u84 84) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,Z6008,Z1076,Z1076⟩,⟨(R u11 Z2208 11),Z7384,(R u11 Z2208 11),(R u11 Z2208 11)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u7 Z340 7),Z5313,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1337,Z6246,Z1337,Z1337⟩,Z2425,Z3521⟩,⟨⟨Z628,(R Z5526 u100 100),Z628,Z628⟩,⟨Z1578,Z6438,Z1578,Z1578⟩,(R Z2690 u20 20),Z3775⟩,⟨⟨(R u76 Z791 76),(R (R Z5686 u100 100) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1888,Z6690,Z1888,Z1888⟩,(R u121 Z2950 121),Z4952⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1121,Z6052,Z1121,Z1121⟩,⟨Z2254,Z7589,Z2254,Z2254⟩,Z3352⟩,⟨⟨(R u11 (R u1 Z402 1) 11),(R Z5353 u100 100),(R u11 (R u1 Z402 1) 11),(R u11 (R u1 Z402 1) 11)⟩,⟨(R Z1388 u75 75),Z6300,(R Z1388 u75 75),(R Z1388 u75 75)⟩,(R u104 Z2491 104),Z3574⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5586 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,Z6492,Z1659,Z1659⟩,Z2767,Z3837⟩,⟨⟨(R u65 Z854 65),Z5772,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1954 104),Z6808,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4990 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z6100,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2310,Z7837,Z2310,Z2310⟩,Z3413⟩,⟨⟨(R u76 Z480 76),Z5423,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1447,Z6344,Z1447,Z1447⟩,(R (R Z2581 u54 54) u58 58),Z3632⟩,⟨⟨Z702,(R (R Z5616 u96 96) u127 127),Z702,Z702⟩,⟨Z1723,Z6548,Z1723,Z1723⟩,Z2827,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R Z914 u84 84),(R Z5834 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z6897,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,Z3071,(R (R Z5065 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5094 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,Z5978,Z1044,Z1044⟩,⟨(R (R Z2162 u46 46) u58 58),Z7148,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z315 7),Z5227,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),Z6158,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2390 126),Z3471⟩,⟨⟨(R u76 (R Z594 u75 75) 76),Z5492,(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨(R u126 Z1546 126),Z6400,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u99 Z2658 99),Z3733⟩,⟨⟨(R Z754 u75 75),(R (R Z5662 u100 100) u127 127),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u103 103),Z6620,(R (R u99 (R Z1817 u67 67) 99) u103 103),(R (R u99 (R Z1817 u67 67) 99) u103 103)⟩,(R u104 Z2910 104),(R (R (R Z4909 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5122 u20 20) u84 84) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,Z6022,Z1088,Z1088⟩,⟨(R u99 Z2223 99),Z7419,(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u71 Z363 71),Z5320,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u11 Z1347 11),Z6256,(R u11 Z1347 11),(R u11 Z1347 11)⟩,Z2431,Z3531⟩,⟨⟨Z641,Z5538,Z641,Z641⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z6450,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,Z2697,Z3783⟩,⟨⟨(R Z808 u96 96),(R Z5694 u100 100),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1897,Z6700,Z1897,Z1897⟩,(R u121 Z2954 121),(R Z4965 u127 127)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z5142 u20 20) u84 84),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1126,Z6060,Z1126,Z1126⟩,⟨Z2269,Z7595,Z2269,Z2269⟩,Z3372⟩,⟨⟨(R u65 Z430 65),Z5380,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1392 u75 75),Z6308,(R Z1392 u75 75),(R Z1392 u75 75)⟩,(R u57 Z2509 57),Z3593⟩,⟨⟨Z683,(R (R Z5590 u96 96) u100 100),Z683,Z683⟩,⟨(R Z1680 u35 35),Z6504,(R Z1680 u35 35),(R Z1680 u35 35)⟩,(R u126 Z2800 126),Z3861⟩,⟨⟨Z882,(R Z5787 u127 127),Z882,Z882⟩,⟨(R u104 Z1962 104),Z6870,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u57 Z3029 57),Z5034⟩⟩,⟨⟨⟨Z267,(R (R Z5179 u20 20) u84 84),Z267,Z267⟩,⟨(R Z1204 u20 20),Z6112,(R Z1204 u20 20),(R Z1204 u20 20)⟩,(R (R Z2320 u46 46) u61 61),Z3424⟩,⟨⟨(R (R u11 (R Z514 u3 3) 11) u12 12),Z5428,(R (R u11 (R Z514 u3 3) 11) u12 12),(R (R u11 (R Z514 u3 3) 11) u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6352,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2602,Z3653⟩,⟨⟨(R u7 Z707 7),(R Z5625 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,Z6562,Z1734,Z1734⟩,Z2836,Z4200⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z5842 u127 127),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R u57 Z2086 57),Z6920,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3117,(R (R Z5070 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5076 u20 20) u84 84) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,(R Z5872 u127 127),Z958,Z958⟩,⟨(R u121 Z2119 121),Z6967,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3123 u128 128)⟩,⟨⟨Z293,(R (R (R Z5186 u20 20) u84 84) u127 127),Z293,Z293⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z6122,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,Z2336,Z3441⟩,⟨⟨(R u76 Z583 76),(R Z5435 u96 96),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1490,Z6362,Z1490,Z1490⟩,Z2612,Z3666⟩,⟨⟨(R u7 Z719 7),(R Z5635 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1755,Z6580,Z1755,Z1755⟩,Z2849,(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5107 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1056,Z5988,Z1056,Z1056⟩,⟨Z2185,Z7322,Z2185,Z2185⟩,(R u64 Z3221 64)⟩,⟨⟨(R u71 Z324 71),(R Z5256 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1288,Z6168,Z1288,Z1288⟩,Z2402,Z3498⟩,⟨⟨Z606,(R Z5511 u96 96),Z606,Z606⟩,⟨Z1557,Z6414,Z1557,Z1557⟩,Z2669,Z3750⟩,⟨⟨Z773,(R Z5670 u100 100),Z773,Z773⟩,⟨(R (R Z1839 u35 35) u40 40),Z6660,(R (R Z1839 u35 35) u40 40),(R (R Z1839 u35 35) u40 40)⟩,(R u104 Z2923 104),(R Z4924 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,Z6038,Z1107,Z1107⟩,⟨Z2243,Z7475,Z2243,Z2243⟩,Z3321⟩,⟨⟨(R u71 Z368 71),(R Z5342 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1363,Z6278,Z1363,Z1363⟩,(R (R Z2453 u103 103) u127 127),Z3550⟩,⟨⟨Z651,Z5559,Z651,Z651⟩,⟨Z1612,Z6462,Z1612,Z1612⟩,Z2719,Z3821⟩,⟨⟨(R u65 Z840 65),Z5715,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1921 u103 103),Z6710,(R Z1921 u103 103),(R Z1921 u103 103)⟩,(R u121 Z2959 121),(R Z4978 u127 127)⟩⟩,⟨⟨⟨Z194,(R (R Z5151 u20 20) u84 84),Z194,Z194⟩,⟨(R u7 Z1137 7),Z6078,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u76 Z2278 76),Z7682,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3382⟩,⟨⟨(R Z461 u12 12),Z5401,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1401,Z6318,Z1401,Z1401⟩,(R u121 Z2542 121),Z3609⟩,⟨⟨Z692,(R (R (R Z5597 u96 96) u100 100) u127 127),Z692,Z692⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6524,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u126 Z2812 126),(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z899,Z5797,Z899,Z899⟩,⟨(R u7 Z1993 7),Z6888,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3046 121),Z5052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5081 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5960,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u121 Z2126 121),Z7005,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3197 126)⟩,⟨⟨Z297,(R (R Z5190 u20 20) u84 84),Z297,Z297⟩,⟨(R u57 Z1239 57),Z6132,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2346,Z3447⟩,⟨⟨(R u76 Z587 76),(R (R Z5442 u96 96) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1498,Z6378,Z1498,Z1498⟩,(R u99 Z2642 99),Z3708⟩,⟨⟨(R u7 Z725 7),(R (R Z5642 u96 96) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1761 u100 100),Z6594,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2874 u87 87) u103 103),(R Z4588 u127 127)⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z5115 u20 20) u84 84) u96 96) u100 100),Z35,Z35⟩,⟨(R Z1073 u87 87),Z5996,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2189,Z7358,Z2189,Z2189⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u7 Z336 7),Z5301,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6240,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2415,Z3506⟩,⟨⟨Z621,(R Z5518 u96 96),Z621,Z621⟩,⟨Z1566,Z6428,Z1566,Z1566⟩,Z2680,Z3756⟩,⟨⟨Z782,(R (R Z5679 u100 100) u127 127),Z782,Z782⟩,⟨Z1876,Z6668,Z1876,Z1876⟩,(R u57 Z2947 57),(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,Z6046,Z1114,Z1114⟩,⟨Z2248,Z7568,Z2248,Z2248⟩,Z3325⟩,⟨⟨(R u11 (R u1 Z389 1) 11),(R Z5349 u96 96),(R u11 (R u1 Z389 1) 11),(R u11 (R u1 Z389 1) 11)⟩,⟨Z1376,Z6294,Z1376,Z1376⟩,(R u104 Z2482 104),Z3569⟩,⟨⟨Z657,Z5570,Z657,Z657⟩,⟨Z1623,Z6484,Z1623,Z1623⟩,Z2761,Z3830⟩,⟨⟨(R u65 Z849 65),Z5754,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,Z6775,Z1931,Z1931⟩,(R u121 Z2963 121),(R Z4987 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z6092,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2287 76),Z7763,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3388⟩,⟨⟨(R u76 Z469 76),(R Z5417 u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u76 Z1430 76),Z6338,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2560,Z3615⟩,⟨⟨Z699,(R Z5610 u96 96),Z699,Z699⟩,⟨(R u65 Z1704 65),Z6536,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2818 126),(R (R Z4136 u20 20) u84 84)⟩,⟨⟨(R Z911 u84 84),Z5820,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u104 Z2072 104),Z6892,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u121 Z3059 121),(R (R (R Z5060 u20 20) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z5088 u20 20) u84 84),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1027,Z5972,Z1027,Z1027⟩,⟨(R (R Z2157 u46 46) u58 58),Z7097,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z308 7),(R Z5209 u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1270 121),Z6146,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u126 Z2384 126),Z3458⟩,⟨⟨(R u76 Z591 76),Z5486,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1536 126),Z6392,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u99 Z2651 99),Z3716⟩,⟨⟨(R u71 Z745 71),(R (R Z5651 u96 96) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u103 103),Z6608,(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u103 103),(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u103 103)⟩,Z2878,(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5119 u20 20) u84 84) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,Z6014,Z1077,Z1077⟩,⟨(R Z2210 u35 35),Z7392,(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u7 Z342 7),(R Z5314 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1339,Z6248,Z1339,Z1339⟩,Z2426,Z3522⟩,⟨⟨Z629,(R Z5528 u100 100),Z629,Z629⟩,⟨Z1579,Z6440,Z1579,Z1579⟩,(R Z2691 u20 20),Z3776⟩,⟨⟨(R u76 Z795 76),(R Z5687 u100 100),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1893,Z6692,Z1893,Z1893⟩,(R u121 Z2951 121),(R Z4953 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1123,Z6054,Z1123,Z1123⟩,⟨Z2256,Z7591,Z2256,Z2256⟩,Z3353⟩,⟨⟨(R u65 Z418 65),(R Z5356 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,Z6302,Z1389,Z1389⟩,(R u104 Z2495 104),Z3581⟩,⟨⟨Z679,(R (R Z5587 u96 96) u100 100),Z679,Z679⟩,⟨(R u1 Z1666 1),Z6494,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2769,Z3839⟩,⟨⟨(R u65 Z856 65),(R Z5773 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1955,Z6825,Z1955,Z1955⟩,(R u126 (R u121 Z2997 121) 126),(R Z4991 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5176 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,Z6106,Z1182,Z1182⟩,⟨(R (R Z2316 u46 46) u61 61),Z7839,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3418⟩,⟨⟨(R u76 Z481 76),Z5424,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1458,Z6346,Z1458,Z1458⟩,(R (R Z2582 u54 54) u58 58),Z3633⟩,⟨⟨Z703,(R Z5618 u96 96),Z703,Z703⟩,⟨Z1724,Z6554,Z1724,Z1724⟩,Z2828,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R Z916 u84 84),(R Z5836 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z6898,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,(R u64 Z3090 64),(R (R Z5066 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5095 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,Z5980,Z1046,Z1046⟩,⟨Z2171,Z7159,Z2171,Z2171⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z316 7),Z5231,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),Z6160,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2391 126),Z3472⟩,⟨⟨(R u76 (R Z595 u75 75) 76),(R Z5505 u127 127),(R u76 (R Z595 u75 75) 76),(R u76 (R Z595 u75 75) 76)⟩,⟨(R Z1547 u96 96),Z6404,(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R u99 Z2659 99),Z3737⟩,⟨⟨Z758,(R Z5663 u100 100),Z758,Z758⟩,⟨Z1832,Z6622,Z1832,Z1832⟩,Z2911,(R (R Z4914 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5123 u20 20) u84 84) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6026,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u99 Z2226 99),Z7430,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3317⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5326 u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u11 Z1349 11),Z6258,(R u11 Z1349 11),(R u11 Z1349 11)⟩,Z2434,Z3545⟩,⟨⟨Z646,(R Z5550 u127 127),Z646,Z646⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),Z6452,(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,Z2703,Z3786⟩,⟨⟨Z811,(R Z5696 u100 100),Z811,Z811⟩,⟨Z1902,Z6702,Z1902,Z1902⟩,(R u121 Z2955 121),(R Z4966 u96 96)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5146 u20 20) u84 84),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1127,Z6062,Z1127,Z1127⟩,⟨Z2271,Z7596,Z2271,Z2271⟩,Z3373⟩,⟨⟨(R u65 Z431 65),Z5390,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1393 u75 75),Z6310,(R Z1393 u75 75),(R Z1393 u75 75)⟩,(R u57 Z2512 57),Z3595⟩,⟨⟨Z684,(R (R Z5591 u96 96) u100 100),Z684,Z684⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6512,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u126 Z2803 126),Z3866⟩,⟨⟨Z884,(R Z5788 u127 127),Z884,Z884⟩,⟨(R u104 Z1963 104),Z6878,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u57 Z3031 57),(R Z5035 u127 127)⟩⟩,⟨⟨⟨Z268,(R (R Z5180 u20 20) u84 84),Z268,Z268⟩,⟨(R Z1205 u20 20),Z6114,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2323,Z3425⟩,⟨⟨(R (R u11 (R Z515 u3 3) 11) u12 12),Z5429,(R (R u11 (R Z515 u3 3) 11) u12 12),(R (R u11 (R Z515 u3 3) 11) u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6354,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2607,Z3658⟩,⟨⟨(R u11 (R u7 Z710 7) 11),(R Z5629 u96 96),(R u11 (R u7 Z710 7) 11),(R u11 (R u7 Z710 7) 11)⟩,⟨Z1737,Z6566,Z1737,Z1737⟩,Z2837,Z4316⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z5846 u127 127),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u57 Z2089 57),Z6928,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3118 u128 128),(R (R Z5071 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5077 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5954,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u121 Z2121 121),Z6978,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z294,(R (R Z5187 u20 20) u84 84),Z294,Z294⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),Z6124,(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,Z2339,Z3443⟩,⟨⟨(R u76 Z584 76),(R Z5436 u96 96),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1495,Z6366,Z1495,Z1495⟩,Z2613,Z3668⟩,⟨⟨(R u7 Z720 7),(R Z5636 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,Z6586,Z1757,Z1757⟩,Z2850,(R Z4464 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5108 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1058,Z5990,Z1058,Z1058⟩,⟨Z2186,Z7328,Z2186,Z2186⟩,Z3231⟩,⟨⟨(R (R (R u71 (R Z333 u67 67) 71) u87 87) u103 103),Z5275,(R (R (R u71 (R Z333 u67 67) 71) u87 87) u103 103),(R (R (R u71 (R Z333 u67 67) 71) u87 87) u103 103)⟩,⟨Z1302,Z6234,Z1302,Z1302⟩,Z2404,Z3501⟩,⟨⟨Z609,(R Z5513 u96 96),Z609,Z609⟩,⟨Z1558,Z6416,Z1558,Z1558⟩,Z2674,Z3752⟩,⟨⟨Z774,(R Z5672 u100 100),Z774,Z774⟩,⟨Z1871,Z6662,Z1871,Z1871⟩,(R Z2926 u128 128),Z4929⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,Z6040,Z1108,Z1108⟩,⟨Z2244,Z7491,Z2244,Z2244⟩,Z3322⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5344 u96 96),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1368,Z6284,Z1368,Z1368⟩,Z2454,Z3563⟩,⟨⟨Z652,Z5562,Z652,Z652⟩,⟨Z1614,Z6464,Z1614,Z1614⟩,Z2735,Z3823⟩,⟨⟨(R u65 Z843 65),(R Z5737 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1922,Z6713,Z1922,Z1922⟩,(R u121 Z2960 121),(R (R Z4979 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5155 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z6080,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2280,Z7719,Z2280,Z2280⟩,Z3384⟩,⟨⟨(R Z462 u12 12),(R Z5402 u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1407,Z6320,Z1407,Z1407⟩,(R u121 Z2544 121),Z3610⟩,⟨⟨Z693,(R Z5601 u96 96),Z693,Z693⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6528,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u126 Z2813 126),(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z908,Z5800,Z908,Z908⟩,⟨(R u7 Z1997 7),Z6889,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3047 121),(R Z5053 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5082 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z5966,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2136,Z7064,Z2136,Z2136⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5191 u20 20) u84 84) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),Z6134,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2377 126),Z3451⟩,⟨⟨(R u76 Z588 76),(R Z5447 u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1499,Z6380,Z1499,Z1499⟩,(R u99 Z2645 99),Z3710⟩,⟨⟨(R u71 Z733 71),(R Z5647 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1762 u100 100),Z6596,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R (R Z2875 u87 87) u103 103) u127 127),Z4636⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5116 u20 20) u84 84) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1074,Z5998,Z1074,Z1074⟩,⟨(R u11 Z2193 11),Z7366,(R u11 Z2193 11),(R u11 Z2193 11)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u7 Z337 7),(R Z5309 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1328,Z6242,Z1328,Z1328⟩,Z2417,Z3517⟩,⟨⟨Z623,(R Z5519 u96 96),Z623,Z623⟩,⟨Z1574,Z6434,Z1574,Z1574⟩,Z2683,Z3757⟩,⟨⟨(R Z783 u12 12),(R Z5680 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1879,Z6670,Z1879,Z1879⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4939 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1116,Z6048,Z1116,Z1116⟩,⟨Z2250,Z7578,Z2250,Z2250⟩,Z3326⟩,⟨⟨(R u1 Z392 1),(R Z5350 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1378,Z6296,Z1378,Z1378⟩,(R u104 Z2485 104),Z3570⟩,⟨⟨Z663,Z5582,Z663,Z663⟩,⟨(R u64 Z1626 64),Z6486,(R u64 Z1626 64),(R u64 Z1626 64)⟩,Z2764,Z3833⟩,⟨⟨(R u65 Z851 65),Z5759,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6789,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u121 Z2964 121),(R Z4988 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5165 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z6094,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2289 u100 100),Z7783,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3390⟩,⟨⟨(R u76 Z470 76),(R Z5418 u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u76 Z1436 76),Z6340,(R u76 Z1436 76),(R u76 Z1436 76)⟩,Z2564,Z3620⟩,⟨⟨Z700,(R Z5614 u96 96),Z700,Z700⟩,⟨Z1712,Z6538,Z1712,Z1712⟩,Z2825,(R (R (R Z4139 u20 20) u84 84) u96 96)⟩,⟨⟨(R Z912 u84 84),Z5821,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u104 Z2076 104),Z6893,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u121 Z3060 121),(R (R Z5063 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5089 u20 20) u84 84) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,Z5974,Z1032,Z1032⟩,⟨(R (R Z2159 u46 46) u58 58),Z7114,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z309 7),(R Z5221 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1271 121),Z6148,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u126 Z2386 126),Z3469⟩,⟨⟨(R u76 Z592 76),(R Z5487 u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1544 126),Z6394,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u99 Z2655 99),Z3729⟩,⟨⟨(R u71 Z746 71),(R (R Z5652 u96 96) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u103 103),Z6614,(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u103 103),(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u103 103)⟩,Z2885,(R (R Z4905 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5120 u20 20) u84 84) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,Z6018,Z1079,Z1079⟩,⟨(R u99 Z2217 99),Z7407,(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u71 Z361 71),Z5317,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,Z6252,Z1341,Z1341⟩,Z2427,Z3524⟩,⟨⟨Z631,(R (R Z5531 u100 100) u127 127),Z631,Z631⟩,⟨Z1591,Z6444,Z1591,Z1591⟩,Z2693,Z3780⟩,⟨⟨(R u76 Z797 76),(R Z5691 u100 100),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1894,Z6694,Z1894,Z1894⟩,(R u121 Z2952 121),Z4958⟩⟩,⟨⟨⟨Z141,(R (R Z5138 u20 20) u84 84),Z141,Z141⟩,⟨Z1124,Z6056,Z1124,Z1124⟩,⟨Z2259,Z7593,Z2259,Z2259⟩,Z3355⟩,⟨⟨(R u65 Z421 65),(R Z5361 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1390 u75 75),Z6304,(R Z1390 u75 75),(R Z1390 u75 75)⟩,(R u104 Z2498 104),Z3585⟩,⟨⟨Z680,(R (R Z5588 u96 96) u100 100),Z680,Z680⟩,⟨(R u1 Z1677 1),Z6500,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2770,Z3840⟩,⟨⟨Z864,Z5777,Z864,Z864⟩,⟨Z1957,Z6835,Z1957,Z1957⟩,(R u126 (R u121 Z2998 121) 126),Z5010⟩⟩,⟨⟨⟨Z247,(R (R (R Z5177 u20 20) u84 84) u127 127),Z247,Z247⟩,⟨Z1197,Z6108,Z1197,Z1197⟩,(R (R Z2318 u46 46) u61 61),Z3420⟩,⟨⟨(R u76 Z482 76),Z5426,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1461,Z6348,Z1461,Z1461⟩,(R (R Z2585 u54 54) u58 58),Z3639⟩,⟨⟨Z704,(R Z5623 u96 96),Z704,Z704⟩,⟨Z1726,Z6558,Z1726,Z1726⟩,Z2830,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩,⟨⟨Z917,(R Z5837 u127 127),Z917,Z917⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z6899,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,Z3091,(R (R Z5068 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5100 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1047,Z5982,Z1047,Z1047⟩,⟨Z2177,Z7167,Z2177,Z2177⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z5243 u96 96),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u121 Z1279 121),Z6162,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u126 Z2393 126),Z3488⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R Z5508 u127 127),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨Z1553,Z6408,Z1553,Z1553⟩,Z2661,Z3738⟩,⟨⟨Z761,(R Z5665 u100 100),Z761,Z761⟩,⟨Z1833,Z6626,Z1833,Z1833⟩,(R u104 Z2914 104),(R (R Z4915 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5124 u20 20) u84 84) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,Z6028,Z1103,Z1103⟩,⟨(R u99 Z2232 99),Z7440,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3318⟩,⟨⟨(R u71 Z365 71),(R Z5327 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u11 Z1355 11),Z6260,(R u11 Z1355 11),(R u11 Z1355 11)⟩,(R (R Z2448 u103 103) u127 127),Z3546⟩,⟨⟨Z647,Z5551,Z647,Z647⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z6454,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,(R (R Z2715 u84 84) u100 100),Z3800⟩,⟨⟨(R u1 Z814 1),(R (R Z5697 u100 100) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1903,Z6704,Z1903,Z1903⟩,(R u121 Z2956 121),Z4968⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z5147 u20 20) u84 84) u127 127),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1128,Z6066,Z1128,Z1128⟩,⟨(R u76 Z2272 76),Z7619,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3375⟩,⟨⟨(R Z436 u75 75),Z5395,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1394,Z6312,Z1394,Z1394⟩,(R u121 Z2535 121),Z3596⟩,⟨⟨Z685,(R (R Z5592 u96 96) u100 100),Z685,Z685⟩,⟨(R u65 Z1692 65),Z6518,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2806 126),Z3868⟩,⟨⟨(R Z885 u20 20),Z5790,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 Z1966 104),Z6885,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u57 Z3032 57),Z5039⟩⟩,⟨⟨⟨Z269,(R (R Z5181 u20 20) u84 84),Z269,Z269⟩,⟨Z1206,Z6116,Z1206,Z1206⟩,Z2325,Z3427⟩,⟨⟨(R (R u11 (R Z517 u3 3) 11) u12 12),(R Z5430 u127 127),(R (R u11 (R Z517 u3 3) 11) u12 12),(R (R u11 (R Z517 u3 3) 11) u12 12)⟩,⟨Z1479,Z6356,Z1479,Z1479⟩,Z2608,Z3661⟩,⟨⟨(R u7 Z713 7),(R Z5630 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1743,Z6568,Z1743,Z1743⟩,Z2839,(R Z4372 u96 96)⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z5851 u127 127),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u121 Z2112 121),Z6942,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3119 u128 128),(R (R (R Z5072 u20 20) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5078 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5956,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u121 Z2123 121),Z6988,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z295,(R (R Z5188 u20 20) u84 84),Z295,Z295⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),Z6126,(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,Z2342,Z3445⟩,⟨⟨(R u76 Z585 76),(R Z5439 u96 96),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1496,Z6368,Z1496,Z1496⟩,Z2620,Z3675⟩,⟨⟨(R u11 (R u7 Z722 7) 11),(R (R Z5637 u96 96) u127 127),(R u11 (R u7 Z722 7) 11),(R u11 (R u7 Z722 7) 11)⟩,⟨(R Z1759 u100 100),Z6588,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2852,(R (R Z4468 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5112 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1070 u87 87),Z5992,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2187,Z7339,Z2187,Z2187⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z334,Z5288,Z334,Z334⟩,⟨(R (R Z1310 u30 30) u58 58),Z6236,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2407,Z3503⟩,⟨⟨Z618,(R Z5514 u96 96),Z618,Z618⟩,⟨Z1560,Z6418,Z1560,Z1560⟩,Z2677,Z3753⟩,⟨⟨(R Z779 u12 12),(R Z5673 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1873,Z6664,Z1873,Z1873⟩,(R u57 Z2945 57),Z4933⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5129 u20 20) u84 84) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1110,Z6042,Z1110,Z1110⟩,⟨Z2245,Z7553,Z2245,Z2245⟩,Z3323⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5345 u96 96),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1369,Z6286,Z1369,Z1369⟩,Z2461,Z3566⟩,⟨⟨Z653,(R Z5565 u127 127),Z653,Z653⟩,⟨(R u64 Z1615 64),Z6472,(R u64 Z1615 64),(R u64 Z1615 64)⟩,(R (R Z2740 u54 54) u61 61),Z3824⟩,⟨⟨(R u65 Z845 65),Z5741,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1923 u103 103),Z6727,(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R u121 Z2961 121),(R Z4983 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z6086,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2281 76),Z7727,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3385⟩,⟨⟨(R Z464 u12 12),(R Z5407 u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1415 u12 12) u20 20),Z6328,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,(R u121 Z2547 121),Z3611⟩,⟨⟨Z695,(R Z5606 u96 96),Z695,Z695⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6532,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u126 Z2815 126),(R (R Z4128 u20 20) u84 84)⟩,⟨⟨Z909,(R Z5806 u127 127),Z909,Z909⟩,⟨(R u104 Z2070 104),Z6890,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u121 Z3048 121),(R Z5056 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5086 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,Z5968,Z1023,Z1023⟩,⟨Z2140,Z7078,Z2140,Z2140⟩,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1248 57),Z6136,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 Z2380 126),Z3454⟩,⟨⟨(R u76 Z589 76),(R Z5472 u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u126 Z1533 126),Z6386,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u99 Z2647 99),Z3713⟩,⟨⟨(R u71 Z739 71),(R (R Z5649 u96 96) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1764 u100 100),Z6600,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5117 u20 20) u84 84) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1075 u87 87),Z6006,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u11 Z2196 11),Z7367,(R u11 Z2196 11),(R u11 Z2196 11)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u7 Z339 7),(R Z5312 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1336,Z6244,Z1336,Z1336⟩,Z2423,Z3519⟩,⟨⟨Z625,(R (R Z5520 u96 96) u127 127),Z625,Z625⟩,⟨Z1577,Z6436,Z1577,Z1577⟩,(R Z2689 u20 20),Z3763⟩,⟨⟨(R u76 Z785 76),(R Z5683 u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1885,Z6672,Z1885,Z1885⟩,(R u121 Z2949 121),Z4945⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5135 u20 20) u84 84) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,Z6050,Z1119,Z1119⟩,⟨Z2253,Z7588,Z2253,Z2253⟩,Z3351⟩,⟨⟨(R u11 (R u1 Z398 1) 11),(R (R Z5351 u96 96) u127 127),(R u11 (R u1 Z398 1) 11),(R u11 (R u1 Z398 1) 11)⟩,⟨Z1385,Z6298,Z1385,Z1385⟩,(R u104 Z2489 104),Z3572⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5583 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1627 u30 30),Z6488,(R Z1627 u30 30),(R Z1627 u30 30)⟩,Z2766,Z3835⟩,⟨⟨(R u65 Z853 65),Z5768,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1951 104),Z6802,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4989 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5168 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z6098,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2295,Z7791,Z2295,Z2295⟩,Z3412⟩,⟨⟨(R u76 Z479 76),Z5422,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1442 u84 84) u96 96),Z6342,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,Z2576,Z3627⟩,⟨⟨Z701,(R Z5615 u96 96),Z701,Z701⟩,⟨Z1715,Z6546,Z1715,Z1715⟩,Z2826,(R (R (R Z4140 u20 20) u84 84) u96 96)⟩,⟨⟨(R Z913 u84 84),(R Z5827 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z6895,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,(R Z3069 u127 127),(R (R Z5064 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5093 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1038,Z5976,Z1038,Z1038⟩,⟨(R (R Z2161 u46 46) u58 58),Z7124,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z314 7),(R Z5222 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1274 121),Z6154,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u126 Z2388 126),Z3470⟩,⟨⟨(R u76 (R Z593 u75 75) 76),Z5491,(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨(R u126 Z1545 126),Z6398,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u99 Z2656 99),Z3732⟩,⟨⟨(R u71 Z751 71),(R Z5656 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u103 103),Z6618,(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u103 103),(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u103 103)⟩,(R u64 Z2887 64),(R (R (R Z4908 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5121 u20 20) u84 84) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,Z6020,Z1082,Z1082⟩,⟨(R u99 Z2220 99),Z7413,(R u99 Z2220 99),(R u99 Z2220 99)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u71 Z362 71),Z5319,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1346,Z6254,Z1346,Z1346⟩,Z2428,Z3525⟩,⟨⟨Z632,Z5534,Z632,Z632⟩,⟨(R (R Z1600 u87 87) u96 96),Z6448,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,Z2694,Z3782⟩,⟨⟨(R u76 Z802 76),(R (R Z5692 u100 100) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1895,Z6698,Z1895,Z1895⟩,(R u121 Z2953 121),Z4962⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R (R Z5141 u20 20) u84 84),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨Z1125,Z6058,Z1125,Z1125⟩,⟨(R Z2264 u12 12),Z7594,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3357⟩,⟨⟨(R u65 Z422 65),Z5375,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1391 u75 75),Z6306,(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R Z2503 u128 128),Z3589⟩,⟨⟨Z681,(R (R Z5589 u96 96) u100 100),Z681,Z681⟩,⟨(R u1 Z1678 1),Z6502,(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2771,Z3854⟩,⟨⟨Z873,(R Z5778 u127 127),Z873,Z873⟩,⟨(R u104 Z1961 104),Z6859,(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3018,Z5032⟩⟩,⟨⟨⟨Z259,(R (R Z5178 u20 20) u84 84),Z259,Z259⟩,⟨(R Z1203 u20 20),Z6110,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2319 u46 46) u61 61),Z3422⟩,⟨⟨Z491,Z5427,Z491,Z491⟩,⟨(R (R Z1469 u30 30) u61 61),Z6350,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2586 u54 54) u58 58),Z3641⟩,⟨⟨Z705,(R (R Z5624 u96 96) u127 127),Z705,Z705⟩,⟨Z1729,Z6560,Z1729,Z1729⟩,Z2833,(R (R (R Z4188 u20 20) u84 84) u127 127)⟩,⟨⟨Z932,Z5841,Z932,Z932⟩,⟨Z2083,Z6900,Z2083,Z2083⟩,Z3106,(R (R Z5069 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1049,Z5984,Z1049,Z1049⟩,⟨Z2180,Z7303,Z2180,Z2180⟩,(R u64 Z3219 64)⟩,⟨⟨(R u71 Z318 71),(R Z5245 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),Z6164,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u126 Z2394 126),Z3489⟩,⟨⟨(R u76 (R Z597 u75 75) 76),(R (R Z5509 u96 96) u100 100),(R u76 (R Z597 u75 75) 76),(R u76 (R Z597 u75 75) 76)⟩,⟨Z1554,Z6410,Z1554,Z1554⟩,Z2666,Z3739⟩,⟨⟨Z762,(R Z5666 u100 100),Z762,Z762⟩,⟨Z1834,Z6628,Z1834,Z1834⟩,(R u104 Z2916 104),(R (R Z4919 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5125 u20 20) u84 84) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1104,Z6030,Z1104,Z1104⟩,⟨(R Z2238 u75 75),Z7457,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3319⟩,⟨⟨(R u71 Z366 71),Z5333,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u11 Z1358 11),Z6262,(R u11 Z1358 11),(R u11 Z1358 11)⟩,(R (R Z2451 u103 103) u127 127),Z3547⟩,⟨⟨Z649,Z5555,Z649,Z649⟩,⟨(R (R Z1605 u87 87) u127 127),Z6456,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,(R (R Z2716 u84 84) u100 100),Z3806⟩,⟨⟨(R u1 Z817 1),(R (R Z5706 u100 100) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1919 u103 103),Z6706,(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u121 Z2957 121),Z4971⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R (R Z5149 u20 20) u84 84),(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R u7 Z1132 7),Z6068,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2274,Z7627,Z2274,Z2274⟩,Z3376⟩,⟨⟨Z440,Z5397,Z440,Z440⟩,⟨Z1395,Z6314,Z1395,Z1395⟩,(R u121 Z2538 121),Z3606⟩,⟨⟨Z686,(R (R Z5595 u96 96) u100 100),Z686,Z686⟩,⟨(R u65 Z1694 65),Z6520,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2807 126),Z3875⟩,⟨⟨(R Z887 u20 20),Z5792,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1975,Z6886,Z1975,Z1975⟩,(R u57 Z3033 57),Z5040⟩⟩,⟨⟨⟨Z270,(R (R (R Z5182 u20 20) u84 84) u127 127),Z270,Z270⟩,⟨(R Z1207 u20 20),Z6118,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2332,Z3428⟩,⟨⟨(R (R u11 (R Z518 u3 3) 11) u12 12),(R Z5433 u96 96),(R (R u11 (R Z518 u3 3) 11) u12 12),(R (R u11 (R Z518 u3 3) 11) u12 12)⟩,⟨Z1484,Z6358,Z1484,Z1484⟩,Z2610,Z3663⟩,⟨⟨(R u7 Z714 7),(R (R Z5631 u96 96) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1744,Z6570,Z1744,Z1744⟩,Z2843,Z4392⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R Z5852 u127 127),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R u121 Z2115 121),Z6955,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3120 u128 128),(R (R Z5073 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27675 ok27675)
