import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s39326 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 8191327228716233981974) (lf 57349)) (node (lf 12013838499) (lf 109964048203783) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342661) (lf 8412535047308448284716) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101313240) (lf 1053965465221333050) (lf 15101313240) (lf 15101313240))) (node (node (lf 1188972292932182022) (lf 3391829) (lf 999900283486847014) (lf 1188972292932182022)) (node (lf 26941055131685) (lf 1026906483658653724) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 954863182198259764) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500738601) (lf 963886881912307796) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5436219409) (lf 3449251) (lf 8191327257303536304202) (lf 5436219409)) (node (lf 1466419) (lf 8634040082585348653084) (lf 1466419) (lf 1466419)) (node (lf 117112082825364) (lf 981902372551442484) (lf 117112082825364) (lf 117112082825364)) (node (lf 9372026984762097385646) (lf 9150593984532266614870) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 972878684649324680) (lf 3892740107) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 368669) (lf 1144019866924613672) (lf 368669) (lf 368669)) (node (lf 16711885001) (lf 8412724203990356328502) (lf 16711885001) (lf 16711885001)) (node (lf 140204310388959) (lf 74773770665992) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1204357) (lf 3522861) (lf 91264834125856) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 131954818211952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504384708614) (lf 7822284272944942678060) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15504007331) (lf 1117024657037197370) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017446539126980612) (lf 3473755) (lf 101166479114282) (lf 81000834017446539126980612)) (node (lf 11611185293) (lf 109961632186396) (lf 11611185293) (lf 11611185293)) (node (lf 6375989323) (lf 123151745237044) (lf 6375989323) (lf 6375989323)) (node (lf 131407411962059) (lf 1026940575230492762) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10403111059) (lf 85765396856839) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 1026915279751708712) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441748119) (lf 1053965465221333044) (lf 119311441748119) (lf 119311441748119)) (node (lf 811059) (lf 9372063005305799114848) (lf 811059) (lf 811059))) (node (node (lf 981870491076804746) (lf 123154362794036) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115691372719) (lf 1117004865827602472) (lf 106115691372719) (lf 106115691372719)) (node (lf 120410617757850) (lf 1026926274868150330) (lf 120410617757850) (lf 120410617757850)) (node (lf 3318163) (lf 7453151215494289850380) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3244351) (lf 7969741127546529169444) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 981902375571374166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125765) (lf 1053952275511066668) (lf 119310502125765) (lf 119310502125765)) (node (lf 65428391796839) (lf 8633995066380284166208) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 253963) (lf 3457381) (lf 972874283515314224) (lf 253963)) (node (lf 16040468655) (lf 864776894657544220) (lf 16040468655) (lf 16040468655)) (node (lf 12396716465226540220432) (lf 1080969471201902644) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1957999) (lf 1144039663100477540) (lf 1957999) (lf 1957999))) (node (node (lf 14295408773) (lf 112155286634503) (lf 14295408773) (lf 14295408773)) (node (lf 105015642742935) (lf 126450682724392) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 1117024657037197364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800663) (lf 675614717875765256) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302559) (lf 139647037456436) (lf 1302559) (lf 1302559)) (node (lf 106115624272048) (lf 1026943867054456872) (lf 106115624272048) (lf 106115624272048)) (node (lf 105785658223678075989245982) (lf 139651399532602) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260685) (lf 101164465848332) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 891802891542118436) (lf 13221798021)) (node (lf 57727649128485) (lf 1117015861950873696) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291179273090748661770) (lf 9371909854331165917228) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143297191) (lf 8412724209487914467392) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433735) (lf 3309935) (lf 882809987549134910) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 8265006121918684200988) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14430134419) (lf 981896874993221684) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735787) (lf 9371999943915899535436) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 100615985488019) (lf 94561892663307) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228341787) (lf 117653516009512) (lf 4228341787) (lf 4228341787)) (node (lf 14564384981) (lf 8043645207327418089526) (lf 14564384981) (lf 14564384981)) (node (lf 2039929) (lf 7010510420318724866056) (lf 2039929) (lf 2039929))) (node (node (lf 14966841503) (lf 112159246352442) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 94561892728876) (lf 13624729795) (lf 13624729795)) (node (lf 140202699579551) (lf 1080980466318344250) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227927) (lf 738672809240461334) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548869) (lf 3260711) (lf 7969732114849716273178) (lf 548869)) (node (lf 15235080355) (lf 1144019867529101376) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 954857684640153644) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859683) (lf 1035953265466703930) (lf 1859683) (lf 1859683))) (node (node (lf 106507) (lf 3359063) (lf 882796793409601574) (lf 106507)) (node (lf 24741897609229) (lf 7084324429206577840156) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920055308) (lf 1026920777309929524) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 13282196226605860044840) (lf 1080980472224153684) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 96766755176584) (lf 3187075) (lf 1071975465952673872) (lf 96766755176584)) (node (lf 3959873587) (lf 8486511165991677591580) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 1053959967663112244) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129856913457) (lf 9371981935014948159574) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 50029725442067) (lf 105557411659787) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244511) (lf 119860189937704) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909840411) (lf 9371954895824997842998) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204243271902) (lf 8781650052977196253192) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1335431) (lf 3309873) (lf 12348882976) (lf 1335431)) (node (lf 125355399856260) (lf 1026932871938015243) (lf 125355399856260) (lf 125355399856260)) (node (lf 127007083520195) (lf 8412580083304722071596) (lf 127007083520195) (lf 127007083520195)) (node (lf 1876069) (lf 963880284305670208) (lf 1876069) (lf 1876069))) (node (node (lf 112711552868493) (lf 3244383) (lf 972870984980430890) (lf 112711552868493)) (node (lf 3288719399) (lf 981870486713958428) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 131948912001076) (lf 7449862223) (lf 7449862223)) (node (lf 1071985919098699946) (lf 1117012567778066522) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14161240211) (lf 85770967138332) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091763) (lf 1116987273641295912) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804250415303) (lf 1035953265466703924) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023635) (lf 9371981942711529554020) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236557) (lf 125351036878859) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117023) (lf 1026937269984591912) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825498701915) (lf 1116998268757737530) (lf 69825498701915) (lf 69825498701915)) (node (lf 3514795) (lf 666609717644263436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 828755800930730020) (lf 4630618117)) (node (lf 819750800901554310) (lf 1053959967663112203) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118760746303684) (lf 8412634126500250615852) (lf 118760746303684) (lf 118760746303684)) (node (lf 61029808365639) (lf 8043735284817523802176) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 647199) (lf 3424615) (lf 107764488208452) (lf 647199)) (node (lf 12819226791) (lf 963856087936090140) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 116561655005236) (lf 1728595) (lf 1728595)) (node (lf 62129856929839) (lf 1144040762612105318) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 47832446984211) (lf 119855827861544) (lf 47832446984211) (lf 47832446984211)) (node (lf 7010591510958326464662) (lf 139646432870440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 109963377066038) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 792708304429383688) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375612447) (lf 918834388870463542) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 1144037459110920232) (lf 1597507) (lf 1597507)) (node (lf 123710025195679) (lf 1008918473160097850) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211535) (lf 972858889278324756) (lf 3211535) (lf 3211535)))) (node (node (node (lf 188423) (lf 3342667) (lf 8781623046772594769956) (lf 188423)) (node (lf 1400875) (lf 1144039658134208519) (lf 1400875) (lf 1400875)) (node (lf 120410416439491) (lf 9150593961442522431532) (lf 120410416439491) (lf 120410416439491)) (node (lf 1071983720075411622) (lf 9371981922920320254016) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695919) (lf 3441009) (lf 972881980096708670) (lf 1695919)) (node (lf 106114751783085) (lf 918844285615964188) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 1053954470104891444) (lf 1744981) (lf 1744981)) (node (lf 140203907735759) (lf 8412724220483030745172) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12416376981) (lf 918828887084204043) (lf 12416376981) (lf 12416376981)) (node (lf 34638576050203) (lf 126450682773544) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762043081) (lf 1008916279908368438) (lf 136903762043081) (lf 136903762043081)) (node (lf 206716307046488) (lf 8191102041038283653128) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10625612834976808796176) (lf 123151745236999) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235375299) (lf 954857684640104492) (lf 15235375299) (lf 15235375299)) (node (lf 9371954918371161129118) (lf 1008923970718318650) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162395) (lf 8191102048734865047574) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286731) (lf 3162411) (lf 8191327230915257237530) (lf 286731)) (node (lf 1351717) (lf 117661167050838) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1026915279751823404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913024035) (lf 1144039658134208570) (lf 6913024035) (lf 6913024035))) (node (node (lf 1155211) (lf 3178841) (lf 91266445082662) (lf 1155211)) (node (lf 11068262641749675245580) (lf 8264916049926136627228) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13758931085) (lf 1116992771199516724) (lf 13758931085) (lf 13758931085)) (node (lf 58830516477995) (lf 1008923977697722454) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3422724115) (lf 3383707) (lf 8781650096957661364312) (lf 3422724115)) (node (lf 12282388627) (lf 819749693805658152) (lf 12282388627) (lf 12282388627)) (node (lf 65427317907527) (lf 1008926169741606964) (lf 65427317907527) (lf 65427317907527)) (node (lf 1657386792662138928) (lf 8855464099248444571744) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 85232590831888008332066826) (lf 112155286732811) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148527) (lf 128656283090984) (lf 34638576148527) (lf 34638576148527)) (node (lf 1558295504352788506) (lf 9371972910223507357750) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1148553160883421374) (lf 6051198665889813790732) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1597579) (lf 3506485) (lf 107759119400992) (lf 1597579)) (node (lf 30239724216359) (lf 963886877550231636) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007486173379) (lf 9371810775139363586092) (lf 127007486173379) (lf 127007486173379)) (node (lf 1603336999258325028) (lf 1035937878343729216) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 6346382602072256233604) (lf 3375457) (lf 891813893100847152) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 1053928081825628188) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 918839882200645684) (lf 14966972615) (lf 14966972615)) (node (lf 1925293) (lf 1053965471529648224) (lf 1925293) (lf 1925293))) (node (node (lf 46732801187861) (lf 1116978478555529244) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 105557411659816) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631447) (lf 1144039658134208564) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 9150666050922397696102) (lf 1728691) (lf 1728691))) (node (node (lf 2214830101) (lf 128649974415367) (lf 2214830101) (lf 2214830101)) (node (lf 1144019871287591070) (lf 1117009263874179112) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825498701903) (lf 117661166649402) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211529) (lf 972854491231813644) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3260741) (lf 7969786163542802956324) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 1144031962157006934) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118760746303624) (lf 7896161321232462676012) (lf 118760746303624) (lf 118760746303624)) (node (lf 108203214782563847118798918) (lf 9371900858127027437632) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187975) (lf 3359083) (lf 1071965575314260038) (lf 1187975)) (node (lf 35737416622121) (lf 1035913683047759900) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839151123) (lf 125357748158516) (lf 5839151123) (lf 5839151123)) (node (lf 69826572574767) (lf 1117024662405972080) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10256777044238822162438) (lf 131948911853575) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651826838) (lf 1008906378532012072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 1008906378532044854) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130743) (lf 828752500516749320) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228112407) (lf 981884783385329718) (lf 4228112407) (lf 4228112407)) (node (lf 6644342851) (lf 1117018059967332392) (lf 6644342851) (lf 6644342851)) (node (lf 140202833862863) (lf 1080976068271767610) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326223) (lf 7305658332095684329492) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1237127) (lf 3490125) (lf 7969786164642314584102) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 1144040758518464614) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634004080183119200394) (lf 9371972904725949218860) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129454243941) (lf 981896882375311436) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2214731789) (lf 3359091) (lf 107759119499332) (lf 2214731789)) (node (lf 132504104607917) (lf 1035937875927810076) (lf 132504104607917) (lf 132504104607917)) (node (lf 1531272257522515988) (lf 963886874261880884) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 140203773485263) (lf 9371981933915436531796) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14564139159) (lf 1053936877918584843) (lf 14564139159) (lf 14564139159)) (node (lf 483381) (lf 139646432919592) (lf 483381) (lf 483381)) (node (lf 136904298930389) (lf 8633995060882726027318) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905708208312) (lf 7453277314084833198088) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1335331) (lf 125351036928011) (lf 1335331) (lf 1335331)) (node (lf 55530505150469) (lf 1026915279751774252) (lf 55530505150469) (lf 55530505150469)) (node (lf 53332690018385) (lf 1080981565829988410) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293467) (lf 999900282413105174) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 548899) (lf 3309867) (lf 90166933094432) (lf 548899)) (node (lf 55528357437477) (lf 125357748445284) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 1116987273641410604) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 1144040757645852730) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155085) (lf 3342681) (lf 8781623047872106397734) (lf 1155085)) (node (lf 95119232770189) (lf 9371720694350722990108) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 112155286782004) (lf 5436465223) (lf 5436465223)) (node (lf 1630361895557480490) (lf 1080981571735781462) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 954857684640038952) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 1117012562409111604) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974947) (lf 9150621011627589025888) (lf 974947) (lf 974947))) (node (node (lf 120407060603027) (lf 117653515960331) (lf 120407060603027) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 981896874993221672) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245001371) (lf 954868679756480570) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227907) (lf 828743704692031500) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 130849266532384) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 1035944471588290644) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 981894681473007660) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 1144024269400817728) (lf 15369543845) (lf 15369543845))) (node (node (lf 139275) (lf 3514795) (lf 1071957878195994672) (lf 139275)) (node (lf 7449600047) (lf 819740897981153308) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192783) (lf 1008911876090232884) (lf 62128917192783) (lf 62128917192783)) (node (lf 1876173) (lf 1035953272043389028) (lf 1876173) (lf 1876173))) (node (node (lf 10537312403) (lf 3489988619) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669463) (lf 117653515960360) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068439) (lf 1144040757645852724) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147495) (lf 9372063014101892137072) (lf 8121147495) (lf 8121147495))) (node (node (lf 86321998758028) (lf 131948911951883) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738356162593) (lf 1053959967663112232) (lf 35738356162593) (lf 35738356162593)) (node (lf 105785658228184424664186958) (lf 126457259802682) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3326217) (lf 828759097855049740) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3211591) (lf 101166076461092) (lf 11074117765)) (node (lf 26940786663433) (lf 1053962166686400523) (lf 26940786663433) (lf 26940786663433)) (node (lf 50032947060803) (lf 9371900847131911159852) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407143526567) (lf 8855401031261475225664) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302667) (lf 3506539) (lf 130854232637520) (lf 1302667)) (node (lf 62125695672361) (lf 1144000075715264540) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916739) (lf 136352864600116) (lf 14295916739) (lf 14295916739)) (node (lf 110620845065368920025317422) (lf 8412724216084984234060) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14429642899) (lf 139646432772107) (lf 14429642899) (lf 14429642899)) (node (lf 16711622839) (lf 105557411708968) (lf 16711622839) (lf 16711622839)) (node (lf 1549304248956297300) (lf 1080963973643714614) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 16577781975) (lf 8191093033839028895752) (lf 16577781975) (lf 16577781975))) (node (node (lf 12819095707) (lf 1116992772206690358) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 1117019159478976552) (lf 13356277955) (lf 13356277955)) (node (lf 122610245099679) (lf 981901273039798330) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277077) (lf 8191246162823429537812) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740061023700435124228) (lf 3260753) (lf 891813892429758502) (lf 9740061023700435124228)) (node (lf 1053937981860438154) (lf 85765396955164) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1679437) (lf 100059450884148) (lf 1679437) (lf 1679437)) (node (lf 62129454243881) (lf 1053954476413370444) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 3288473609) (lf 3252619) (lf 1071965570347958342) (lf 3288473609)) (node (lf 1080969475564880044) (lf 8634031075386093895708) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 119311307415701) (lf 1053958868151468084) (lf 119311307415701) (lf 119311307415701)) (node (lf 9372026984762366017742) (lf 9150566962934502342742) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14564139145) (lf 100064618266676) (lf 14564139145) (lf 14564139145)) (node (lf 532525) (lf 981890277923356712) (lf 532525) (lf 532525)) (node (lf 16711885013) (lf 8412679167994082541622) (lf 16711885013) (lf 16711885013)) (node (lf 1720444884563640414) (lf 7969849198544423469064) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6644097059) (lf 131950455947322) (lf 6644097059) (lf 6644097059)) (node (lf 125907571876035) (lf 1116987273641361452) (lf 125907571876035) (lf 125907571876035)) (node (lf 1585320401457315920) (lf 1053962166686400570) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244321) (lf 7305793441184017317910) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 90117) (lf 3162407) (lf 972859989864153110) (lf 90117)) (node (lf 15235063971) (lf 109964048785472) (lf 15235063971) (lf 15235063971)) (node (lf 125908377215173) (lf 864785690750566444) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843422) (lf 1080987063388209210) (lf 1843422) (lf 1843422))) (node (node (lf 13490004101) (lf 3424597) (lf 101166210678822) (lf 13490004101)) (node (lf 3288703019) (lf 774704901304713244) (lf 3288703019) (lf 3288703019)) (node (lf 1495239061920104516) (lf 963870381587218484) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 66528037642281) (lf 981901280421822548) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9731940489) (lf 3473785) (lf 972888577166475338) (lf 9731940489)) (node (lf 3691421747) (lf 9150548916650155622428) (lf 3691421747) (lf 3691421747)) (node (lf 118761551593620) (lf 1008923970718318644) (lf 118761551593620) (lf 118761551593620)) (node (lf 9372022478413690945710) (lf 8634103164865969160278) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 118759605059720) (lf 9328607284) (lf 118759605059720) (lf 118759605059720)) (node (lf 11658630516849915559964) (lf 112163608428584) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 9150593986187843240136) (lf 8486511180285328752694) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 140204310388927) (lf 1071931485487497224) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1335429) (lf 3178801) (lf 972868784883023904) (lf 1335429)) (node (lf 94569074278532) (lf 136352864723064) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027736550504854511622) (lf 7896071249239915102252) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15772442819) (lf 1144050653250650170) (lf 15772442819) (lf 15772442819))) (node (node (lf 86321394720901) (lf 3490139) (lf 7453367404769078444074) (lf 86321394720901)) (node (lf 792728653582860428) (lf 918820090991247388) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 125351036928052) (lf 7449731147) (lf 7449731147)) (node (lf 131407411962027) (lf 1035947774485250138) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12013723795) (lf 85770967089180) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 1035922479140667432) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610110881991) (lf 1080987063388209204) (lf 122610110881991) (lf 122610110881991)) (node (lf 679987) (lf 8634112179761805312100) (lf 679987) (lf 679987))) (node (node (lf 981871590588432522) (lf 123151745187851) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691372703) (lf 963886874261880872) (lf 106115691372703) (lf 106115691372703)) (node (lf 999919527894007962) (lf 1035933474257109050) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3350935) (lf 666609716033650700) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3277119) (lf 8191102056431446442020) (lf 4630585349)) (node (lf 100617059360931) (lf 1008923973335646294) (lf 100617059360931) (lf 100617059360931)) (node (lf 110514274869385) (lf 1080973873275338796) (lf 110514274869385) (lf 110514274869385)) (node (lf 61029942616135) (lf 8855355995265201438784) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385035) (lf 3506533) (lf 8781623053369664536624) (lf 385035)) (node (lf 11745452199) (lf 109961632235548) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298487312) (lf 1116998268757737524) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856929895) (lf 1053968770064531558) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 954848892909928580) (lf 112155286634507) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322663) (lf 128649974415400) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076770979996205891734) (lf 1144046255204073524) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800631) (lf 8781325793804024987656) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214846491) (lf 139646432870411) (lf 2214846491) (lf 2214846491)) (node (lf 12953567416) (lf 1035951066443415592) (lf 12953567416) (lf 12953567416)) (node (lf 123710025195735) (lf 954875276826345530) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293453) (lf 8191327223218675843084) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7231862348606289805445) (lf 3162443) (lf 90166933454884) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 1117015860944044043) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233317385855918090) (lf 8634058105779951190060) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805189808295) (lf 8634085138372831739968) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695879) (lf 3342703) (lf 972881979022901310) (lf 1695879)) (node (lf 91882494582086001678942224) (lf 8412580074508629049372) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569923) (lf 1008918473160097844) (lf 14698569923) (lf 14698569923)) (node (lf 140203907735783) (lf 9150666036628746534988) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118209782145171) (lf 94567328596012) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959840795) (lf 119852807700520) (lf 3959840795) (lf 3959840795)) (node (lf 123709622509769) (lf 8412580088802280210486) (lf 123709622509769) (lf 123709622509769)) (node (lf 1693419988264484952) (lf 7305658325498614562824) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 999903581552459926) (lf 116557292929082) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14161600707) (lf 864785690750517292) (lf 14161600707) (lf 14161600707)) (node (lf 9371954918371161194702) (lf 1117009263874179130) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3277079) (lf 828753600967917590) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 155655) (lf 3309863) (lf 828753601236353050) (lf 155655)) (node (lf 12013887651) (lf 112163608911948) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 963864884029112364) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913040483) (lf 1053967664244621370) (lf 6913040483) (lf 6913040483))) (node (node (lf 221195) (lf 3408215) (lf 891803991053746214) (lf 221195)) (node (lf 3020251149) (lf 900814493943431196) (lf 3020251149) (lf 3020251149)) (node (lf 13758980293) (lf 1035927976698888244) (lf 13758980293) (lf 13758980293)) (node (lf 1925227) (lf 1117009269243183188) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3219847) (lf 1071978764487606352) (lf 1204243)) (node (lf 3691405347) (lf 8634085118581622439964) (lf 3691405347) (lf 3691405347)) (node (lf 48934106488855) (lf 1080981565829988404) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856716849) (lf 9150666042126304673878) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 50031738724379) (lf 13422878772) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956091) (lf 123158724870184) (lf 69823350956091) (lf 69823350956091)) (node (lf 1558297154224275530) (lf 8486529194683838267446) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140204243271870) (lf 5534689831825006821388) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1597575) (lf 3326257) (lf 104458973855776) (lf 1597575)) (node (lf 1026915284114751620) (lf 1053954470104891403) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118211393167559) (lf 8633941012189639344172) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731139018789) (lf 981894682815184960) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 95118293049477) (lf 3277151) (lf 999892582744703018) (lf 95118293049477)) (node (lf 4228259887) (lf 1008892084880834588) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 136347495383092) (lf 13893198023) (lf 13893198023)) (node (lf 1974507) (lf 1144034165542338650) (lf 1974507) (lf 1974507))) (node (node (lf 7748434236364146507923) (lf 85765799510027) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 1144008871808172072) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 1053967664244621364) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023603) (lf 9150666049822886068324) (lf 2023603) (lf 2023603))) (node (node (lf 2214830107) (lf 125353654517812) (lf 2214830107) (lf 2214830107)) (node (lf 864796144030826654) (lf 1035944469373550632) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690001999) (lf 1144019866924613690) (lf 53332690001999) (lf 53332690001999)) (node (lf 3547567) (lf 8781316788803793485836) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 7969759141945038684196) (lf 4630683653)) (node (lf 1035923583015338118) (lf 1080981567373705302) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 972888033719779464) (lf 8855355984270085161004) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 56631493189671) (lf 8265096213702441074752) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647215) (lf 3457383) (lf 107764488405060) (lf 647215)) (node (lf 16040452263) (lf 981870486714007580) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 117661166649396) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574823) (lf 1080992566852059242) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 47832447049751) (lf 119852807553035) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 100059450884136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 918834384642457654) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114800375) (lf 74773770272776) (lf 17114800375) (lf 17114800375))) (node (node (lf 2080595991) (lf 954863185621057590) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1035953265466703912) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162959) (lf 1026932871938015290) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244303) (lf 7969732111551181389844) (lf 3244303) (lf 3244303)))) (node (node (node (lf 319495) (lf 3375437) (lf 999889284209819684) (lf 319495)) (node (lf 58827831877675) (lf 1144039658134208523) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314800843) (lf 9371954890327439704108) (lf 129207314800843) (lf 129207314800843)) (node (lf 1108012517094375590) (lf 9371999937318829768768) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7600842271574581133446) (lf 3457393) (lf 891820485338775620) (lf 7600842271574581133446)) (node (lf 132503030849709) (lf 954873082634993692) (lf 132503030849709) (lf 132503030849709)) (node (lf 46734814781461) (lf 1080976068271767604) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203907735727) (lf 8855446078252865290324) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14563860629) (lf 1008900880973791243) (lf 14563860629) (lf 14563860629)) (node (lf 32439015923739) (lf 128649974464552) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384969) (lf 1053952276182155318) (lf 14564384969) (lf 14564384969)) (node (lf 16712122584) (lf 747672311913824264) (lf 16712122584) (lf 16712122584))) (node (node (lf 10625756950164884652048) (lf 123154362794042) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1613893) (lf 963864884029063212) (lf 1613893) (lf 1613893)) (node (lf 9371954918370892693662) (lf 1026938369496236090) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3195163) (lf 747680008495218710) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548875) (lf 3195179) (lf 747687700647411744) (lf 548875)) (node (lf 55528088969251) (lf 119860190306394) (lf 55528088969251) (lf 55528088969251)) (node (lf 8412670170696942895236) (lf 1035922479140782124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181459491) (lf 1053968763756265530) (lf 7181459491) (lf 7181459491))) (node (node (lf 1269899) (lf 3211609) (lf 1071947978161913894) (lf 1269899)) (node (lf 97318390292645) (lf 8412490002516081475612) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713499443340) (lf 1144014369366392884) (lf 112713499443340) (lf 112713499443340)) (node (lf 1630363545429098570) (lf 1026938376207237206) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5570207763) (lf 3408255) (lf 1071975465952804952) (lf 5570207763)) (node (lf 100067571941522) (lf 94561892663336) (lf 100067571941522) (lf 100067571941522)) (node (lf 52232641372183) (lf 1026940568519524404) (lf 52232641372183) (lf 52232641372183)) (node (lf 1657386792259289136) (lf 9150612004428334268512) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 85232590957989897477251082) (lf 116557292929076) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823216705591) (lf 131954818023464) (lf 69823216705591) (lf 69823216705591)) (node (lf 12765570287405265141786) (lf 9371981917422762115126) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162371) (lf 6124985642184786214924) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3359031) (lf 999907975236206624) (lf 1335443)) (node (lf 56628003282983) (lf 1008922873824018516) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023044291) (lf 918844286689706028) (lf 127008023044291) (lf 127008023044291)) (node (lf 1603338648727093284) (lf 1053952276853243968) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 7526974222789667537028) (lf 3408225) (lf 909828291610361904) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 1080949679992504348) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 954868679756480564) (lf 16040714439) (lf 16040714439)) (node (lf 1974501) (lf 1080987069293920352) (lf 1974501) (lf 1974501))) (node (node (lf 46732801122309) (lf 1144000076319801372) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802505339063) (lf 13422198824) (lf 135802505339063) (lf 135802505339063)) (node (lf 118211661586583) (lf 1053968763756265524) (lf 118211661586583) (lf 118211661586583)) (node (lf 135255098540210) (lf 9372063008604333998182) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 2214830093) (lf 128651921014836) (lf 2214830093) (lf 2214830093)) (node (lf 9371810785588483047582) (lf 1144030862041055272) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 69825498701855) (lf 119860189937722) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227913) (lf 828753600296828940) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3293509) (lf 792723701350400036) (lf 11074084997)) (node (lf 26940786663461) (lf 1008926169741606923) (lf 26940786663461) (lf 26940786663461)) (node (lf 118760746287240) (lf 8265096202707324796972) (lf 118760746287240) (lf 118760746287240)) (node (lf 108203214782563847118798886) (lf 8043744292016778559552) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1302673) (lf 3391851) (lf 111063023091786) (lf 1302673)) (node (lf 62125695688745) (lf 1053928081825677340) (lf 62125695688745) (lf 62125695688745)) (node (lf 6107586579) (lf 126457259802676) (lf 6107586579) (lf 6107586579)) (node (lf 69826438324327) (lf 1144050658216755320) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10256777044239291965446) (lf 131948911853579) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653868811560468630) (lf 1026920777309929512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549291054346977364) (lf 1026920777309962294) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 17114783975) (lf 7453223270889304653832) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375596055) (lf 981884783653765174) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 1144039658134208552) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862815) (lf 1117004865827602490) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178773) (lf 8191102047635353419796) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1368199) (lf 3178833) (lf 792724800862027814) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 1117021359777448042) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478226456714) (lf 9371981911925203976236) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 66527500755045) (lf 1008918480139583564) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473613) (lf 3391859) (lf 999906876395864132) (lf 3288473613)) (node (lf 132503030833297) (lf 1053952274437324828) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531270608053633044) (lf 1008922871206674484) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140203773485231) (lf 9371999948313946046548) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12416360585) (lf 1080958476085461003) (lf 12416360585) (lf 12416360585)) (node (lf 483373) (lf 109964048203816) (lf 483373) (lf 483373)) (node (lf 15101272277) (lf 9150503894947532996662) (lf 15101272277) (lf 15101272277)) (node (lf 16711876792) (lf 7969786148149640167432) (lf 16711876792) (lf 16711876792))) (node (node (lf 2617548835) (lf 126452897726522) (lf 2617548835) (lf 2617548835)) (node (lf 11953868503918561476612) (lf 1035922479140732972) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332690018337) (lf 1117010363385823290) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326235) (lf 101165136936982) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 792724797103849504) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 125357748158475) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687883331) (lf 1144008871808286764) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369789603) (lf 1080992560946430010) (lf 15369789603) (lf 15369789603))) (node (node (lf 42334217805837) (lf 3359067) (lf 999890383721447462) (lf 42334217805837)) (node (lf 97318390243469) (lf 819740897712701468) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 116553870164020) (lf 6376005711) (lf 6376005711)) (node (lf 16040943819) (lf 1117010368754810966) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403094675) (lf 9060122635) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680279) (lf 963864884028997672) (lf 34638307680279) (lf 34638307680279)) (node (lf 103367511405016791359471638) (lf 1144034160575987764) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974931) (lf 9371981940512506298464) (lf 974931) (lf 974931))) (node (node (lf 711654513434574986) (lf 119855827861556) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 96114251527134608856825886) (lf 1026932871938015272) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 120410684874907) (lf 963875879145439290) (lf 120410684874907) (lf 120410684874907)) (node (lf 3252619) (lf 7010429357724455305228) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 3391803) (lf 6494001601647080685604) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 1117009264881107028) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 1008916279237279788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 125909249589412) (lf 7896125303430559924288) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 253969) (lf 3375461) (lf 972874282441506864) (lf 253969)) (node (lf 11879702699) (lf 7896026204447548293148) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192781) (lf 1026926274868150324) (lf 62128917192781) (lf 62128917192781)) (node (lf 1876141) (lf 1053967670552903780) (lf 1876141) (lf 1876141))) (node (node (lf 14295408787) (lf 100059182333963) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841255) (lf 119852807651368) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804116066455) (lf 1080992560946430004) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 5460866824533992112136) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537353364) (lf 136348502523956) (lf 10537353364) (lf 10537353364)) (node (lf 4362477601) (lf 1144031961552699432) (lf 4362477601) (lf 4362477601)) (node (lf 105784551419033653416149022) (lf 128656283091002) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178765) (lf 882806691430170636) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3227975) (lf 7969849213937586257956) (lf 13221601413)) (node (lf 57727649128487) (lf 1117012562409111563) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979623499) (lf 8043744281021662281772) (lf 58829979623499) (lf 58829979623499)) (node (lf 127008828350631) (lf 9371909865326282195008) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433739) (lf 3539307) (lf 118759604682840) (lf 1433739)) (node (lf 62126769446957) (lf 900825489059872796) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 139651399532596) (lf 14295916691) (lf 14295916691)) (node (lf 110621361578709332299202606) (lf 9150593979034708475980) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12282224791) (lf 94561490010123) (lf 12282224791) (lf 12282224791)) (node (lf 16711688377) (lf 13422247976) (lf 16711688377) (lf 16711688377)) (node (lf 123709622509781) (lf 1116992771199549494) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577781943) (lf 738665112659066888) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966579355) (lf 1144014369970962486) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 1117024657037197352) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612367) (lf 1008922871206674490) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326229) (lf 909808493958610964) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1188959098322862084) (lf 3293521) (lf 909828290939273254) (lf 1188959098322862084)) (node (lf 1053936882281627786) (lf 85765799608348) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535388921925) (lf 864791188308672564) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500754985) (lf 1080976074177642572) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5435957257) (lf 3375481) (lf 8191327255104513048646) (lf 5435957257)) (node (lf 1080961229026328720) (lf 9150539909450900865052) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118761551708356) (lf 1080980466318344244) (lf 118761551708356) (lf 118761551708356)) (node (lf 9372026984762366017710) (lf 8412724221582542372950) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 101165137297544) (lf 100059182432267) (lf 101165137297544) (lf 101165137297544)) (node (lf 532509) (lf 1053947873035026472) (lf 532509) (lf 532509)) (node (lf 136904298930377) (lf 8486466144289054965814) (lf 136904298930377) (lf 136904298930377)) (node (lf 1720444884563640382) (lf 855758702970912776) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3422904355) (lf 131948912001035) (lf 3422904355) (lf 3422904355)) (node (lf 125908377182403) (lf 1144008871808237612) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401457315872) (lf 1117012562409111610) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277089) (lf 882787997316579350) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 1071939182069088278) (lf 155653)) (node (lf 11476983971) (lf 109964048203787) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853765) (lf 109962705977388) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101313240) (lf 1117015860944044090) (lf 15101313240) (lf 15101313240))) (node (node (lf 13490069641) (lf 3473749) (lf 1071957877524906022) (lf 13490069641)) (node (lf 26941055131661) (lf 6715389547731715719196) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920104460) (lf 981884780365135924) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13282160193960349040680) (lf 1008922878186094676) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11879456909) (lf 3506553) (lf 999910174930747466) (lf 11879456909)) (node (lf 3959857203) (lf 8634058096983858167836) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 1026938369496236084) (lf 1761367) (lf 1761367)) (node (lf 1974385) (lf 8855464093750886432854) (lf 1974385) (lf 1974385))) (node (node (lf 118759605043336) (lf 105557411659783) (lf 118759605043336) (lf 118759605043336)) (node (lf 1564735) (lf 116561655005224) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 8634085132875273601078) (lf 1794139) (lf 1794139)) (node (lf 140204310257855) (lf 8191327221019652587528) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597573) (lf 3211569) (lf 999890383049900064) (lf 1597573)) (node (lf 125355869642914) (lf 139651399606398) (lf 125355869642914) (lf 125355869642914)) (node (lf 98531217821735768159698950) (lf 8043645201829859950636) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442787) (lf 918844288031883328) (lf 15772442787) (lf 15772442787))) (node (node (lf 95118293082253) (lf 3162463) (lf 882798992432857130) (lf 95118293082253)) (node (lf 1433647) (lf 954848888547082268) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 126450682773556) (lf 6375989319) (lf 6375989319)) (node (lf 131407411765419) (lf 1053962172994764890) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161207443) (lf 85771235524636) (lf 14161207443) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 1053936877918584872) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804653084887) (lf 1117015860944044084) (lf 135804653084887) (lf 135804653084887)) (node (lf 1666396739890462770) (lf 8855473108646722584676) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1286173) (lf 123154631229492) (lf 1286173) (lf 1286173)) (node (lf 140200686117047) (lf 981901273039798312) (lf 140200686117047) (lf 140200686117047)) (node (lf 1826911) (lf 1053947873035026490) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 7969660049559096819724) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 3309887) (lf 747687705076613156) (lf 1409392645)) (node (lf 127005875298467) (lf 1026938371845161046) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502125705) (lf 1117002670294368300) (lf 119310502125705) (lf 119310502125705)) (node (lf 61029942616103) (lf 9371864829330008408128) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647179) (lf 3359079) (lf 1071953475720249392) (lf 647179)) (node (lf 12819226795) (lf 918820090991296540) (lf 12819226795) (lf 12819226795)) (node (lf 12396716473473078771728) (lf 1144019866924613684) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 69826572574827) (lf 1080990367828803686) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1237015) (lf 116557292929064) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 131948911951912) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061472918) (lf 1144050653250650164) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798679) (lf 738665108095631368) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214846487) (lf 100064618299446) (lf 2214846487) (lf 2214846487)) (node (lf 12953567408) (lf 1080987063388209192) (lf 12953567408) (lf 12953567408)) (node (lf 123710025195727) (lf 963882476215304250) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326221) (lf 972854492306014220) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3195211) (lf 8191327236412815376420) (lf 1105927)) (node (lf 57727649128457) (lf 1144037459715145824) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291233317385788735498) (lf 8412724198492798189612) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108016365720846534) (lf 9150593972437638709312) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433759) (lf 3375473) (lf 999903577189777470) (lf 1433759)) (node (lf 91882494649641645491191824) (lf 8633941003393546321948) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698569875) (lf 1026932871938015284) (lf 14698569875) (lf 14698569875)) (node (lf 132507192058063) (lf 8412679184486756958292) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7896026205551422750854) (lf 109962706608172) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959775259) (lf 123151745237032) (lf 3959775259) (lf 3959775259)) (node (lf 136904298930391) (lf 8486367065097252634678) (lf 136904298930391) (lf 136904298930391)) (node (lf 206716307161192) (lf 747672310303211528) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 53330676293663) (lf 117656804573242) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235342531) (lf 109962705928236) (lf 15235342531) (lf 15235342531)) (node (lf 8265145767599913156766) (lf 1144030862041055290) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293463) (lf 7305658333195195957270) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548871) (lf 3326247) (lf 8191102050933888303130) (lf 548871)) (node (lf 15235113123) (lf 116561655005195) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167502018) (lf 981879282807029804) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7181475939) (lf 1080989262411497530) (lf 7181475939) (lf 7181475939))) (node (node (lf 352267) (lf 3424599) (lf 7969885243834116915238) (lf 352267)) (node (lf 3288703013) (lf 7895981168451274506268) (lf 3288703013) (lf 3288703013)) (node (lf 112713566560397) (lf 1053942375476805684) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076801099) (lf 1144030867007455316) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1543675923) (lf 3416479) (lf 130849266532432) (lf 1543675923)) (node (lf 3691405331) (lf 9150593952646429409308) (lf 3691405331) (lf 3691405331)) (node (lf 52232641470535) (lf 1117010363385823284) (lf 52232641470535) (lf 52232641470535)) (node (lf 62129454063665) (lf 9150666044325327929434) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 50031738740763) (lf 13422198795) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356211759) (lf 125357748158504) (lf 35738356211759) (lf 35738356211759)) (node (lf 1558297154224275482) (lf 8634103147273783115830) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 140204243140798) (lf 5682263784414951669772) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1204363) (lf 3391797) (lf 972881979022753824) (lf 1204363)) (node (lf 125355869642884) (lf 1080976068271767563) (lf 125355869642884) (lf 125355869642884)) (node (lf 127007486189767) (lf 8855301941074556616748) (lf 127007486189767) (lf 127007486189767)) (node (lf 1603338648727339076) (lf 1008916280579457088) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 112710479093893) (lf 3318163) (lf 8781650071668893925418) (lf 112710479093893)) (node (lf 7449485359) (lf 1026906483658752028) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 139646432919604) (lf 14966972619) (lf 14966972619)) (node (lf 1925349) (lf 1026943873765376096) (lf 1925349) (lf 1925349))) (node (node (lf 1220629) (lf 85771235573788) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 100059182432296) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 1080989262411497524) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859795) (lf 9372026978707803340900) (lf 1859795) (lf 1859795))) (node (node (lf 15944730714125) (lf 126452897726516) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019871287656622) (lf 1053958868151468072) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 69825498701911) (lf 112163608428602) (lf 69825498701911) (lf 69825498701911)) (node (lf 3383707) (lf 7305586270103599759372) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 828759099465662500) (lf 4630814725)) (node (lf 1035927981061849222) (lf 1117010364392734806) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514207752328) (lf 9150503889449974857772) (lf 110514207752328) (lf 110514207752328)) (node (lf 65428391780423) (lf 8412670166292385923136) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 81605370723245044590002182) (lf 3309929) (lf 999907981276201030) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 1008892084880883740) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 119860189937716) (lf 6107603027) (lf 6107603027)) (node (lf 62129856897071) (lf 1117021363871088746) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10256632915856606773254) (lf 123151745089547) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 864791188308672552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 954863182198292534) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 6125057697579801018376) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228112411) (lf 954863185889493046) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 1053967664244621352) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862871) (lf 1035940071326974010) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260687) (lf 738671709728833556) (lf 3260687) (lf 3260687)))) (node (node (node (lf 581639) (lf 3391821) (lf 828755801064947750) (lf 581639)) (node (lf 32438747488291) (lf 1117019160485757030) (lf 32438747488291) (lf 32438747488291)) (node (lf 129207314768067) (lf 8486529189186280128556) (lf 129207314768067) (lf 129207314768067)) (node (lf 1108016365720617126) (lf 9150666030031676768320) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1187857) (lf 3482023) (lf 909834883848290372) (lf 1187857)) (node (lf 132504104607919) (lf 981894680399265820) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972254741) (lf 1117004865827602484) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203773485287) (lf 9371972926716181774420) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 12416376969) (lf 1026915282100977708) (lf 12416376969) (lf 12416376969)) (node (lf 11584834533905444192282) (lf 131948912001064) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16711885015) (lf 1117002670965456950) (lf 16711885015) (lf 16711885015)) (node (lf 16712122552) (lf 8781397851398063046664) (lf 16712122552) (lf 16712122552))) (node (node (lf 87046201075363972919820304) (lf 123151745237003) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55530505150531) (lf 981879282806980652) (lf 55530505150531) (lf 55530505150531)) (node (lf 9371950412022486253726) (lf 1035945568885194810) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3244315) (lf 7305676347593705472022) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286739) (lf 3244331) (lf 792723697592205344) (lf 286739)) (node (lf 55528894275619) (lf 123158724870151) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670172895966150788) (lf 1053936877918699564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504023779) (lf 1080990361923141690) (lf 15504023779) (lf 15504023779))) (node (node (lf 1400971) (lf 3227993) (lf 8191327237512327004198) (lf 1400971)) (node (lf 97318390292621) (lf 8855211860285916020764) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 105557411708980) (lf 1695823) (lf 1695823)) (node (lf 1630363545429098538) (lf 1035945575461994582) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1812127763) (lf 3441023) (lf 1812127763) (lf 1812127763)) (node (lf 3557072917) (lf 109962705862696) (lf 3557072917) (lf 3557072917)) (node (lf 65426780905495) (lf 1053962166686400564) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175194289) (lf 9371972933313251541088) (lf 16175194289) (lf 16175194289))) (node (node (lf 85232590957989897410068490) (lf 116553870114827) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216672815) (lf 136352864600104) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245066955) (lf 109964048203834) (lf 122610245066955) (lf 122610245066955)) (node (lf 3187075) (lf 6272559594774731063308) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3408183) (lf 999917870841004064) (lf 1597587)) (node (lf 56628540153895) (lf 1008922871206674443) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023109831) (lf 954873083708735532) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369789637) (lf 1080973874617516096) (lf 15369789637) (lf 15369789637))) (node (node (lf 7527046280383705464964) (lf 3440993) (lf 101166881570864) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 1116978477548339228) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 963875879145439284) (lf 16040845519) (lf 16040845519)) (node (lf 1974477) (lf 1117015866312949856) (lf 1974477) (lf 1974477))) (node (node (lf 10182836931262867980292) (lf 94560953106443) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107859607) (lf 112155286732840) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 1080990361923141684) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 9150666053121420951658) (lf 2023543) (lf 2023543))) (node (node (lf 1946329101) (lf 128649974415371) (lf 1946329101) (lf 1946329101)) (node (lf 1144019320927797406) (lf 981902372551442472) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69825364451415) (lf 123158724870202) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260681) (lf 828755799320117260) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 891813892295540772) (lf 13221568645)) (node (lf 22542605918217) (lf 1026940568519524363) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 8412670155297269645356) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118569510) (lf 8265105220901695832128) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1433745) (lf 3441003) (lf 111063023288394) (lf 1433745)) (node (lf 62126769446959) (lf 1080949679992553500) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430150867) (lf 128656283090996) (lf 14430150867) (lf 14430150867)) (node (lf 69826438324303) (lf 8412679180088710447180) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 84023517546408279781031942) (lf 136348502523944) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 1035927976698888232) (lf 12953526455) (lf 12953526455)) (node (lf 1549304248486510676) (lf 1035927976698921014) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 17114783959) (lf 738665111048454152) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375858207) (lf 1026920779927552054) (lf 6375858207) (lf 6375858207)) (node (lf 5570617411) (lf 1053968763756265512) (lf 5570617411) (lf 5570617411)) (node (lf 122610245099727) (lf 1144026463994478650) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195157) (lf 8781397857995132813332) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1630343) (lf 3211601) (lf 855785095410728998) (lf 1630343)) (node (lf 783720904639398026) (lf 1144050653854679160) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8634058123378647646346) (lf 9150666019036560490540) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 57731273498665) (lf 1026932878649098316) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5435957261) (lf 3424627) (lf 1071964470836527172) (lf 5435957261)) (node (lf 132504104607889) (lf 7896161312436369653788) (lf 132504104607889) (lf 132504104607889)) (node (lf 1531272257522401300) (lf 1026937269984591924) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 140203773452495) (lf 9150666041026793046100) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14563844233) (lf 1116987273641295883) (lf 14563844233) (lf 14563844233)) (node (lf 483357) (lf 954868679756480552) (lf 483357) (lf 483357)) (node (lf 136903762026697) (lf 8634031089679745056822) (lf 136903762026697) (lf 136903762026697)) (node (lf 2089087) (lf 792708308187611144) (lf 2089087) (lf 2089087))) (node (node (lf 2885984291) (lf 126450682773515) (lf 2885984291) (lf 2885984291)) (node (lf 11953940561512599404548) (lf 1053936877918650412) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 53332689952801) (lf 1144031961552699450) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178785) (lf 8191210135125922136086) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 101166210138144) (lf 1106053)) (node (lf 55528088969221) (lf 126457260073062) (lf 55528088969221) (lf 55528088969221)) (node (lf 12027664488512300269574) (lf 900825490133614636) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772475619) (lf 1117021358502264890) (lf 15772475619) (lf 15772475619))) (node (node (lf 80999653353768227677749252) (lf 3391835) (lf 8781650069469870669862) (lf 80999653353768227677749252)) (node (lf 11879686309) (lf 85765799706652) (lf 11879686309) (lf 11879686309)) (node (lf 7449747535) (lf 117653516009524) (lf 7449747535) (lf 7449747535)) (node (lf 16040943787) (lf 1144031966519083094) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013707411) (lf 13422878731) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 981879282806915112) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110882003) (lf 1026943867054456884) (lf 122610110882003) (lf 122610110882003)) (node (lf 974899) (lf 9371999954911015813216) (lf 974899) (lf 974899))) (node (node (lf 8043492070650799079562) (lf 119852807651339) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96114251527134608588390430) (lf 1053954470104891432) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122060489244874) (lf 981890277923356730) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260675) (lf 7231790286609372577804) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3178813) (lf 828753601907441700) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 1144030862645379156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489772093574) (lf 1026930677746794540) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892455) (lf 8265060184905422045248) (lf 1892455) (lf 1892455))) (node (node (lf 385041) (lf 3391845) (lf 96764003221552) (lf 385041)) (node (lf 11879702695) (lf 8633895967397272535068) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192721) (lf 1035933474257109044) (lf 62128917192721) (lf 62128917192721)) (node (lf 1679533) (lf 1080989268317175908) (lf 1679533) (lf 1679533))) (node (node (lf 10537312389) (lf 9060171816) (lf 10537312389) (lf 10537312389)) (node (lf 105015642841239) (lf 123151745187880) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571270) (lf 1117021358502264884) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147447) (lf 7305586267904576503816) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537353356) (lf 136347495333899) (lf 10537353356) (lf 10537353356)) (node (lf 106115691389105) (lf 1026940568519524392) (lf 106115691389105) (lf 106115691389105)) (node (lf 105785658228184424664121374) (lf 131954818023482) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195149) (lf 909828289194442764) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3260743) (lf 855774096133701668) (lf 11074183301)) (node (lf 57727112241161) (lf 1144034161180262490) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979639883) (lf 8265105209906579554348) (lf 58829979639883) (lf 58829979639883)) (node (lf 135805726941383) (lf 8412697187890150195264) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695883) (lf 3162479) (lf 122058139566174) (lf 1695883)) (node (lf 62126769446953) (lf 7527136358968959959068) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698602707) (lf 954875276826345524) (lf 14698602707) (lf 14698602707)) (node (lf 110621361574202983892762670) (lf 9371972922318135263308) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14429708439) (lf 94567328546860) (lf 14429708439) (lf 14429708439)) (node (lf 136352328261814) (lf 112155286781992) (lf 136352328261814) (lf 136352328261814)) (node (lf 119311441764553) (lf 900825490804703286) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577650871) (lf 6494001586253917896712) (lf 16577650871) (lf 16577650871))) (node (node (lf 12819095703) (lf 105562176487482) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 1144046255204073512) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612319) (lf 1035944469373550650) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162391) (lf 7305649325995941199894) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9740061023700435124228) (lf 3342673) (lf 101166210482214) (lf 9740061023700435124228)) (node (lf 1053937981793255562) (lf 864776894657396764) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535388921869) (lf 109963377033268) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642341) (lf 1117004871196672076) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288604689) (lf 3408249) (lf 1071965570348154950) (lf 3288604689)) (node (lf 1080969475564880016) (lf 8265105201110486532124) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 118761551708308) (lf 1117009263874179124) (lf 118761551708308) (lf 118761551708308)) (node (lf 8855513644349823500462) (lf 8486511197877514797142) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118757323341960) (lf 3892740103) (lf 118757323341960) (lf 118757323341960)) (node (lf 434221) (lf 1080969471201902632) (lf 434221) (lf 434221)) (node (lf 15101272265) (lf 8855401025763917086774) (lf 15101272265) (lf 15101272265)) (node (lf 1720444884563509310) (lf 882780300735184904) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 11208532131) (lf 136348502523962) (lf 11208532131) (lf 11208532131)) (node (lf 117111747322053) (lf 819749694074175532) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401054597152) (lf 1026943867054456890) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326241) (lf 891795194960723990) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 972862187813208090) (lf 286725)) (node (lf 12013854883) (lf 1008911876090232843) (lf 12013854883) (lf 12013854883)) (node (lf 125907571875973) (lf 918828887084318764) (lf 125907571875973) (lf 125907571875973)) (node (lf 1843416) (lf 1144037459110920250) (lf 1843416) (lf 1843416))) (node (node (lf 900799099506311300) (lf 3490133) (lf 855775195645329446) (lf 900799099506311300)) (node (lf 3020251173) (lf 774704901707366428) (lf 3020251173) (lf 3020251173)) (node (lf 1495237412451287052) (lf 1008906378532012084) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13282196222757368004648) (lf 1053958874459881556) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11879456905) (lf 3539321) (lf 118754235842640) (lf 11879456905)) (node (lf 3557187619) (lf 8412724189696705167388) (lf 3557187619) (lf 3557187619)) (node (lf 52232775721031) (lf 1035945568885194804) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129856913489) (lf 9371972927815693402198) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269787) (lf 105562176487476) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 117661166649384) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909905995) (lf 9150593966940080570422) (lf 52232909905995) (lf 52232909905995)) (node (lf 140203773386943) (lf 999873891047030792) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1204359) (lf 3244337) (lf 91266444738592) (lf 1204359)) (node (lf 1026915284114751620) (lf 139651399532555) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118210990497987) (lf 8265006130714777223212) (lf 118210990497987) (lf 118210990497987)) (node (lf 8634112179769926238370) (lf 954873085050912832) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112710479126669) (lf 3211615) (lf 8781541985277836836906) (lf 112710479126669)) (node (lf 3288719403) (lf 963856087936040988) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 128649974464564) (lf 7449731143) (lf 7449731143)) (node (lf 129207851638955) (lf 1080983770759037018) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013756563) (lf 85765799510023) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503480342) (lf 1080958476085461032) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610110881943) (lf 1144037459110920244) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023651) (lf 9150621013826612281444) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236565) (lf 125353386082356) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117039) (lf 1008922871206674472) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690034775) (lf 1080969471201902650) (lf 53332690034775) (lf 53332690034775)) (node (lf 3482023) (lf 8191020978444014092300) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 6494019616045590200356) (lf 2483134469)) (node (lf 127005875364007) (lf 1035945571099918422) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502109321) (lf 1144024268058640428) (lf 119310502109321) (lf 119310502109321)) (node (lf 57731273252903) (lf 7896161332227578953792) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385055) (lf 3408231) (lf 909834889216999492) (lf 385055)) (node (lf 16040452267) (lf 954848888547131420) (lf 16040452267) (lf 16040452267)) (node (lf 12396716473473078755344) (lf 112163608428596) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129856929871) (lf 1117019164847833190) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 47830836371475) (lf 117656804573224) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968320663) (lf 136347495333928) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 864791188308705334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798647) (lf 747672307484590088) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228128799) (lf 109963377696822) (lf 4228128799) (lf 4228128799)) (node (lf 12953518256) (lf 1117015860944044072) (lf 12953518256) (lf 12953518256)) (node (lf 140202833862875) (lf 981896874993221690) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162383) (lf 7969687075554907602964) (lf 3162383) (lf 3162383)))) (node (node (node (lf 73735) (lf 3244363) (lf 972867686445547556) (lf 73735)) (node (lf 10920940892388331929636) (lf 1144037459110920203) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 129207314784459) (lf 8486511174787770613804) (lf 129207314784459) (lf 129207314784459)) (node (lf 1108016365720846502) (lf 9371972915721065496640) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695903) (lf 3408241) (lf 8191327250706466537534) (lf 1695903)) (node (lf 91882494649641645491159056) (lf 9150449837458353291292) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8043744303020015894674) (lf 1035940071326974004) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192058031) (lf 8855401042256591503444) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10134659209) (lf 109962705862667) (lf 10134659209) (lf 10134659209)) (node (lf 34638576115755) (lf 125351036928040) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272279) (lf 963880283634581558) (lf 15101272279) (lf 15101272279)) (node (lf 206716307161176) (lf 7969741112153366380552) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 53330676293661) (lf 119855827861562) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 918828887084269612) (lf 14161633475) (lf 14161633475)) (node (lf 9371954918371161194654) (lf 981902372551442490) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3326231) (lf 7969741119849947774998) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155659) (lf 3457321) (lf 882790196339834906) (lf 155659)) (node (lf 8338730055520019054755) (lf 117661166649351) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7822338331541218279556) (lf 1008900880973905964) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181492323) (lf 1117018059967332410) (lf 7181492323) (lf 7181492323))) (node (node (lf 614411) (lf 3490135) (lf 8191246172719034187814) (lf 614411)) (node (lf 26941055082509) (lf 8043555121041219354652) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980237) (lf 1080963973643681844) (lf 13758980237) (lf 13758980237)) (node (lf 61030076604459) (lf 981902379933450326) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812111379) (lf 3359103) (lf 999917871512141912) (lf 1812111379)) (node (lf 12282388643) (lf 94561490010152) (lf 12282388643) (lf 12282388643)) (node (lf 47834326425623) (lf 1144031961552699444) (lf 47834326425623) (lf 47834326425623)) (node (lf 1657386792662138960) (lf 8634103170363527299168) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 85231410240267290920763402) (lf 112155286732807) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956087) (lf 126457259802664) (lf 69823350956087) (lf 69823350956087)) (node (lf 1558297154224209946) (lf 8855464076158700388406) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 140203706269886) (lf 666609712812425228) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1335435) (lf 3473717) (lf 999903577189629984) (lf 1335435)) (node (lf 1368103) (lf 1117004867103031372) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 9150449846254446313516) (lf 127008023060679) (lf 127008023060679)) (node (lf 1603338648727339044) (lf 1026930679088971840) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 112711552966797) (lf 3342687) (lf 882806693846089776) (lf 112711552966797)) (node (lf 3154468903) (lf 1035913683047710748) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 109964048203828) (lf 16040714443) (lf 16040714443)) (node (lf 1925325) (lf 1035951073020133472) (lf 1925325) (lf 1925325))) (node (node (lf 46732801122323) (lf 963856091224653852) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091751) (lf 3892740136) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631495) (lf 1117018059967332404) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 9150639029324633423974) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 126450682724363) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019871287656606) (lf 1080980466318344232) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 53332690001951) (lf 116561655005242) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178761) (lf 7969687071156861091852) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 7453277329477995986980) (lf 9463472261)) (node (lf 1035927981531652230) (lf 1117010363385823243) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972888033719779464) (lf 9371864818334892130348) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 61029808136231) (lf 9150539929242110165056) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187979) (lf 3342697) (lf 108864000032838) (lf 1187979)) (node (lf 1450033) (lf 1026906483658801180) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 123158724870196) (lf 6107619411) (lf 6107619411)) (node (lf 69826572574799) (lf 1144042961635360874) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10256777031044682629126) (lf 126452897726504) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076626847213796245654) (lf 963870381587218472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769431) (lf 963870381587251254) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130775) (lf 6493992579054663139336) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375596059) (lf 963870384875814966) (lf 6375596059) (lf 6375596059)) (node (lf 5570601027) (lf 1080989262411497512) (lf 5570601027) (lf 5570601027)) (node (lf 123710025162911) (lf 1053954470104891450) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293455) (lf 828753600833699860) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122439) (lf 3457357) (lf 828759099599880230) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 1144040758250029158) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 9150611975841031946284) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870067985174806694) (lf 963882483865796684) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1140957193) (lf 3506545) (lf 972885277557784644) (lf 1140957193)) (node (lf 106114751766673) (lf 1026930676673052700) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531272257522516036) (lf 1144026463994478644) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 131407411994831) (lf 8855473099850629562452) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14563860617) (lf 1026915279751708683) (lf 14563860617) (lf 14563860617)) (node (lf 532539) (lf 136347495383080) (lf 532539) (lf 532539)) (node (lf 123709622493385) (lf 1144024268729729078) (lf 123709622493385) (lf 123709622493385)) (node (lf 136905708208312) (lf 828759097586614280) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10625756967207516225552) (lf 125353386082362) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042086981) (lf 1008900880973856812) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 1053959967663112250) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 891813891356016662) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548883) (lf 3260715) (lf 101166075904032) (lf 548883)) (node (lf 29140078370853) (lf 123158724870155) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167501956) (lf 1080958476085575724) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772459235) (lf 1117019159478976570) (lf 15772459235) (lf 15772459235))) (node (node (lf 1663115) (lf 3277145) (lf 972868785957175334) (lf 1663115)) (node (lf 11879686315) (lf 9150359765465805717532) (lf 11879686315) (lf 11879686315)) (node (lf 5436465227) (lf 13422247988) (lf 5436465227) (lf 5436465227)) (node (lf 1630363545428901930) (lf 1053959973971509334) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5570224147) (lf 3473791) (lf 5570224147) (lf 5570224147)) (node (lf 1387137825643986964) (lf 918828887084204072) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215151174) (lf 1080983764853276724) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175186096) (lf 8855473106447699329120) (lf 16175186096) (lf 16175186096))) (node (node (lf 120407194837147) (lf 117656804573236) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216672799) (lf 954875276826345512) (lf 69823216672799) (lf 69823216672799)) (node (lf 122610245066907) (lf 918839882200645690) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 6493920523659648335884) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597603) (lf 3424567) (lf 118754235842592) (lf 1597603)) (node (lf 56628540203047) (lf 1026937272333533268) (lf 56628540203047) (lf 56628540203047)) (node (lf 7896134315035445444742) (lf 963880282963492908) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 125909316706469) (lf 1117002671636545600) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7527046286980775231620) (lf 3490145) (lf 101166881767472) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 1144000075715215388) (lf 7449468967) (lf 7449468967)) (node (lf 1071978770998051014) (lf 981890277923356724) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1974445) (lf 1144037464077221984) (lf 1974445) (lf 1974445))) (node (node (lf 10182981046450943836164) (lf 9060122664) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 116553870114856) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 1117019159478976564) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523817079) (lf 9372063010803357253738) (lf 8523817079) (lf 8523817079))) (node (node (lf 86322065875085) (lf 128652189450292) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 1008923970718318632) (lf 1581121) (lf 1581121)) (node (lf 69825364418639) (lf 125357748158522) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293449) (lf 7453250294686092181516) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 101166076264484) (lf 10000375941)) (node (lf 57727112241189) (lf 1035947770123173978) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081294923) (lf 9150539918246993887276) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407143526599) (lf 8412679173491640680512) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695889) (lf 3457387) (lf 12348883024) (lf 1695889)) (node (lf 35737416605737) (lf 1116978477548388380) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698586323) (lf 131954818023476) (lf 14698586323) (lf 14698586323)) (node (lf 110621361578709332567834702) (lf 9150548943038434689100) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 12282159251) (lf 139647037456424) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184567) (lf 1144014369366392872) (lf 136902151184567) (lf 136902151184567)) (node (lf 1549304248956297302) (lf 1053942375476838454) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 17114783927) (lf 7969732104954111623176) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671579287) (lf 1035927978913873974) (lf 10671579287) (lf 10671579287)) (node (lf 6644359235) (lf 1080990361923141672) (lf 6644359235) (lf 6644359235)) (node (lf 140202699612375) (lf 963886874261880890) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227925) (lf 101165002719252) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3244369) (lf 882806693175001126) (lf 1122313)) (node (lf 8633859947400709554314) (lf 774704900767809564) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478159274122) (lf 9372062976718496792620) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642343) (lf 1035940077903855692) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2214731785) (lf 3506547) (lf 108858631127110) (lf 2214731785)) (node (lf 864788446912544912) (lf 8265096193911231774748) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 117112149942421) (lf 1035944469373550644) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773452463) (lf 8412697199984778100822) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14564139157) (lf 1144008871808172043) (lf 14564139157) (lf 14564139157)) (node (lf 532533) (lf 963875879145439272) (lf 532533) (lf 532533)) (node (lf 14564368585) (lf 9371900852629469298742) (lf 14564368585) (lf 14564368585)) (node (lf 69826438225983) (lf 101164197412872) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2886000675) (lf 128649974464523) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853827) (lf 1080958476085526572) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332287299617) (lf 1026940568519524410) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211553) (lf 855766399552307222) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138821) (lf 3440941) (lf 891803990382395424) (lf 1138821)) (node (lf 55528894341157) (lf 128656283090951) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106338197510) (lf 7527136367765052981292) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007363) (lf 1144042956669141050) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000833945388945089052676) (lf 3440987) (lf 828759099868315690) (lf 81000833945388945089052676)) (node (lf 11879686285) (lf 864776894657495068) (lf 11879686285) (lf 11879686285)) (node (lf 5302214727) (lf 119852807700532) (lf 5302214727) (lf 5302214727)) (node (lf 15772246187) (lf 1008926176720978010) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161191059) (lf 136348502523915) (lf 14161191059) (lf 14161191059)) (node (lf 11437260579116744491030) (lf 1008900880973791272) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441748167) (lf 1035951066443415604) (lf 119311441748167) (lf 119311441748167)) (node (lf 811091) (lf 9150666047623862812768) (lf 811091) (lf 811091))) (node (node (lf 981871590655615114) (lf 123151745187847) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 96114251522628260181950494) (lf 1080976068271767592) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122060489244826) (lf 1008911876090232890) (lf 122060489244826) (lf 122060489244826)) (node (lf 3285391) (lf 7305577262904345001996) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3162431) (lf 747687703466000420) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 1144030862041055243) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466157489704943750) (lf 1035937877001551916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273482311) (lf 8412634137495366893632) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 647185) (lf 3424613) (lf 8191327243009885143088) (lf 647185)) (node (lf 12819243183) (lf 9371765730346996776988) (lf 12819243183) (lf 12819243183)) (node (lf 12396644407632502292496) (lf 1053947873035026484) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1080992568731861164) (lf 1117018065336205412) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 14295474325) (lf 13422878760) (lf 14295474325) (lf 14295474325)) (node (lf 100617327796375) (lf 125351036878888) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 1144042956669141044) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800679) (lf 8191029983444245594120) (lf 8523800679) (lf 8523800679))) (node (node (lf 10537304204) (lf 139646432870407) (lf 10537304204) (lf 10537304204)) (node (lf 106115624272048) (lf 1053962166686400552) (lf 106115624272048) (lf 106115624272048)) (node (lf 105785658228184424395685918) (lf 136352864600122) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244301) (lf 101164465651724) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 882795693897973796) (lf 13221666949)) (node (lf 26940786647049) (lf 1026943867054456843) (lf 26940786647049) (lf 26940786647049)) (node (lf 99739700883462732043010058) (lf 8412679162496524402732) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941351) (lf 8486484164185122619456) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302663) (lf 3285391) (lf 130854232637544) (lf 1302663)) (node (lf 62125695639569) (lf 7822284264148849655836) (lf 62125695639569) (lf 62125695639569)) (node (lf 14430134467) (lf 963882476215304244) (lf 14430134467) (lf 14430134467)) (node (lf 132507192090855) (lf 9150639015030982262860) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14429905047) (lf 94567060160556) (lf 14429905047) (lf 14429905047)) (node (lf 4228341803) (lf 116553870164008) (lf 4228341803) (lf 4228341803)) (node (lf 136903762043093) (lf 7896071254737473241142) (lf 136903762043093) (lf 136903762043093)) (node (lf 9372063017957162926262) (lf 828753600028393480) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14966579351) (lf 13422878778) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 819749693805723692) (lf 15235326147) (lf 15235326147)) (node (lf 140202699579599) (lf 1053958868151468090) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211543) (lf 738672807629848598) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1188972292462395396) (lf 3375445) (lf 972878685722574886) (lf 1188972292462395396)) (node (lf 1417261) (lf 109961632088092) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 918834384642424884) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454227497) (lf 1144026468960944204) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5436088337) (lf 3424633) (lf 111057654382666) (lf 5436088337)) (node (lf 1080969475564863632) (lf 8412679153700431380508) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 972894631594852500) (lf 1144030862041055284) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9372026984762365821102) (lf 8855446079352376918102) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 118759605059732) (lf 9060171828) (lf 118759605059732) (lf 118759605059732)) (node (lf 434205) (lf 1116998268757737512) (lf 434205) (lf 434205)) (node (lf 16711950553) (lf 9371909859828724056118) (lf 16711950553) (lf 16711950553)) (node (lf 1720444884026638398) (lf 8191246156226359771144) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 11476967587) (lf 139647037456442) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 900819992575393836) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101313240) (lf 1035951066443415610) (lf 15101313240) (lf 15101313240)) (node (lf 3195173) (lf 8191246163922941165590) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p39326 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a262f784c495b70ee456d5287863a471a942c31907694a0e01e80a0a503125c03383d3083d49fe033841ea4fb21cc260527ba3d6027293cc1fd053647a23e8c7d1019949de3bb839ea4eb019c0a752738d1e1192938c38703d149be18c8248a4db17d4899526b8f6621da3cdc0670f3549a63e380cca36b46d411d48f3921a23cc3924b4b87162d2a933c06704aa010403c526586d20e62931c7b3104d498607b82590552471a92fc067008601ea92ec3b905cd496e2fa84c4a4b3070406980e50eee1b6c1ce870524af0edc17e51c780ce47d4456880b0472005400391c6a3eb019c3db87e523e947b68f6823e9087237c42151cd819a47340f75255857e488a8ebc01b019a475c3cb4819915a2062427c8f9109d21864238860a4a72114928c8ad0fe12b0e1b88ac2a3d747ac066524f83fe088a3e4c7c9019947661b480cd23b2063a899c0cd098a44cc3e347d5807e019c07b81a700f61f5409a524da42207a28f1c1fd23c5492e1b88e0ca43b017490e524980ce03bc04e807b248f1ecc3df426f86d209ba922c4cf0b4e16328d3c073234d490e26684eea4830234137522f86ee325a407c36f1c65099e9188267101e240a70dcd3b06e2386a6d2d22f1b49387e1b88e1ea47748ec653523f86e6329a91ec371182948ee1b78cbea4730dc41bb8da49cd70dbc735483b921a20ea91bd1f10ff148d643e88470f891f0e40c88ad0f852b4e1b88ad2a4070244082829b24051e863d0887ca4670af4124480f91da203a3d4c7a9110d469e15e91a6a4631cdc3b2522f86e232fa44ec90d113948b63608666a45747c440a52298bf6456c3b348ff920223fa3e7c7cf019922064868880a44f2dac1b88b42a44b1d042d6877ca44707641da52218ce644b2487c911121e46423eac7d512161ec290fc4b50bd1200e0818802a43b07f4111521b86e22a1a90ccc1506e22fd2409c0cd23ae204a408c9091021485e1b88bfaa42b07dc3278240a42723e440352118ff21ece47c87b2a41f01a406691ef02a9483608080cca417039c1da48259026209417147bd92161ef2904d1af05c5481e77588baa40b18bc8dec725237a22ea901c059016148064858812a3db47b440351f980d647e28ffc1c30352033404f91eb8f8e24243dd48038122013c05847a390c21e8606687a30fa11e56401880b0f2a1e843d7885f23d5216e3e580cc8f3703343e387cb0f2a1e6c3d7885b23d747ac03e51fd91f2216a8fdc80b115a217a8fcc1f7047547de1e98513084947d603c8005029920964858824a3e747bc066479f8f3e03328f8c8f90fc147be3f091ed91f21f2a3cfc79f0f9920a63d08828a3d7002420f51e980b2088a3eec9090fb9479e034804101ee479603c91ad819a46b43d751e3859201cc19782488fdf237c3f747e390ae1fd23cfc79f0fc605328e1d1c3100547860e5814ca3bf0b241a751dd9212200a3f5c90b0fd5215e4848856a3b703348ecc7eb23af242c3e451d58f2a474e3fa81eaa3a303f48e7c1e9019a47368d687f4833f024c0cf51cb81a60bda8e4c7e311be20228e3c14d00f247163ee91c392121eba8e0c7f7237f242c3ea51bd922223c2116c0950459451604b9144a3771e8440551b99226234e48688d2a36f03fc0f451b5901603343d087ce845b0b1413c4225844a008c11641a38126068a8d9c1f70471068e09081a2a3630b848d7c0cd104646b648487c6a357034c06a83b4a35301cc16491a783fa09228d2c073059207f412548eb922e1c443d3c7a711d5468e39b877b1dff3bfc3b151a1804a00dc111519f820e0bea891c09303450ebe39b9122875b0ebc07283aca33b1b8c3c5519b8eba0d540af830f069920e61fe84fa8f571eac41c5199840e082439951978aea1daa8cac8870ece1ea63d489048f5b1eb4487519382be0d3a8c8c7370ef9463e47e882d921a20b23d6c7ad11f61d9a8c6c75106ae1dba8c5cc1106e22fc28c4c7370ecd461e1018038a30b1d0c3be4833922220ca8c1c13f03754606267858ca2ff13542b0917d827e13f28bdc37717e145e626684f0a2ef1d3c2b6876a91eb23d439248839202220a8bac74b0f1545ce0938732a2e321fc44dc911113545be44d891111f51e963d28837064545b6392889f120223d2444c91111110bb617a82ed01d545ae01980350c4d45a610682c704ed459e05381bca2cb0b1413a5163858609da8b0c7790e1e243c48888e4a2bf1d8c8aec5f922b723fc48088b4a2b3132c27751578a6e14bc095454587c215128aac09709560f8423b515385c6454640189091045453e25881df0a6e179241fc909107d453603a84390eb210da8a5c85d2293237c3f140dd81ba038c01c42038402080c399514780ea12ac21b5145895a11da8a1c0750ed61d343a7843ea28312d4075513f8e4e1cb42a047718e9a1dc289ec4970985229648488a4a2771d2c3b7513980de041c0435137897e44d642b9133921221ca2f3c2c10e01151604b84ab08dd14fe2a287290a7d178e2f380e70bc544c61028274a25f116c34b512d8eca18bc895c8fd117b243445e51298e621ca40eb81d90699449e22d8590a24b198488d51238eca44863bd8eff91f63bae488890e9dcf3b9c775854d1dfd3b9e2a785511dcd447e39e8766a23b136426d8038a23708141618250a233169c88bc4cf0b154456714854f1c59) (ReplayFast.packedGroup 6 0x12424080a0904b0a040fa882486a30abc0fb8369063a0d42312c62525754d2e01a811d023e10fc9a4c6570cba1cca9a3c6270e654d162e685fe87cb0f941f18732a3b3023415891d890270234158836910254d0e8e1823aa683235c44f858aa45748ac139435186a209ca99fc6e90f114cf62d381eaa6770dc40c7533983e6499c8e18238a66f0df409a5335896210fa999c49b11714cc603881dd01d54cbe1de82f6a65b1d542e6878ca65700f4240807b248f491c04f532990fa1312993c6f10f114c961de83aaa3a71f748e9532383ba0afc1de833107554c86159885aa63f0da40e6818ea63b1adc17e531b83c2450200dc7fb00354c662ae84d510714c5e2fb84bea62b0f2c20e531382320592988c63d08714c3e0f5809f261b1ef43fb530ba4fe104a984c23b0032107a97cc4b525f14c1e15486450e121b628a0c2cd22814c163eb87bea60718743355301a39208fa97fc5f701024bf690881eaa5f712c421b52f98f0e4b92941c28925054bd63eb87bd25e94bde240809ea5eb04d41be809ca5e717dc0f552f1840608a2977c14f23920902976c3d9081d4bae01b8410a46f17cc28481eb246e053a8a9c2a90c8a1c248a9823aa5d3144c0aa52e79172474a93ec8b924f94b961668700a5c713b409b52e1834a050a96fc3d9087d4b7613f80b4a5b7141496cc63d087d0d461a88814a5af191c96ac3cb083d4b4e3aa8788a5a30b34967c4b301d52096153882504e14b369098876a59721cc25f52c98f0e0b341d952c78a2e4b164478724a587226c2c552b986320edc1d552a9813a49743df529b8f660202945c3d908254a0e02381f50f8702743e18270a4ff0f7c1ee8732a4eb01641508491016949ce0e788b8a4d301e48e291e0a4c31d542e68788a4bb1ecc03c525b916e17e21a8d21325310d261a4872b06a147ee8fd841ea4b3205c42183988f9701cc3e552498952496290ac06725151f8604487e0a36b01ac8da51ed80d647b28ffc0f123fd47de08092a88f47127c3d1479580da1e528f3c1c523cd475603591d484df0234137491181f612fa486c49b24b5242e155925c9213023c9394901811e4a6a47cc06d242923de25091f68fab043c3ea48f581124922478c1c5257123b60e2927491c7071493048e1893249fa46fc089250501e6033807880ff019c03f407b80ce01ea040c0670101063e045818e847301ac11c40a181120282138c08d04e106460458190832b022c0ca442180da108220fc06d083d0276044809c88c3023c230441d80da1072212c06d0849108e03684228327022c0c9423d80d608f2120c06b048108ee035823a847f01ac11f415580d205520a7c069029d0546034815082a701a40a9414d80d2053222fc08f08bd118e0478462813f022404f48dd8976120a139c08d04e51196047846491af240447a48c992022322446c901111920de4808836917f240445f486d921a21b240ec90d10391e6647c8798912b23e444a47d791f21f5a45cc90924d11e4e484879290c7242446e48499212218a410c849104122de45c88b6914722e4451488f9172223a443c8b9110d21c645c887091a323b446b48cb91da232a437c8ed10dd230647688c08f3b24443ce48cf92222342462c9111189211e42388e2919b211c46748af908e22ba44cc847113121f6423887c90ab211c42a48ad915a2382455c8ad1199225e46f88aa909b237c44b47fb91be1fea3cbc90b0f2d20f6485884c8fff242c3ff472591ee1c923cec8f10e490e0e41e838280371e7400d47998f32006a3cbc79700351e4e3c9801aa5830da40e682b107314a660359298a3c3045403491e0a57b070c95e523380e648ca8cbc74d232d45a604a9168a2c702548b15165812a4592237c09708dd02de04880b6816b024405a512580e64492124c073049111c604b847088eb025c23a425180e60942126c0730499092e039824a849f01cc127427d812a09f213ac09504e909de04a827684f3025413c5131812a44c213dc09504f510e603a843882cb01c40b240b3812202ca058c0910161021e0378086833b024c0ce419b8126066a0d0c093034110ee03a843a887b01d421e443780ea10da95fc74d0ed5451e1f09146a273014c89c511b80e6446a95ec08b021e069c0c7528b8bee4a2a95dc623007149962b492518e9e1daa906c2ab01fa0ee4170443f80ea10fa8d9d1f5108b22b44224807856a01ac0e69265100e46ca405d2511015475615a81cd06d246cc1cf8807900e23e44204c5b8b5a316a434c84710d11fa648487e88f8f03f4047920d0bee47543e352b9821a053295bc1b103d54ad610d912ca567111433252b1806e1052957c42f0a85204e4098272a55b01bc02980868f9b17bc0f740cd8f9a0332955c16d06a5483624b920ca4df159c30351eb8afa181a3f0d1eb01411f6646f87d88f97019c06680670f9623e43f0926f02994aa638584c0a54f0ee40f452a5811a483a951c31d0f3d4a8642b87ae8f47019c04787a325014a7e2be85fe918f23cc463529da46e07ba94dc3d324e547b68f680cca5330abc8d948659216219294bc095057603aa239c09708e501f603380cd0f8e24243d7807d000e46d294ac2f301d54a4e0339292a3df03348f7814ea52701ec004841ca5230d041da528f820a4a3223bc09708ed4a3603982bd01d54a2e040921103dd)) (q (ReplayFast.packedGroup 6 0xbea59cc8a31232228446886c50d261c643bc4ad1853e0bfe08280b485f30bfc06a82f8955f02bc0df48eb91d62abc5a3867f1a5d2abe341867d167d23ae6a08b450d0234b2178c74b0ea223ac59c836f06ea0dc41b992e505e22abc9f58aab27b22fba557c37306e20dbc3a8874f0e9a1cd43948cbd196a31ec5f18cb907260c242bf860109fa169465986b1230a132c65f89130c1e23ca178c74b0ea223ac59c836f06ea0dc41b992e50e9e1d3439a82f1197a32d45f185ad0d6e1af435d8cc119622b4465d42f186e60dc41ba835b05e2495454142f186b60dbc1ba837106e64b949ec8aaf154e2a6c1c99225122e1e9c1e382cf05e22acc9f08a78a5cb33145fd93d9156d2ce647587510e964b949f8837f06fa2ce49ea8ad927b2306a9f8c74b0ea223ac97293eb195a4f5465053eb86b615fc0bf93e787860f1c0ee93db857e0ed259cd2e511d61d443a5837f27b64f6459c8acca7b74fac9f353d5a5ca0d6c47587510e964f541bf837d27b6495454353dba7aa0dfc972835b0e9a23ac9ed87510e9e1d2c9ec8ac90b5a0f1c55c82f105d22b5453d824f0d9608d4840908527df12d42f353e18d964f7e33c8710a7ab23ac3a78c9d0b5a4b941ad874d27b61d443a5873527aa2f841c08a9d24ab0f0c1e3925503754b963a688eb27b61d3c3a5873527be4b941bc837717c232749f58ca10b5a4f5635b86bd0d7632a464c8ad119454b963a588eb27be32549f9837d18061d3c6cd874d27b61cd42d686b70d7a1aec6d38d971b422b4633892e491d71d3c3a58735025a2b4447593d527be4f849f7837f06ee2b046cd8da7027e1b2c6cc93f127e74fac6cf53f1a7c616b443f8eeb0ef14fbe9f0874b11d64f549ef8ad1025a1d443a78735193a31e46548c95071e1b2c1bc837b0ef62f8454e8913027e220464d84cb09e61af435d8c9907de328a9f0c8eb27aa4f8464a83790d6e2f829f0c8eb27aa0df41bb86b718054f7e6d5837719594f56475812d0ea21d3c3a5835b27be04fc1e183c7057e0ed40f093d50ee616049f053ed995a0df460d53e799420df460753e19b8236d46d793e71b614f7e1ad88eb025a1d3c3a593e106fe2b2456c8b39159a4f9c9ef8ac696730d6c59c53e186b623ac096874f0e9632b464e93e119364f9c59c8ca0a7c30d6c9ef52e58d964b92475d3ed06b623ac9efc5790ee54b9625d9160967315fc3b948eb95a24fb41ad837306e204b43a8874f0e961cd41e183c7070a0afc16783b501ce07849ea8b3905e24fc44758c811926220c64148eb8e961d3c1b88373070a2ce418488ea96732fbc5f58be911062fea475c2cf057e0e143a8874f0e961d3439a82f125ca093c9ef8d0f1a1623ac59c53df8e6a4fc49ef93e10c1e4fba9f8cd271a462cf4475c6cb0cf223ac3bd53ef91061ac469f53df99fe33cc67d8b370b5a4f7a9f0c4cb0f3a23cc43f891327c6349c9f08d22a7db0dc41ba836f025a1d443a7874b18f62a7c6628cb5072604fc659888319724fae2bf8606a7d32b1c1bd8d98a7cf220c1c283c2a7cb182c31753e38996152c27853e18d961dea9efc2350d9642729eec65327af231445d48838996220a902c8bd0c5d34e6305920495a31d443a7874b0e9a2b441b8837506de04b465e8d391a0e2abc645835b027e0e4c1e183c719ee0afc26583b503c24f5468f88838a964894278888312294f562bf860095a31d34652837f06ee2b446d1835b27aa1d343a78ded0e9638640968735027e0f0c6ee8385099613c443f8eeb27ae1df29eac74d0a924f543038dfea7b71d443a58ca506fe0df41bb8ad11826368c9ecc35b07860f1c15f82ef076a07640ee81b902fe05ec0558581010d4f5e3a78ded0e9638642d285ad0c0637fa9ead3d71c2e15442a78ddd1bda45fc9ea53d78a921d3c6f6854b1bba4f5c09f93d4a7af1ca427e53d5994a0dfc56853d389ba167a9e8c11b03354f3e362877aa79b135c41c53cb89ae13ea9e4c35b0edd4f1e1f08438a78b18b420bc8bf11a910362068025082d4f0e02d848d07b6103a9e0c4d709f94efe44088bd0c5a1c7c27753bd8996220427753bb89ae14029dcc15f276f1d742a353b58eba0d329d9c4032763135427f53af8806140a9d6c4d509f94eae3ae815f06994ea63628696a74f233c43553a58eba057c2b08540a74716a42c753a1920a1d9a9cfc2c507614e761fa883d10e94e6e47e8766a733186c30c8038a52b135c2ce42eb85d64a52375c6eb01d54e5e17883c493eb05dc0dd49af935e0dc44fa539583fe09da9c9c08f01124e329c8c08f011a4e129c7c8ff11a94e3625d8484a71749149c4c89f270f23fc3b353858c1a1a629c1c4cd0b21488e1629222a70301ac42f91fd2376216c008823aa6ff023c25188b8a6fb0084111537b87b2110421b48c7918e194a986c1e9261a02729bcc05b01654dde1b4839e9feb072c0e781cd1fe94dd63de8858a6e70f4c9b8c41f26df4a8403c48f780d2144c47b914b02a94db63ee87baa6d70aac1dc8398a6d3010c07c826500f14d9e3e7884507314d96021841f26c74a8403d5361809e02ca9afc4dd0b394d760eb812103354d6e06b80d525ca187437f53598e0e190c36c53578eaa1e2a9aac2bf26a71ad417d5351813a4c340f5534f83a20c740a6534d82ca149c0c252fb87b214dc97d47c3855e07dc3e152bb81ea) (q (ReplayFast.packedGroup 6 0x55361bc82e2aa9713a420753a189961cec28b888f2741429e15b82af214d55260d780f1013d4c3e0d7930ea60b01140789304aa8f506438747e185121f82471c31d11c54bf697e8078aa8b1d642a35543851e0282aa0c9030ed11e863d084c2aa7f1b2c1c7942eaa7b1cec3b3553ba83248c2497c37f125d54e60fb91b4a3f30abc8fc533984aa4ce2a9bc90f246154d60e281eeaa671bb43c549fd86e227f2a98c4132a5f1ae4207552d8ec61e7447d552b90ba47f48a4885b001e053aa94c23512a9549e39687270a853dd67ba8f6aa3ff022c8ff5525856a4a1a336c37f126119a633687270cd1548e0e28f8aa60b06bc98255218fba0532a8fc7370ef147ce18e82b523e554763598410a9ff038c01594feaa1f0f4c22f543d839650f2982c09f260a04daa7fc6b50d5611c29b8c019000e4dc2a2ec74b0ed9280ea7f945d0b02280aa7fc35b28ba1db43a695032a3a53fc039950f210154762c08a1caa37010c03d83f5107a1ec2a8cc60b0c59545e4e38235127d54564c5837113bd4dd69ba809eaa1f191c86e55058ea20d5c3b6545daa2a5174039806f1f0a4254a87807500de114449f545d80ea01cc0389517231a51741ad950521021dbc8668ff10e9a142ca84551780ea01bc2288a02aa230c0ca88536587964d92a8ad5030ed5544e12982551ee5541e07180df00ea01c42f595070bd1544630593e50e8e46f2a81c0e301be1d3ca81550f84ba443aa86c83d07e5542e3a5876a9e7f01d4038806f1f0a3cfc2858f7eaa13291c4e78235128d541e26e8542aa0b038c06f876f28aa540e3a585eaaa031ab423854ff80ea433292dd25b12313dd61298f74a9fb007401486b90d7a08aa81fc37113c525b610b821b12d926864f58371134127761b889dc9eab40fc12e8f54a9f7096412a904c9407280c1bb898a9f0309547c054f98c2a19aaa7bc07300e20e941a452938f6a2174949536b838e4daaa7ac2a923691e563ca823aa9e71cb4398820e95ff2bfc2a78b06a9e307cca77c2b7047553b625f925da4ba21daa75c49708f6117c1f994e9909e219aa73c61d0cc94a461649290a9cb035c06a87870e05538e24694e187b611baa6fc0d301aa05942eb83b4a9bb1d5c3c554db8b2e448aa6cc5d72245535e8cc8248a9ab16240ca527783aa0ae493b54d3839604540aa54d180d2074c3e754cf87d21ccaa66c0d1019e0f6c02f8038a99716642a254c9855e0902a63c05f0822105427c8450a98b04942998164a98706dc9e854c183a20552a5fc103010d52f61bb8ca8a97739643994d7d9afa52e62e68602a96f158c2ff54b5837a06fc08d91229cb312bc35083e908e137c62ad93449afb1cec39e8d7d1cb20dbc6f854b391a222826becd7d29630e94a57c355078552b647e88bd0c5952ae37194a98ea61e22a53c4d5294b1d7439954a389b21042a50c7510ed5527e2ba8838a93b1c8418b51b98c1a18b28c7c757074a1e3238ec67d0e3a230431787190e421d948c783168e3b20bc48183170e3a1d9259cc5a916721c7c38d869323721de259cc5a91672524aa4dc7370ec552660de81bb00ae02d2a4bc871118552563ae853ca78b18349e28692a92716a42c554918c1a22ec4678692a91f1b0c3078692a91b0fe42038038a91715cc9e05489859e1c42a43d06d20f61a3c8425343917e23a24c1c5790edd258e9a1807892bb25744c18962a90b222428c519d8ea646727dac28f1f69520e10c8632a90315a4a2a547f8e9a1db24aec37312b951f6775877aa8f71b043c754798e4a51de44384eea8eb116c88c495d86e22572a39c091012a0a8c35d945093070df44c1547187260ebaa37c21928db1834317546b8d061d92a34c6bb0451519e33f862ea8cb116c2c552518abe4942a30c09701265182a31c60d04d6116c34c546189ae1682a2fc02f044551761ad9454a6e7127c9b95451803e00bc1144323864624b63d58764920f1cf448347a58f4a2452483c3230ece1eae3d58906924b516c496837506e22492496d451125a516e0489459812606f23d4c7a909e1515e0488093037151563a7876ea8a71d3c2b6876ea8a30dfc4c14fb1835a3ec2a27c2c3040a092aa26d25f289747140a65449857a5102a23c05b0169511638c871f0a2d0836105820d0e65510e04682a70f9d51060fe824aa87f193c211543d822a47ba9e9d3d308ed50ee04784a1117150e61329082a86f0ad40ea885aa86b17c42df5433820a0a5405a543183b2066aa17c73f0ef550b6259843ca8570aec14981ff04e950a67e080451fad509e33e8ec4a84b19dc3398ebc921f243c47d54238c1a44b2a10c67d0c66507e8958764a82701c4a09541d88fa11ec7ce541b8e2250663d38902a82f4d8c20e54158d521abc237541380ea14fa9b7c4b30f110c9e24c936f08450c7e18f871d064d20963478824a82300f423e809ea81f162422f540d8cc20942a05c7ef0f82027aa04c1cb022a063aa03c0fb092e47ba971c04b25c5501604a82c501d5500e8aa86af0a8950061648248a7ff049c89185d707594ff608681151f194fee0939122a7f31e5c3d851ef80d247ba9fbc06100714fd615381f5050209c29f9c4a70c86107a9f8c0e901ae092c0118086a7d71c2c17353e183ae04840b253d98a464f56258843ca78f12ac9e351f3838a47cc0a952e583b20b141d55255857a) (ReplayFast.packedGroup 6 0x236446888bf10e2228c48b9393090e163c43586c5103a299a435c86b14be1834242894c90d7169440e87792a3e1d04435881b0c0d21ae52785c314b5207640e8a2707de25ec51f4699811e02344bb86c5275223644688871122e4e4c4b589670c0e180c2bd85a52a3e25d234bc37106fa1a5c35d89608d2f0dc42c9808f011a21ac34c88d511b222fc43888a327261a5c49a49398c06297a49ac60313d91a5e045808f0b4a163c34b8485129a171c4a5486b8c1a27c234bc69714bd20860fe8248903b25dc35d8a6a9037206c52f8a1707de15d451a481b8af615c450d83ef1419164e2c986bb0d72206a2c9c59314521af41be896e8d2f171c52a45938b261a5c40e86b506fa25ca40ec69710370df44b446978d6e1af4516459386fa164c35886bd14564e4430688d5117e12144a1459392d21abc4b893910c1a235445f8935090b086ca334291931a206c4dc8291090a264435e8938890b164c34b89a9103626e4148808f0112121443588cf272226d435889388b271a5c4d4881d103626e4047808912b6264425d89a3104221bc24383eb07de164c4ca495b8522206c4dc870d0d7a1abc4ad89b52722183446a828d117e18ba410c91712060a4440d89b90e161c34410881c9273256c16c8938904320842ff85490af6158c4de89990e761d8a410c5a50b8e170c4e189990e821de240ec81d13462674410899512f715bc30348db8b4a17fa410c08b011e4e0c45088d11042022c047938311422344437881b13720a44044808d090e12141f7870b135244bc35689b4903b2674045808f11b6228440e9383132920764ce808b011e236c45093a3138644644cc87550b1e16943c485910992206c4dc881d107213ec4c883f70a7a12ec259842f0a8a450c4d789bd0cee43fa46dc81b137221bc46893931043264435c86af13524e444da481d811e15242ba855d137a266439d93892231206e045808f01121aac35a86b3136a26444d4939111b221c4451848707d60fbc4c689951036268c40e899d0b2244642648999103f157427d481d8d5626d435989a927222364438808f01121ad44c88487131a0fbc4ca83eb11aa23fc26b84fb0a9215d42ae89bd2a7a26622c9c56f27950a46044808d0b2626e435b86ab0d66256c4da89a92722236c4108291043224e240dc08b011e0fac1f789950ade262427d45939272164c4de881b136a1ac435686af208e256c4d48991103e086433f88bf27ca18cc40e89ae9037206c4bd89ae9037206c46988e712721b0c9ef49898992135c2c8899c92f7206c46a88bf0b2626f449c959f12b61aec35e89a91322183433f862d103b0fbc4c691971329206e9c889a90d2f1aecacf895a8b2724e4045808f011a1a0c2c989890d2e1b0440d897b0e7a51ac47e881d1076411c4da86c50d861a644e189af0e421d4c3c5838506da2602823c089011a568234bc08f01120234acd87110d2e256c47389b5103a1ab4ace481b93121a0c045808f0112023482394dd13864ea44da86b10d5a1abc4ad89a913220864148881f103623fc45f889b0ec6520c317854907d60fbc38f8591132a4f2c4ce55a18d621ab44ad959d9352086414850478e6a1cdc4e183a50f15262646a88ff0d065674a35873d12f5164e49c86830116023c4c49047136a568446a88d911a623fc45188e728d648c4388871b0e6a1cec4e186c113321e242eb85a50b262672ad0d39113521aec1bc895aab3f0dcc4c0559d91aa234c47f88e724621c444e186c129bb0e94a6e50479272023c04686ab0d621ab417c895b1352089410c90470d3e413aacdc6bb0d6e1ac44d489b9136a4e4433f88d311ce1c42accc56b0a7d565e33a821927c9565615e824eab2700cc0108228a71f4e3c3b35371a6e208f2ac8c72f0cd5563e8e2807aab1b4c4c0c252dd895e0b1c35286fc8f2b4dc43ca41e590ee1c2c156885b098a13040f2847925ba0b92ac5c4b503c21e1c2f454c983ee53229f4c75509ba175c29e4adfa7d20dbc1ba8adeab1322042785587a1aa437c34790a0a00f1534265851a9f630dfc1c08bf89f5f3ebc7d89006ab0b1d1439d87411e65560eac18ec90d863b3aac1c6cb0d8a3b0aac0c75b0c2a1992abfc10705f955f63ae8537069d55ee75f868317192e0e1f78b82aaf319c433e8ec6a84b3afca128eb8a55300f495454db8252536a8a0c06f02064502abbc5f7098955d68e48152a6c3040c9b0557383fe089aab8c1db27a155be399927f2adb188401c556b9a5e0dc47074eff8e6e3bfc3bc5569879a11ec22f54d98d4a4f4a8b1c20522c54aa607792a8a4470764198812102ca488c0b8912309ba53643aa853c9503013431583f494ef29dc5408a8304362a4a540c21704322ab253bca771502087c53c5567a63a0bda732c6690cca0d1c3ac81649c9f393c725854d1cc9393e2a5854f1c9d1bee0ee83b28df31be407486faa7bb182c9f286cb27b9559615e824aaac70aac08091338e1a44caa56c29500b602c28ebc08b022a072c8eb4a438e72182ca5687649467290c519854f1461290e2a8854d148553be32794ee8f5b1eb43bc530f808a4c3aab0c0e30056007424595010821557e0f7837b03d555762cc819caab7151c2c15559a4822064a21555786324b92986c1af01e24c327d7c1af034e3ebaaaac479081d554e0e995518a26053aaa7d3c1081d)))) (q (q (ReplayFast.packedGroup 6 0x501ab20c1bf020605f2b1fc0e901ae0beab1ec023016958ee15d8276ac7304dc8e081eaac6f1b14a8f563588b62642b19c35b0ee558c625d8ea6aa8f551ca4d562f827e15dc281562d827e06fab15c5ad1ca558a60c39126ac4f506c91856258d9619dc38756238cd6199cb10c4b3086d587e1018222984f0df41bb8c26a0c316043b84fdf9fbe144c8304c6386fa318ab0ec517111a227ab0dc057016130ae1bb8c2aac330e3c9125617843e086c58f56158eb6584e3108732ac23087c10d8b289e0316d42d48f00963b087c58e4fb19f622ad2ae9c37f2ba5583e10c8b48ac1b44ac3b1560b842e2f02b04c2191679581e2bb84fcaadf1d6cab75605aace1c5aaefd15d2935507ea0f91b8abb3577c5fa55cfa37251dea3b88c295132a24ae795d895130ddc1bf8a8895270dfc549560386ee307ab00c8ad10bd31b61be8c6cabf757ec65c539b860623cc9cd55ff87de4efaafec219225930961be8c24abf70de45f755f9996e0de45f64c31abf20ddc1be8c30abf32fec1bc8cc4abef144c7d34ba9842e2ea2afac21b165557ce0119232abe30e0454d55ef8b5a1de2af6c381155957ae46288faabd31524a8552218c161ce491055e7846a4112af2c7391915578e2a88d1ea92b1374a4a55e186ee2ab2614c37d1851577e1bc8cbeabbb1d64217853cabb71d2c3c44a8986fa2a22aecca8306f22a7aaebc57b0ed557563c486c10d25572639c95c8aba70df454b54cf87ce533aae8c54d0aa23beaae7c37b2b9d30861bb837d18412a4e1be8a9298570df461555cf87022f8a555c377155557361bf8cb8ab972a8c1bd8cb0ab9319cc3b255c787de28fa53ec21b14f957161f79158ab8715ac29e55c18eb21992adfc3e1095611c2adec44900aa1142addc54d15f924ae1bf8371125556e63aa8732ab6f1d3433754ad81aa035ca564f538eb219ba561cf5306fe2b0aa76c67d19ad2b9e57394eca2df039c1d9515b8bf6456c3b14591a2de1642657d5b7195d4e1e39b9386ab6f0ddc1b88d949b4f0dc46d355b583b20ec2ad9cca106de32e2ad8c3711bc556be1bb95ad86e2367a6d4c3711b5136ae1b88daa9b3b0dc46ce55ab86e237e2ad4c303062d569e0af9598ab4b1d0c1c7877aab470dd455455a1910e230aacfc7530cdd52b613e803708ed4e3e39c938f291d4e2639b8551271252b247fc8ff122956762708038ab37154475855698aa23acaaa4c1d702420672573c37f06ee2b9aaa1c67d0e2153b655a837b198553ae47e8764a9b723f43b454d991a65356473870ea97f1cfc365877895cb183424245698e9e15a429e4ab195ca2ac2740c54f1d0152b62669492a8cf138439953b789c2058c9db543fa77e23f2a1bc5a92a6d50d61bf8ae2a85f16043b554278c1a4ad634092b4a81b009411453ff885e4fa29f5c21b0e394f7eac68182a7bb00a4070827ca7534ea41b883771b314ea664d836f19654e8e1b78caca727243c3b350078d8a19f477f4ad395a6401a9c1c887120a526a8d1c6c523454dde30688f291ff23fc918535991ae23529a8c6cb285d4d363238efea6970d541a44417882e18ba995c5511d7d4c3e39b912ca5ff23f43b1512f958244ba97ec375153d4bde0bf844702f54b2665d92a386f62ab2558cab106f632fa949c08702f54a462a58e28a4ab0814161827ca46f0dc46f94ab399520dd4559521581aa034c13e80330335476608d81429d3715442a58e9aa2d301a49515153a2a60dfc1b88acca2a732841ba8aaa958f0dc41bf8ac6954b2a941ba8c9a95a70dfc5694ac186ee0dfc1b88ac095cb0ddc1bf8ae4a2870b1c37f51418e6e1cf4649513199460dd4556512fa09e3dc287fc5510a963432827c37b06de2a72823c55119b1401e653837515613dc654f8375192932be657836f192d3d4e5508375192d2ce607b92fc94d703eca764a6781e24d4252fc1df2699296e0e4923694b307348ec4a5581f64bfa409c1cd1025294e07d9214949f03ecabb4a49895e5362521c67127b928fe3398a42946b03c49874a2d81f64a4a515c3cd29d528a608093ea944f01aca1b4a1b81ee07aa506c49b28690c9e07d832693f707849ff48f783a623da4fbc2b126ed27c62539358937b12cc9a549b984b6454a4d4c49d23ed1e8e07d87a2933b1cec8034999812245024cac0472a8526463628b38931b073ca6a4989894e50fa4c1c673284d25de07a92f692eb03d4995426f856209ba486c0ff1219242e07e890a9203127c48048f9856623e247ac03d11e925ce24b956892e3076caae496f820a52b24b5c0452a9125a61ad898292cf07749484961820e49524adc2cb281925361c791849297078496448f180d223c246fc0ef11bd24e60ed94da926b013ca5f48d986b6514a2c9c6a322d1121e161913085230a4424385930d6e0dc44fd48a3896a0b1c075486b90d63d4c12c904e90d7094c12a8f70903b12c4291937a903704fc2804699897617e234bc08f1492446452c44878522121c1b885930d6227da2c9c37106fa2582243c5930116023c044837d0d2e1a6435d886b11aa236447f887111464e4c24383eb103a24e41f7860314ce28d440d84fb0992135c2c88a529037152440d8a630cfa526a45fc56f0bfd20762c9869706fa1a6435d881d10d7023c0469391275229aa40ec5a50b260df434b86990d76022c047808911aa) (q (ReplayFast.packedGroup 6 0x170e2e186009bab0dc46ea576387f613642804fb5a13e3ed4824574f812e5d3abb0c77720c95d7eb8d94a4aebb0dc46cd4c93870e324ab31c7292cc55be60cc96f8aeb70aec13c54a589ba5292b26d6df2c995d560749754aeb30e141d751cb81ca472ababc37906de306abaac0d705ed25de0248976aea707fc13d575183b2448a9bec03326f95d3e1ed8038ae9b36d42a88daeae3b0df4b8e521786e6485a6fdcd1906e237eaba5c14f2e93003c45c5747821a053aba2c0f703d15d0e162827cae830dcc5f742718d1e09c2b7ed6fd1a494e8e1f3846e9b5736ac1bb93a2ae7b5cf41ae56c981a65b22b9fc34b2e7b05c41a9573b859a1c0a929c10f263e494c4fb5739896210e2b9bc51328795cd6270812aae6713940cc97332cca1682b99c59d0b3e11c40cc80dcae63065c2cf572f8eb65c6c399572d87163522a7dce050b5a37ca5b8c03f00f52d661b98b6e96af07148f74b4d96ae2dc41c38b8096972d645a58b4c94cb29947a894fb20795cae67983711bb55ca61a79727824a1ccab92c0d501a60ec2b91d71b0695519e3ae9466ae4330ec2a88c34ae370c3cb8d452d83be060a290c52d0a421ccab8fcc0906e22fa2b8ec371181d3dbe0ac817a94cb29947b7571b862200e25acc38f07262d62b8cc2cb0495448639b91208f5b1cdc3d655ad8e3613ba65cd5ad19713be62d68ef8ae2f0dc466d4a6584be094c7af49dd94ca29742d38a50930f261c1bb89dcae2b3ddc85b825921055c4e3ae84e106221ccab79d6f306de0ddc597571186e22dc2b79d6f316615c1e6df837119b13a3676997071d195c3e0ad817cab6356c467e51938eba464ab86c15f06915c2e398834aa7734ee42c14d4f87160e3c6a757099c6e389c2a88e2cae0f154475b4f6fa0de53ec7b74da9862649fa661ccc306ee0dbc6554cc39b52330a6d5cdab198920de41b8914ae0b047408f8732ae07369c34196f2ae035bc4837825d1edd0a363a8828cac570ddcb158d9e927b0dc449e56ff86e227ca4f5c9eb0b5a2792504c3771411261e4bf836f130d5bf61b88e04902707dc40956fb814a06f2b7cc4e50b3d3c2639c8f08adef0dc471056f586e22dbab79c37116b15bc612d82651ebd5bbe63d839319295bb6325879cac6358c473848ff91fe547ab75c01d005601bc03a8415089d5ba63629160adcf0aec17d56e589621142b71d17f1a1d5b86743854d1d2d5b7e3ac866692cb0df44b252a9851e4aa2b6ec70b0f415b6e06a80d307655b661ec843aadaf183434956d58d0219f45c94bb589962ed2872c73d283d30b68728c2c9ca713342658e52ada71b14a0d949aada30fbc73e56cf8b9a52aaa6ac8bd29a95b361be8ceead9716943014b27968a0df459356c981ae17b2b63c3ef1ce15b162e8878e9dcb153c77256c385da0f1ab60c70d241155b630f956c9c9f393c72a56bf8e7a57f25e4c681179158de33e88ff2c6d0a0e3628282ad670864b5955fd8c1a57f29c9c73727255506aa0862ead7b0aac08091b0a70f48949c3891498a3153c2a88c50a90b521447d538b8a9e4e2ab5dc3eb2c5d2cae5a4837d165557f634095fcad730df467f56b7885e1122b5ad235097d0a0e33e8282aa832304aa042878bbe1e22141c28311ce22f4469946d050e5a7a895d12b0ed155661539558ad671a04b58539b8e7a4e6ab58c763225744aca3656af85da0f12b56c3ef1cf55aae2a4888724854b0e96188baa8fb51f447256a9819a225c2dd5609843e5822b53c37d1a4d57ee2ba8cce815b02b40df4c27984e57ea58ec21b16390c36269830d11e5583e2af93ac98e331c41be8d30abeb481ca364bfb97f60df4b074bfbabea2fea20bc60b11e50a361ac876c850718343888283051a105cb4f50e586ee4392616cc2d19815a961bb8d3098b716a462d56a3827e15e427e562b8b5258aab50c37d18815a7e3068694985b0df4616569d8cfe2dcab4dc60f0e8e1b0cb4cc2350ca55a5e0b481baad2b0ff4b175693895a1792a59d4b30d254b3e03a92cead2300dc27355d986fa30d28bdccd106ee38ba241c45b090530a68bd8c29197530966128cb6985730acaec517b86f245ea60fcc1f06fa32c2b47c3e5087d5a361f792432b4218cab45c3ef2b9d5a262a08543096217a2b43c2cb29ad5a162c0950aad07035c2f55121a2421d9a9c5c73b27155a0636085a52bb559fe25a85e4acfb19dc365964eacf712b4239567985b21c42b3bc4df0e6559d63629626ace746fc42c56718976310ab37c35b28b959b62c09632acd712ec71a55a58d8a5692b34c4070c75599e36287430ef159962568470acc71374b1156558c2a5952b30c6c10f11597e0c381baacbb0b2c124565b885e1142b2cc1f50f322054920563b83fe58eab2bc6150c75595621795c0a32b1cf48ca9242a2bb45743b35653899a449ab28c4bb0d8a1c3a9c4c023006e103a74dc45b271130866108e9aac9f0b64b1350478d8a0eba74dcbe906f232ca742cccf208e3322740ce851d363a047454e859d0a3ad42a68e90ac9b10dc334564b8af2542ab24c4bb198d591e25684af2bb5320e39e873b190559165f58379196934066808d1b0b4e343a680c5ad0b523402b21cb3106f22c3a872cbf706f23302871c2bb020a0bea817c0d70bc940ae81590e50bee40ba815c5f30be240aa816d02d21c617d48735407811e) (ReplayFast.packedGroup 6 0x106c48d80650a3205244d38a0b1325269e27a8997003626842a7891f0ea626b44ec80e301be01cc2bb90950bca4f2c1f589a69417153c47e88fb120a220445b91590bf6010c07b807b0f5e1e4c18586110f3927663ab89790ea626b44b6c235126d247e00d89a109ea265c2a780e301be17ac4e085ad123e01cc03a908f00e23ffc9c990cd063a0d544bc491f934213d44cb89c10b5a038c06f85eb0036153c0398071123e42547f489970a1e153c3b0898b132e27042d685771416264a48fc7350efa26b43ad89790bd2132c287891f132524c636087ac923f01c4800857713151df6327934c8bd34e4c18e94852a79112e038831d1fe1006e27a89a1003626ec4cb8a030e9616b44e0401b89ea26842f4896d149a29843be8a7500361e043c2891f0ea629b4511875713b20c0c51d84cb0e6a01d4039806f078624c484c8649089651e2498c73501c20344039801d02ee3d8c0988931078a06fc568829f26a53d8e26593e310fe3f54324879c94eb13d42f4896d0efa1d5c4ec875314da29345308a3b076e01d403980712a5242347f2814b148241e2525c07100de290e096817a948301d403780731ec605dc7e8901f026204cc510c0f703d220d6908807a803717a44b684f5149a006c3be875713b21d4c5368a3b0e6a01cc0388513123e20d44aac63f1fd520d618184cb11e620d4192491f8ea629b43ab952913b1006e2f4896d0efa1d5c4ec875314da13d45268a3b0996298439a89a100e6006c44585190a2e247c84a831d0c9e439c3c19110923f13d42f4896d149a29844d0877d0eae276451d84cb0e6a1d4c536801b111614640a5851711660c0c2fc85fb01fe247c43f89552dda1cd40398fd302ee1e741e186490f0642724aac3b700e601bc098813303d21fe44aa87b3046a01ec7b4491f81fe132c1db807300de13bc9f1813103d21fe44aa87b3046a04be92f8f6880370c0c265891f076e01d4039807100de019444093e3026204cc0978955046a423c7b48fe9204a106c0a588f301ee07a4308801a8efb13d42f4896d149a28ec26589a114c2038c06f85eb14ea247451084cb00ea01cc038806f212a400487d877d122622042778a2308970fac225477d8e6a1df43bc831d0c9e27643ad8a6c9443160c505c07500de277c48988812f4213ba4efc73500ea01cc038877d0ef20e14360866926961d7a4b6c4f5134225b450149dd934227742d685a9148125b63a5966d13dd17a627a8729134201d4039807113be280c3a587510e9a540c2f489ef293e15d44b685ad141629bc4ab82352f4e3f9a4b6c72901c600ac5288a47128e54242d48a410b3a4f2c238840329fe1ac45228a4b12da290a505c07500e616b4289850914de255c11a908c93df28442d68a248cdb04fc33649df944625962bb97b0923b29d42d68a4c8bd3273c2d689da89eb1d3c27a89bb0e9e27f227ac4f50eaa1d644ef96ff09ea1d643aa89df0e5217a42b084fa8bd31d542f4875d138e26843ac89ef12ca282c512891d076e038c070807300de019413f94130e02288433b86cb09760ebcb1388ff21263e0c1cb839504b203e42d891b0a82700ac00e951c93df0fac2048a3f143117a63aa80e301be1574a0985e927960fac2018a3f06e227ba4efc0e301be26b42b094130bd24f2c1f5898b134f100c51f89a689eb1d543ae874f1342277ca0985a509ea25e44dd89c1132615449c9839312fd13d63aa89df282616943ac875d13425ecc27a8a6f13ae28e42a89393072627ca27ac75d0a0a0edc39a807500e201bc013801d02fa04b40a181a5207e15443b397af11fa220427a83eb0896545a914c55124515ece4ef874f2f655ed635996eaaf67288cbd8c07500de1142bd7c07300e201bc7f38f67204603dc0e281e90ff21ecc8f8807b000a053a4efc9df0ad6262a4efc3710ad6277abd6c7a729115066a0c8764af5701cc038872f0e4e0d3abd4c07500e601c47f783490c9e5d629fcd3f900f15e9e2838fe48f531ea43b153bd8a26505a8c4d189277a23f2bd2c75b2ee21cbc1a956258d961ce4a47860f0d2a5894b1384a10ca607dcbd1564f8d06593abd1c1012ab15e861f5844c94c314145198a3b0a962982bcfc1e107695e76163979b841a09f2827c6612e31290e39f8a42945b12645164a29855a28a24fbc1cd13ed26660f08998932b0ddc82740f381e62652bc4c75106b25e220f2c82703c9492615c9248a3e701ac8f9479f80d21e7aa95c0692a5547ee32791fb29dd5e660e29746a82f28b48a488ed002e0014a0b543d811650f2bcbc053230d5e5621797938ad61142bc8c2ef05d203aabc7c61f086d5e3645e8632af171d4c37b878aaf1315fc3b7578780be103abc2c5d30c051bae37486eaaf070f0cacdc3a9074e03aaa4dc5c70c053a1eacd8e86921f243ca4d57818b5246127a9c4b71ea6178abbfc05b00be06e2bbec0d501ae1bfabbdc0e501ce1bfabbcc093012e1682bb0c163069d494eb8d9466a0971ca4395812aa013040c05a4fcba0123f2c82d9761209641940e79252aeef1fac3d857758cbe1ccabb9c1e107615dc63ad866aaec3416cbb09068adfb135c26d91229e03191c5c74ef99e023be4b7e576f9b665db61b88cccacef0dbc1c78c78ab0b1d74b3b4f09ab0a3c22bb5c36f17c15da6713854d1c515d9e82c8fc105124282bb2c08702f9))) (q (ReplayFast.packedGroup 6 0x106c0fc8a250aee1f0a20dc5491342038c06f85eb0fc254f447d8eeb00ea01cc03885ad244a1eb48669081070a1b043be83490cd2275a0fcc0730b5a07e49124325864a280c1ebc9fd13750c960c589a1123a16044f7418b831601c4037817c8317062c3f089c0831704b407180df0bd626840398071004e0074014818b0286069409985ad1e7e280c5309095200240d407b832512be0ad44719339217e4194111827f053623d47e143258b5a4e4c4418a3a8317062c233899683f3112c840418b83f2277407180df0bd6062c1928a030cd90c960c5837f0e8226842a78073212a01c4800807521f6143c2f4818b01be009c09f819d2022072c08a91e10fbe1fac99d418b940626844dd854f031604fc491418b9336037c01381a5033a40440c5897e83f3038c06f85eb09ae167c06f802722fa066a099c907132d006e00d8986805704342688518803716ac24580e309ea037c1eb85eb064a106c4d0801b0ec20edc39a802b0ca61d7c3b388fb1dd6277c3b38905116e23ec44488fd113a22040328a51147a29744ab93e3099648a488c92450bf204cc9cd85190a2e03fc0e283d3093e061c32581f90462475a329c02b0e6a1d6c1aa8653070a4e4c5288a3d14de27fc26587c3060a21fc443872511122414a22863f0ec51d7e4ed89cb128e273a015c0e301be17ac39480d100ea01cc038806f00ca00ac013801d125e1d7c2bb8839212a40047c290fb22fa11bc059819d22023f0c808808f07a6127c01e80ef039601ec3d788570fba22e420f823723c11d7e07180df0bd626843b0873500e601c40378a250ece1eb49c98a1311fa23ec48282b9070a133c9c5889d111222dc3298ff52232146428b85f90ebe271c31e831d0f463da2497ca51125e15dc508492f80ea01cc84a90fb0efa291c3ad89cf12be4e4a2d5c41b09ea006c4d0854f0e521524519917d125d122e20d89a1003613d42d585490a9e122a2d5c3d7083625244998a250aee4f0409f85aa926713d41eb832500361d84499875f0f5a01cc03a86c10cd1257e0398071212a0c7480049558d4a11c2499c9491266037c038806f004e0d540cd813f02f5252627a83d7064a106c4d0801b00e201bc3f0894906aa194c1c2817b06e204b44f2888313c525264a489cb27260e4c4f14949928e273c9c9839313c9251e3b0875f0c7a0edc39a87670fc7132c47e88fb120a22047758889116e4f8c8ac91912a3e145c2fc85fb02620f2c0e384a701fe07a43f1841e926713d407180df07ae17ac394859e8ca701cc038934a87af268400d841b09ea0f5c19287350ece241445b83710ca61af435b89e10d3227e2494c37106fe24a248fc07500de3dfc3278f888ca70df44af464b80e601bc7b4900d00f6069c92643d78ea626842a78933148d0c9620d89a1003613d4192864b07ae1d4cb7f87350eae153c3b388fd0a26074c2d28653123e40fc39480df00e201bc013859d0b3e066c09f817d0a0215dcab0491f86e2247a496c13f2c0d194e440854f27c6194c1b889c48ca70edc03a8073149624f411a8a4121190f5e3ab87530e6a291c4e7830312661d9c47e890311f622044658833125a0f5c5184117822e043427843d7939e291c0e985a5128e542433d8321070a1e3c36086550ca6129438f83d709e210748a59746925b2844496962f125d24ce508807500de1524519844f125b28441f58403147e291248fc9e50b4e279a483c37113c9192e20d84f5120e192c5284907934216b43f0841a8b570dfc49943258836268419285ab0b5a1f861b889fe8f872684038806f147a290c9f145ab89ea006c20d83250b56273c3ad8a4714a20d5403a807300e23fbc7f186472f51192e1b889ea8b57294418185ab120e0e4c4f545ab93ba1524245ca332782119e09f892e864b106c00d84f50e6a1d4c3ab8467139e291c18189472a1219ec496832488cf1d5c3a987750b4a106c4d0801b0e6a153c2d785a70b56122c4eb8a57060654f448388fb10660c94325850d08cd192e1db82b51112146c3ce83d7083e217442183710735122e4d0801b0a9e106c39a848b0ece23ec41988890a361f0c18183250c964e6a3e1c7350a9e1d9c47d88890a361f0c3f087352dd91f86039807112aa1e723e1c757060a2712245c9a10b56169c2d785a50a1a119c03a807100e63f943ab89d1046a2522233c07500e201bc79e80731fca1d4c39480e301c2037c032802b004e16742cf94ff0336069423386fd08e24f7423c848b091e53f47f690a71ff23ff47d68fdd008603ec3f0446780ea01c40378f3d00e63f94068801d00521a2c233869f0d621ab47f680b504563ff47d68fdd01f600f414487c2883713d44cb89a10836247c00d85a50a9e1cd43b3890311f6232c419896d13b21d5c4bc8753135a1cd4192831f0e420e143c786c1134e194a4b6c7350ea626b43ab89790b4a144c4b6854f0ece23ec41989031196282c1c2897f14470c241904a0b8f1e1b0432a89a78cf624da20dc91f0036268427a89970a9e1cd403a807313b2106c846898b2a7a15dc47d89931112132c28b441b934213d400d891f13b21d5c4bc8753135a265c2a7873500e601bc3b388fb106622244d3851908363da43c087851eda3d84324831b0f39269e391850f0649106e39a801b134213d44cb854f123e1d4c4d6875712f2262c3b388fb1112) (q (ReplayFast.packedGroup 6 0x52cc2c552e985621e7a961c72b0e5e199281dc25d04ca098c81d52b18e565642950cf910c563e7294ec1a903d5498e27c8412a4b347f420f50098ea6187480452538d8a593a91bc037006a0c4a916c13b02b215840c051bd8ea6584a8d7d60d2371462609f8aaea2bf175c969511187de46e287dd0fb19f9158e2b19344a20304340e9814ea1f70fbc676442b8856150a11ec1f304aa08f2873cb3d1a3a08645f74c65ac2e582c63244898912525c31950cd81ee01ea85fd7910789429e95084f4a13b46f4316509990ae212a84ac0f509ea11f49ba508f81f6497a846c5df267d41ce2e594b6928b251478a4e17a46e343269bcd3706e2385a0fcc04b03f127ce08089f2a0cb1d6c1a95053abea4f3a81ac7472d3140ce2919146a05b0b24a6b502b87ce165423b5025ae0a00e280fd3bf25fd4046399866f1fff46647ff500d8c1a116c8dc8f851176169446795d4a0131bb4332500180464baa7ffc2c9067609227fec03704913fe6117922c9feb1bb4a6e4ff1a4a600e27f7c7550bc21e323d5c3930e7a19ec51187ab24613fb63a986ed0ccd3fa6b8d956e944708d45114fe58d76511a7bacfe51eea3d6a7f2cfe504b209548294fe5a08a097c8394f3d80ce01a40368f3c9fbb17d40f64fd980ce03e415380cc947328c412f8a389fab13547e9c75d02be150a7e8c73b0b4e457a7e4c10d038a58e27e3c3cd08c253a41fa4fc3809e40227d6cc1117c2086c5894f8989aa4e927c2c4cd0c1a0fbc316845b25853e0e02f84fa9eff133ca324f6d8e7a51aa7b1c4b514ad047e08d811f0b3d207e26a881e8e7f19c4365873f22c13d8615a823e9cd31ca4b854d659cd2368c1c98d649e7f03bc03c4f2b838e03fc3e84f278df21bf425a878c9b530b1c13e4d819b02416485b8253210536066c0826104ae41ba6c0d04d04b640f2697d59b0f192f6637f93030e0129d67d28fc703523f22536ca7514da2f445ed867117b1312e5e88b47043e2ca2624c217043234ba5e7d4190e2529d653a8c49179e19dc5e54c019896322410b8c009897086c10c8bde989319cc33e8bd694eb19ec34086831e4929be029961e94db29b479586791e4d29b633a867f1e6128c60208a3094c309940404a5d808201ea52bc2cd0dfd2946127824b066e4662526c0310821292e08a814e948f04540c84a45841a09d2521c4ad0b325382520c4ad29c128f60e28a20947708348b24a39a4c60b8251bc2ab239928c612f8078944b1fec0f74a1d8a16154a50cc3d3093e107a509c03d00f520d641a81ee942304940b249ef804227ba505c03500421abc356841094132fdc501c371182d27fe414890a93fb0d0419a83be93f315cc30349f3855a46bc51449ef806a10421a8cf9b1f163e347c983511f2927ae01b80351b51279e0e2929d0299279604682a7050246c24f1c2a705cd278642a87c48453014c11486bb0445277e07f92f293bb40ac81649db840a0b0c12449d989560f8421f49d7a702107c4e8c013003246d24abc9570b42167c31d89cf87b659924e3c4a9093a17e24e2c4a90db916c636785b10ef12706165824e9377057c0c149ad8b4e17ea4d3c8fb2a79266e371866484570184958822a9317262c58b4997892e13024c5c98b189a1a043418c490d66312a4c5cbe713160d6cb01498b8ee6160461949798a9e4e1a4b6c61f086619aa4afc4cb0a9a4e0c27849578e5a167c2d083e92cc92526256846e914f16ec0c887eb114d251e38793430c5925166fe83931b0124fe362941f2dae11ec38749338c3a199a498c1d509364d9a497c49b03aa5af2236c46d0b39247e0ea8395123524761aa83be8ca31b1439b860f24620ebc47f964f11fa240c0ea88d311961e9c34a865100da0d7cb1241fb86ce07ec92c92409237040424d91b091c71b14bac88e2920f52241e348e3878a0b3cb134883a9b21a4a41cc0612e9d1f8e2eb935e8fc315348c447c38c9e191486747a5917a2204319831509e51df63a187a523091d7e0db819c8e4b019c8f2466d807e043c0d380f703225ddc03d465388f62a02325c1d30a125d1a2f4c4a5262916ae24c850b262913d624f83d30839134608781c30321122e2f981c91435112e09089708837072c0a7432583a64ba20fcc3cb031713b41f9412f86aa53da071c0f900f101964d080e301be17ac0c58325026607e44e085492a7a23ec77592250b5a1eb415c898b1236241445b888911fa220439d807300de01942bb899309964f8c8ac92290bf2146428b802b038a03fc24c885b0f3e1ecc2f4812e83f3112c00d818b064a04cc0fc89a1091613442a4953d11f63bac3b0807500e616b491287ad070a1b0420d83b707165cf4397866f13e5122e225818b064a04cc0fc854901c6037c2f589a102ee13d42d68931091513d60fc84d193b60d54504448b80e601c403785ad0f5a13447f490251ed2122c7e944d180ea01c4327891f20663ffc7ec848b81ee23c401f958e88cf1ed403d444b8036062c19281330a922684a9e88fb1dd61cec07180df0bd601d403883030fc216b491296190f5a1b0420d844b063a193c7ff444b80ea01cc038908f1fd21924287879c883716b439d854900ea01cc3f1841b127e287433786150c124ad450c441b80ea01cc2bb8945147219bc30a8609256a28da0fcc549134254f447d8eeb11fa220407180df0bd6) (ReplayFast.packedGroup 6 0x4f647d080351f4a50c40d287c6af8319147d4574b90ee21cc8f8974aaf7f01bc08380ea889706fc22557bd838e0aac45c57b9811a0ac442d5723ae465ee4bdbc1711f315c8e7d1816d02be01c424c8497093a3e7c7d08fab012e0f844ec91472f6e1d6c33080832e455ee679d8185066a3e4cbdc97bb84ba3ea2bdccf3b02be0c6405f8495030a0ce419683311f363e8c24c8f9f01025a3c3d7863d23ba3d82bdbc495012e126424d849d1f3e3e9c7d583e1086e021498d57b384aa3e6419a8f92a7ef49fc9fb57af9f320cd47c557a9820221dc4cb870d1f515e9e0e2816f1f155e86afa8f8aaeef05bc7d257018c8e3ea2a59c0412e59364e10281fd05463e8c24c806d04fe3e3c07f8801037e364c9cbc3bd1f314c760b28f8a9b2708147ca808d03e200cc7cd97010562066c3e494b31f192f4e011820503fa0a8c0838087057a3e541038209006e5cf47d28fa31f3205b47c78f8b0bee01a40e2931d1f1e03fc7d483b72cda07bc3fa83bd1f1e03fc0468f9b05624e5c536866111722f0624e8faa900308140fe82a3020e0af498e438f805e07f47c88b1f040a008c0438fa90412110c31d92a12eb24a347ce804d006e081cb9e81f11b2609fc11088010ff607047d18fa5006e3e3c07f85f7178207bc30285cf0ba6078421f8bd31f3609141c74d9383fa008c7c88b1f010e3ea410484430c764a847d18037040e5cf47d28b211f1e17dc3038d92aeb33e547c88f9705460a04bac4b1f804600dc10482072e7a08147ca821101ae041c7cb82a305022c7c2218fa90c764a84bacc26116412c7e1028f9505023e947d18f8f0bee00dc21b95290c0a3ea41308b1eae7b111428f843701ae021aafbd31b2bed5cb607d8078ae2b040438684c4ae170a0412982e2ae03071c7c756ff866a3e62af9d5f3010d5bb6256902aad7b0cbc7cc5699a3c23e32b1cc3d3079a3e7c7ce962788864ceab12c06b0fa246d4434801908c954e60469538ac3f3e549728f8cac2f096c7d456139f4a58360bc8f98ac1703f40e489b8ac1312647d15287a50e3e548fc880d108e1b64345868f1f424c1e2cc9154a50f12c40f0806f058a501449c8f8f038a3e2c29b935d27c20d14ac88a44817702ec322825b23f2203442393070d1e4a1c7d05307a60e581e24e8fa293731c24322825b0552581c04680111f2a26e411d82c504fe203413c88470d161b62b03c2a900d646d490481f103ee09fc8b28f94a74b19144b193a4a50f03247d182e51f3e4a1c1f084ab0e12151423b84790d1613049839563915a21ea943d2872a9b3e349b1c1c31f1d4a1e2cc8fa724fb07247c74963800600444b15223811e125c03e51f781023cea816c165298a048c9a44a29a50e3e2a4f8c2e51f51217ea278f9485cb0ab43858101093201b481691f71452096c1308f991f263e448f18f8f1f36071c17293f30792004c1e987d12ac649f47d088470bea11e44f88fa70d165992172d02d23ee28a41308f911f323e3c12d8f9323c63e6c0e3870b02020ab4172827f093201b442f91fd115a216c4f8808d0d16458c7ca51f7a3ee096c1308f991f263e448f18f8f07723e6a8fbd02d055a1c2c080954ca05b190c156870b020212644138823105647f4431887d27e6108c4f886db23ee13141e483d30b5a1a2c23c8fa12cca3e9a47ccf8f0382070c0e481c71f1a3e9c7cd93e10a6214e447c902d1f2523e69f0853724463e547cf816d1e76141447c8fab059a47ee3c383b491f323e44c4800926c523e6253864f03ee023415b807100d647ec20f825904aa217c8fe88611f2e3e448dd87b911f20c64b01885b26ca01ec7c78f9d0076070c0e481c71f1a3e9c7cd809302424f8429c8531077a080c4fd927f0071580e07b8f8eabeb05b47cc55d58e0e3e8aac8c0a5037d4f4627e917d27a155de35a9498aadf39842a88e4c9c33300c1b983791929364eb048bc09acb359470c83871b2555866c88e67070e38426b1c38f1ac60e4c6d0438f871e0e2c6a945299aca0e3c1c58d548a3f14a428f8732aa5314bc29a919898ef31dc635855118b1547e1b88c06aa3b14ec39953b5ae364ed2a8bc4cf25d5300e1bb837d06e2300a7edd5171fb611fc7d15517890211ec7d055099fde1c0aa81c36904e5497607d925d132d53fe23d8fc6a9fb0f2c9f954f78966413c3308037087d53a60e2850b02a5536624c9576a96f009421c52e9811a4ba2a59d20104dd527e0e28152a92f47743d79266a913018420a548580ae050aa22c47b132e1a3ca0cc87510ca1182a09c05f0285265e23d89969cff1ddc73f53dd96820dc45b453a5856e097403e533d839645243f787fb029e4cf40c8539b81f613149c5d26b00f54e1e91a84c09b531a946d453838952479a499c6df12654dd68f7952b26cf005c20e53539ea2416484182551eed3d469a9825d04ae3d429a9d03d04c63d7a9a6c57f0ed54d2eb8097148ef313bc775871b0ef140ee0bc8f4c9eeb404c12e8f449ebb098c12b8f469e9f049c0cd4f4d9eea3d7481d8f4d1eea3d7481d8f4ea67f0e3cb964e5b9bea35fc1c38e5a9ebb3dd4130826304ae3d727a6c25b1e9949c608a87bf0f761f048f887e90ff64784938818ea6770154043456d8afe15b42f1499b8e5a1ca44cd5303897617f2278c4cb0a9a13c27d7c4032cad29d67d78a74a5e7100c40f52eb88b6))))) (q (q (q (ReplayFast.packedGroup 6 0x211445692490c7a1e3ca24895923ce3e421cec0f7077209948d9839cabef03943309440a70703dc28984a5282e3e8a998d2d103823cec04593831f3e190c253879b2662098c0fe8f90a70705140c381e301164b4407386c11e764e0c01b820903fa0814a948f91087e098c33191e72332128cafb8fa0a7074b4479d96072663045404581c101ca1f2a968c0e51e7602f415982b9055a3e547cd8f97040a07740ec8f8b1f1a50ac7c8804104c649a4911c319049102ee03a892501d6501416482bf1f2a3e4c7cb808d03ee4b4407c80bb29e916ce15b825d092a12c425586db1f4e3e8c7d080fb244616cc262532f848a19843318fab028e3ea48cc8f3b265e3e2c0ee94c4a65f07f47c8804104c608147ca82b3011a0b24017802917a603ac24a84b11f4e3e8c0e98e6581f61c925e9c1e11f1e4e0c7d34147840a07f410382c90c4200dc0178023010e051c7cf973d085a110c7d493310c764a840bf8bd3265e5d620a3c2051f2a3eac159808d048a07f41648621006618f420c84a7028e108cbfa8f8b03ba3992bfacf8f038a54acbf9c0ff1f45051e01985051e023e2c0a3851303c23e9aafbc595282a40aa0a3cf911f16142c7d285131f4e07c4017802901d612b47d18fa1028e1e8eb068f3a828f0f4c036804125021e8c42c81470f2d147e1028f9503fa3e4401780290a3e198419395f71f3d147e1028f9503fa3e442828037005e00a4bf58f9f0a263e9c98d851f02115fc61028f9503fa3e442828037005e00a41598fab25d24c6c7d385131f3e1984bf5c4b3087d4ba61598fab054e3e5c193851e9e0307740b2414b863201dc036849901f64ba43d787b310ae47740a58f011f164dc47c9832f289e3e6cbf58f94a6e3097432393709e0301dc97487af10ae052c20c833502e23e4c228825d1e014ba607d8a61010229747cb825d1f223e4c0fe91a7066a4ba47c5414b89323cec07d863d26ca3e74036841911c24a0421183c90026002400b8fa10a0a01ec3d787b90fba1fa48ee887d2fe65fd47c585132fe23e9c0a584ad11725fe426084c508f217bcb328a41201216142cc85eb1f1a07840ca83911f355fe638687071f2e3eacbe88f9b269e0ac47c997f793b63e52bfacf3b01f618f4470800900f61ee443e92811f420f2424c842302e23e947c793170a0e536423c8fa70e0e599434d8faaafe70c64bf88f8b066a0cc47c98f9b04ba3d82bf8c14d2fdf07147c757ed895a3e9a974c0fb057a2494039849906320cbc19b832b04963e6c31e81d126ca3e749748f9114ba1ebc42b87dd11c2005c0a652e983a24fdc030822302160a4c9748f94afd70744bdc57e9857a3e6408383552acd5f9e24b83cd08c15f963868996a6034c040a957e3879a194a968c9250c8e19147cf92d11f555f8631e97dfafb23e8abeec7091f515f6e1dc81eeafb30b0c7ca808d057a3e5c1658fab00d20a9407480e50202127438587d10f92211c3f586d90db61a3c3ba87771f423e9c2f685850b323e349fe97d786d20652beac1d100d20c74977885b241e484c00a8240a5df003c00892eeafa7581c7d557b3838a071cbd3cf8b26730d047cd4327811a19847cf806d1f5203b406b80d301aa033c1938f3b2f7e3e8c7c78f9709321c34153828104c24824171882b10fa5e9ca6c8fa4864f3ea4076804104c601e419387aea5131c347d143279f460c9c24c849d1f3e19847d543279f1e3e8c07680d701a61f7442b80410c7a02349448f9f064e2384b968505002e1ed43fd9339018e0ac41598f9b1f56196432f97271f16144c0a68fa706321e1c4a585eb076e1f32b93c34102ca048cb93533980ce479c45c8f8b0386071c7c68f9b06824f82944cf8f1f4603b406b804100ce02343308fab0566479c45c972d1f160724be5863d04221ebc3db87b923ba22ac43e92891f2619847d58fa904c61c1c3428a4f25424dec7d2528983ea0abc12a823aa05b041c79d80411f4603b406980cb092e126424d849d1f423e7c7d38fab0a6e2764816866106325ecc7c982392387470c03c451f820e3cec7c78fa301da035499c8f930a3e5f4c125451f81da041c79d8fa31f1e4ce47c980d525123e7c28f824aa5133e3c0838f3b038a02340338fa301da035c06994170a2629742828fa70f5e1ee43d988b910fa5ee41598f9b1f564be43c38705251217aa28fc0ed020e3cec7d18f8f26723e4c1038209006e071403380d7087e147c28295291f4a29747d385f70f5e1ed43d987dd114a1fecbdc81530b7e54d47cd83190eea0edcb6d57d3892e126424d8fa11f3e3e9ca9489d8a67302340e282af04aa4ce48f395250632126c24e8f991f363e9c7d597d1877a252a98ec5050a264c72be7c2cf2f9b021408457cb8a6e3e9a936c49b24d95f265308fa8af8f07843c386a50b4217b2be2c20d0d6209f2a56c6b1090d1f1e49c807503c212c4a0280ed058a1f1c7cb810728563cec7c894ad1f264ce418c97c3a64a3e62a56c9db289e1d6c19d865b0e6545ce7cc91e31f211f1e49c84b103c250143e38fa1228e1664a56853522461a9c8b947c7af8624e425881e1280a03b41628069011e125c3e888690f8e3e9440e85231f3a507421b83cd08c200dc90ac68b04f91f1e0768069092e023c06687fb012a17dc3e381ef034a0edca18921525ca008401a861d2e5d5f0e03493c72e72) (ReplayFast.packedGroup 6 0x3e7c7d180231f26039c21c843d278e0f641f185051f42124c047941d02ba3e2c8f98f9b03b207847c685a31f4e1624738407f8c7a037c7cf80e700fe106c21c83d9238a3e7203fc0231f260ad411b82331f36289c03f441b8c7a008c7c98b7d1f4a3ea412e841b000620028e2c0231f2601ac0e0804324be20043d782350fba22e4045800f1f1a05340eb8f8a96fb037c7cf80231f26070407380e508823ea47ce825d16fa010c7d5872522370234047808b1f2a3e847c689d90d4a0764a84498980f6002420f40df80463e4c06f8f8b03ba3e6c15a8fa31f1e03fc4c48f3b0932446cbdd8794a237008cb808f929313037c7c5898902de3e8c06f8f8b1f1e077c7d385f51f4a1814283815d1d2126267d1849901be3e2c0eb8f8d011607040118f9300d63e3c07f81dd1f360ad4066889710b647f40ef8fa701ce03949368705238a3e942838a0d084626243ba863d0e023eaa06fcfa30932008c7c981c11f1e03fc06f85131f4e07840ed8f9b1f1a4ff415a831d223547162238fa925ae3e7206fcfa31f1e126407f94171e76584c7c78fa3038203fc2fb80df0a3f47c43fc89df06f607ba06fc0231f2653a406f851ea24b57d479d4a27a38a02021cec2af0739106e0118f9304ba25647d380810f5e1ecc3ee8a271f3607740ec8f8b1f1a14249fe841a9003008c7c9806b038247940458f8d03ae07644004b7d84ba0adc9d2495980463e4c0e081df03c23e2ca928f9a900328a47cd451f863a3e6a104cfa10d4a09f20b0c0fd1f1d037e0e081dd03b207847c593fd2aa23e9a03fc1dd03b25a647c5402380fe037c79d96ff0045037e06f807f1f1e03dc03381df1f4e07747cd8209038201e43d9816113b63e54bdc81e789363e8a0b0d6ff00fd037e03f80e501be036402080431f223e740fe824b04921d6c19f816127ed01fe0f3807e85ef5af47cd407f9f1601fc7c741e7ac1a079a0a3c49b0e4901fe79d820901ee051c7d5807f03fa3e4402080790f5e1f744ac81c103b2147c9fe814e828f3cec07b82090382581c0a382f700060014020879f1f220ab4159839d9f2e50ac7ca42f78412051c07b81c105ee01e4007944a85ef019c10481c101ee051c93491e51f1a0ae40ec8f9a83cf008c7c7820901ce05fc19783551f36079c1c7807f1f563ea4bf48f970e120ee438b8b7c83cf05fc7d28f8b00460c647c782091f3e142ca7487df0fca1fac42281e71f4e14fc1ce41e780460cdc19783191f1e082407281db27fa079c102944f04fa01fca7341e783b63e347cd8f9506d24b0498f8b6103ce173c5b240239f1e08244ed8f95004607840ed8f9b1f1a06e41b481ab14f5008e10489db01ca0924069802301ce0e3c7cf82f71f16021c7cc81791f4a142c7c78fa72b320e762f98605176d0bde7ca81dd03ae077c0ae816f1f363e347d38fa506d2141c5b0420984123e2cafa839c8413082417b839c8413276c7ca808d01ca09241038209006e008c127806901a60e747c788010cc25cf49978fa91f563e947d18f9b0566127438380ff0bee4ca4795480181ca0e747c789db1f2a0234127863d03823e7c7cc81791f4a142c7d180ff0932108c9ba885d056245247cd814f03b24ff217bc2f7048a3ea4bf48f9704c208a47c842f781a60394a20824b049e3e447d482611f323e5c1aa880105ed0e761ce8fa888430bec7cb439d9e7603941318f911f32208419a832f073901fe8278f9f00fe44921cecf8b073a3e3a03fcfa901ca09240ad8f8b00fe144c7d381e11f1e58341ce407f81ca09240ad8f8b0632092c31e81c102a61f9c8a488610f6a583479d807f00121082892c0e50496413c7cf8249063218f40e08fa502b63e2c28581530fce2184b04842297a7144c21141478d820c6406980e50492276c12781fd1f2a3e4404682b3224a2f4c0a38f3aa24b0c644ed8f950566023407282490382039c7cc8959071e05e47cf8fa5094e142cbf99374a237022c3cf4a3980263e54212863d289d25667d4839d9e7603dc07289591f560e7451c82631f222084a2495f7063218f47cf93831f4e076c7c691e10fce452443087b500f600244708fa294730e744ac8fab1e7603dc7cd81c101ce03940338a390632469c7c88041138209244ed80790c7a197c33081f11f2a1ebc3d991991f3e0ac4bdc881126e612947d08fa72056076c34595031f1928e64ac8fab1e7603dc0e080e714723e44020926900f23e343d787b103b61f7441e8fa702a6053428285130a12005c7cf8fa50cc24dec4ec8f9d1f42194c7d14a3992b23eac79d80f72bee3e7c9c180811f4e1ebc0ed8a318fba5a621cec9591f563cec07b8f9b0382039c0728f9705560ee41328a3106320e748fa8775108a20a49b5920d05ce09fc38284870e023e5433083691f3e3e349c181db1f4d28c679d82651f360ee415580f710423e440208a3904fe0a047ca8205224a446c13b8f9f0c7a1a949b98fa092b33cec07b8f9b0382039496893311f1a076c7d3877712b23e5c3848265073a242c18c882710421ecc5188f9092b33cec07b93311f1a076c7d384a925a2070407280df01b2019c4ac82631f223e640fe88212706512418c833706563e7c32d873302524fdc7ce925f289a5d243d749599f4e12a44ac8319234e3e448f3d1e72367276c0468f9492b33e6c7d3877709521b0407b81c123ea)) (q (ReplayFast.packedGroup 6 0x129c25185851f3e45547d046efadfe259a331c65b0cc61cca193d21508c902f61528033017a09248f98fab22e63e7c19380bd0196042c011831906224cbc31e86590dda1bbc4f39467024a13947c585ed1f4e0c943f3886117a54cbe05e82a5265300cc12551f3817a0a940198249057247cc7cd531f806a00cc4ad86610d420c4498f5173817a45cc17b8311064e02f401a82b905623eac7ca86610d464c7ea3397eaa3e75af405e5173817a0a944b3c03304910c9e05e82a50066092405e83271f560ae417b4347a2e60552193c0bd054a042c0198327096612d42578f9f1f4e3e844b3825106320d1c7c58513064a45ce8a584f4868f00cc05e82a512ce0944092834706823e6cbce91f292cf0c9c37a863d095e3e8425a8fa709663e7c05e82a5021600cc011827d1f2a0ac47cd83b512ce0c6447bc8f71f150c9e05e82a5004e00b4019802301d609f47ca82b11f36092c193917293cf1964bba40bd9f260aa47cb8023005a0a944f397bf1e760ad47cd80271f1e03ac7d182af1f2a0adc7d580cb017a00d4019827d22ca1a8c17783ab273e0c44a338787263e1bb47d381252fd63e2c9de8f9e93cf3e4c7d182af1f2a0aa47cb82b51f360adc7d580bd054a042c0198023096a3e9c99483b5076209f418c83111f1e0edc1de86a30bea5ca41a289e71f154ca615b8fab055e3e5415280330de209f298fc7830d461cca980c4af0d424f4a96bc1d511f20cc47cd52d19e7617c49688f971f52106c96b8a5d01023e4412e94491f254b5e255849b08361ebc3dc88a510fa131425f87050e0e11e47d585450bce16143ba85b8a5a33cec2f8849b08363ea4530926b2e29492624e8fa11fb6256434783cd283148360e4926c8b67191415b825d0476203443e88470b6548263ad82450ccd47d631086c1006e00cc01191f51f160594a6284350eb210bc8cc964ca3eb127420d863d006e01a4bf791f51f2608147ca8fa9011a0acc38387cf117222b443986d90d161a3c7d084ab08e211e426051f5afde106c0f8802f00460adc8fa808d011e3e547d082bb03fe12ac7c897bf1e760954a4b823aa3eb0adc034849d083607c4011885b2426090418e8f991f360afc99251f385623e528e2c1d10f6601a420d97b91f2a1ebc42b800f002e22e415a82ab1f263e5c8e28f3b289e18f433088e11f3d4716bf489da90bf0744034841b223647143d787b310ae1f740a9814d0a0a003c00b8f611f5653dc7cf849911c25ee431e885ea38b106c03d511b83a201a420d800300120014020814d1f221f9c8f8944910c218f44708f9f0cc23eac7b0c49d0572216a738c64f083d038e12c80e296fb3e7c5be86431f512df67cf83cb0932107c8fe8877121a1c1c7d44a3790c23e742fb841b0d363e7c036849929b20f2c98a87050e16107c2838fab0c7a3e9c96e92f91f2a3e6c04681c7077228da524d7151f511a6e2fb841b1f521c34b8a84c7093a11e47d5869b2b7d256620d8fa11fb6125c25f48018966008c16089252f7d194e15480fd038a07cc11d8805101246ec41e88970ca63e9c24d94d10bea54e40478f951f421a948a391550a0a16142dd46538966148c819881d086e3e847ce83c90ca63ea2138c2b304e11f1e046828124111b7ea95841c8187030c1f083d91f3a124c7ed960d1f463e3c7d285f70c0e39ca061c4b11f1e5ce421b85050a4614dc7d28f8b01863e4c3308fab1f5224940d58fa301bf127406f41ab80460a9415681aa81bf0714034841b0bee1c1cba584c481873ea406f8fa309623e3c011892500fe030c15282a903575efc7cb40c3ae7218f425884370a0a14dc7c581c501863e6c20d9539287a3e543e38f8c81bf3e8c7c784b1086e14dc7c581c50a0a5ce431e8023019612747d58fa900fe030c7cd8787059a4a1498040c3863a55d47b0407f84ae096c7c891391f2d008e7d1841b00463e4c03f849b1f4e030c79d97bb12b1030e7d1807f092e3e8424d8fa701be3e7c0618fa5088a40ca061c0231f263e8c03f849b1f4e07847cd81df1f160c747c781db27fa037c7cf84971f420f8424e8fab083617dc9a789e70fce2df443e8705098e11e4adf85450dbe1764bf5407f9f46106c7c7807f1f3607740ec81e11f163e349fe8fa701863e940d58a5a818720043d1407f9f46106c03f88011e76030c7c780231f2601ac0e082b5019a1fec5248f8b03be3e9c2fa926d0e0a07bc5bec0d301ca0edc1dc82fd1f2d29260118f9300d63e8c20d80c303820ad442d9213063a090400a879e81873e8c20d80df1f3e008c7c980e7011e022c0618fa11f1a0f840eb81d903b63e2c7cd8fa72faa14142848437088a3e92400cfa30836008c7c988010116000c0078f8d03ae07647c58f9b2b1e4d3a400cf8f1f46106c03f80231f2607047d4825d12b201f47d382b51f3607740ec8f8b1f1a4ff404087b503564cf220dc0ff1f1d01fe31e80df1f3e3e8c0118f9301ce039403f8f3b1f1e106c22184451f523e747d286450bee3eac88d80df1f3e3e8c0118f9300d6070440089d90a0a292406688b9112e21cc25f84790a8a16142ec85bb1f4d292606f8f9f07c2008c7c982b5055e3e6c7ca81d903c22922400cfa300463e4c03581c101ca3e847ed83cd097e21dc43a8873109e219445c865308c20abc1548f910d163e547cb81ff052609da20dcf8f01be) (q (ReplayFast.packedGroup 6 0x89c04580bd12ce1f24afa96031e751a860908f8d003206347cb82bf1f360aec7ca8369057a3e4c0fb822701d202f4085803524021fac13981950d161a3c2c284771f41063600c80e9024a048c01a8033031a3e4c3508f9f0cc610fc0b1824c8d4306347c981612bea3cec25384651f3204847c68227011602f40198335049a18f43cd446584ca3ea20c6d6170319118e4f88fa287574a6c42d418dac0e01ac0b08227003204847c6808b017a1f3c41491bb031a3e6c7c797dd1215063607480d5058a3e540fb95f529de3cec0c68f9e844f0484aa6418d804602ee05d8fa880333e3c0c68fab2c0e04847c681c3075606347d59331005a009c011801901d603b43778f9300d6022c05e80330f9e22b41139539102e1b721d5c18d1f561bbcbe08f92844f04847c681c30dde3e4c0c68fab0eea5f043778f9302423e3404580bd005a009c011801901d603b4998822711f23e6a0c6d331005a009c011801901d603b41138f9b0dde3e4c03581211f1a022c0928123017a00d41d592cd0d161a847d0928508c647cc39986a3076a3e5418c816303ee4a6440292132402219442d8273031a1192231c023044e118c7cd52858046048c09282271f364b343508fa10c7a4d249428f9e8d431a842318732a59b0eac998802d004e008c00c80eb01da089c7cd86ef1f2604940918121017a00d4b9d86ff0c7a4d243828f9f250a3e84997847108f25e7c7d1831909321304966823ea50b4cc401680270046006407580ed0dde3e4c0908f8d017a127c9b189d691f34a148f643aba66200b40138023003203ac07682271f361bbc7c9806b02423e340458125024602f401a80330eea1e0c3c387331f4e073c47c8fa1094250ec2c480cd0f9e1f444118897237621a42e0850508ca09f47ca9539253218f418c86fd07561c141db82ed05ce3e5a232c68b0c3a1194bf583d31f3d4cc601680190dde4c8e7c989c5a28a3ea247cc6a1265d204e1988f9888c71e0c1a283b48033089c7cd86ef1f260064b0b8f9726463e6200cc6ef1f26262400c8f9502423e3409288131f3e12c425584b31f4e168c7d08fab039e16243478463177d204e3778f93131200647ca849500d604847c6808b017a042c4098fab096a12bc7d38fa1039e03343f783651319204e0fb849502423e3405e94ef0c9e2034a9c8861039e27147d383d3095a3e82193d7bb224900661138f9b00323e6419888f88033125406b82271f361bbc7c9806b02423e3404580bd0f9e216c3e891bb115a47f443483271f56204c2558f9f0c9e271400c94ef2c2e3e5c998868b0db21c149cb82fca66300cc13e49c5892a107a409c1211f1a022c05e84950dde3e4c03587d110d20c9c019827d08c73e847d58495011602f403587d110d2216c3d991fd0d161ab423185891f4e12c47cf864f07a6107a231c495006a0084232846307a60f3423c8f9f1f3a10442218f3b1f5214ee12e8080864f125401984b3096a12bc7cf8fa71f4216241e98326844f1bbc7c9806b02423e3404580bd021600cc0e68227131227143f7853b092a12cc25a84af0fa23e7c7d38fa110d216244c683d306d2205c232453b938a1fbc113898902423e340e686ef1f26022c0928123017a00b401980230a7618f49a48f9f1f5245149808f9504fa204c34586a51f4e3e8425285892c494c060e680bd021600d40fb83692a7247e40ca849f100a16147d0920108ee1a2c13951458046096c12e8f972f7e3cea409c27d0d461a9439985a1266114ee4e287ef044e26240908f8d039a1bbc7c981250246042c01a803323e614ec4098fa1260209f48a28f950b0a5f5a409c035044e14ec8ab8f9f131204847c6808b017a07343778f9300d6048c09291f30fa221a43e78819021600cc1e9881304fa3e540fb8a59070209ba409c06b00461a2c232858526621ccc3518812a6631e0429c85ec8a77089c4c481211f1a022c05e81cd0dde3e4c0358035024604948f987d110d227143f7810b00663e9c9988fa10b1226341b48f9504fa1a8c345873308ca0f4c7cf853b2fd54cc67c69301265f167c23b530180d61a2c352881390263e528f9d1f31f4e12942508f9f1f424856bf593012a3947ce8ab9173ac123e7a8abc5372fd52716113898902423e340e686ef1f2601ac0458125024602f406681e71f4e3e8c24c84971f3e3e8429b934913b1089e113898988363e8a40bc68b04fa3e52113cfab044e05640908f8d011602f40e686ef1f2601ac4b387cf115a26247d397c10eee02f44e2868b102d26264b38035266a3e7c7cc86ef1f26193c03581211f1a022c05e81cd10b61ecc8fe816d13123cea4b3c123024212a425384a31f4e3e7c7d0915713b1089e7d586ef1f2601ac090863d044e1c9c3ac8753102e581c345863d1f563e340e6808b017a00cc3e780cd115a1fbc3fd86dd0eee3e9c4b384ad0d521ac413a4967839a042c01185ed0bd616142f781951f1e0e2c0f7481782423e340e686ef1f2601ac05e803304fa3e540fb8369102e09bc7cc827f02da3cecb03953904aa4df47c842278c7a3eac0908f8d039a0e143778f9300d6022c0928123017a042c01a802100661ccc30e861504fa3e540fb8369102e09bc139827f0d1e3e84b0380cd2a721fbc0ca82270b0a3e448a282191f4e1e443bb8e10902f022c05e810b102e48043f787c9032a) (ReplayFast.packedGroup 6 0x5561348f3b031a037c0a8831900323e2c03480330cc248cc4ed82491f563ea47cb8f9505921c240b082651f3607440aa9443070e20a44f1426981be18f40a8831900323e2c0198f8f038a11747cd831d1f2609a4124842f2fbd117613480191f163e3c0e2818d01be009c0168023085a02147d18fa901d6106c16682bf05923eac7cb89b91f2509a600c80350042030c04380d7086e4534270960d0a810636134818d1f3509a606f815100323e2c18e8268831b063479d8495004e00b4011832701d60b34be94327810a030c137cfa309363e9a0c6c18d092a054418c802d0066008c13780d51f52099412e8f97251a3e4a137c24908b906360c680bf010109a61378f92831b01dc24a8151063200647c587af23ba3e8c24b849d09363e847d58fa7064e3e4c7d4831d04ba06347cd8f992fa204220c6c0df0c7a054400c8f8b004e008c18e91f91f3650147ca40df9f4600647c597ef006a09a421f801901be3cec20d85051f1602f4085814f031a501c8a48fa10f6a0c9c040845daf763e4a06fc03504d210fc22e8fa70a463e9421c850500323e2c05e810b08863e3c7d48f9d038a17dc06f814f1f561f9c400887d1f2e1a6c4ac445d883600d41348439087e138428280191f1601a405e810b0b4a074c24d818d1e7611147c78fa91f4a150430291ef2e9624342f9874f135e19dc531418d806a09a421f850500323e2c05e810b029e06348f7426980323e2c05e810b092a12c42558fa71f423e8c0e9808f083647bc7d1841b00323e2c034849509623e9c0e980bd09563e8404788b90f5e00d4282850908763e9422084451f3a497c79d415182a212c47d380191f1612540e98fa30836042c05e84ab1f42023c3cf41519f4600d422e84390c7a10dc05e841b08ce3e9c0618f3b0d4605447cb87e5229209a48dd87b51f2601ec00382408d4700d422e843702a245243da86ee88cf106c01a845d087218f421b84e10a0a00647c580bd0216074c24d920f01164bbc7c68f93024e198a22ec45d22921ed43518f3b08ce3e4c1348f970ddf0584be44327803200cc24e849b1f563e9c4ad931f06224c1c815812a84d300cc13482bd064d119e3518f3b08ba45243da87e5237602f407184671f2e02fc13446a388ba1f9c43e8443088a3e3c7d18f9d1f4a17dc4ac8a371f2e09a44008bc088cf02f4bdd846700f1038e12c80e308cf001c11c445d80323e2cbf7845c817702ec7d5415180323e2c085850502a1117600c8f8b021605321cfc25d12c647b2134c0191f16042c13482c1057a0afc15d8fab1f263e6c7ca8fa90c8a53248dd87e5269d0d468e494c884d300647c580bd0216009c016802301d65efc0768f3b1f1e07140a6879f031b4524001846682ab023400c8f8b017a042c01981d1031a3e5c0aa8f93057a09a43cf8327ac0e3eac330824a84d30af4113c0332445055600c8f8b03a2023403480bd063a055424a84b1096603347d38fab108649da0aac0191f160c740fb818d1f2e07440468069017a042c01a802d02aa2054420885b04e60e7c36a8fab0582200479d81959f5245148e3418d80323e2c0e8808d00d202f40858035032a3e840c68f93063a089c0aa885b092e3e8a113c495096212cca218fa704d23eaa0c6c18d1f1a04a409380191f16074403480330cc6089c0748495096212cc12894431f4e3eac18c8269908a49da113c18d1f1a049c0948663032a3e840468035006610fc35185050946089c7d5831912b506560c68f8d0252049c01a8033095606547c98663087e1414350822780323e2c08594c10fca21143774195895606347c680191f1607440468069017a042c01a81f7063a055440a884110b609cc9208399073e1a2c16b930725323e9c40485b7229253020aad1f12426055496d94c8831b00647c581d1070a09a40858187031a06542c28327044e3e4c22e8fa122aa1a2cb0b835088bb042c00c8f8b03a206340ca80bd011a161419382271f260c740fb80350f3610fc282920f29a61174915479b8c7a532440488430ddf4dac7c74327896212ac7d385891f41089e04680bd00323e2c0e88069030e0c9c0669149288622b401a8033044e3eac351863d28063ea47d087090d1e1b62351c0191f16074405e810b006a00cc21f8505241e1a8618c824c844f0b2c3308226864f006401a8033092a0c9c4ad866106225cd421f43279f56128ca018fa0831b00647c581d1011a01a405e87ed0fde47c4066818d1f260c9c16597d287374da47d44327892a00647c580350066089c137c6612fa5089e128843f06321414a69418d8fe2211440c87ed242607dc18e826f04720b5c9604019817a042c01a8121024604947c6808b0032089c0c68fab05820b3416382cb1f2e3e6c7ca8f9302c20da4035832707363e7c8ab8fa7242a3e844c684a123b50e6e00c818d1f560b047cb82cb1f261a8403581211f1a0b347cd82c71f2a0da40fb8161044e022c05e810b1f3205b479d80811f1e1ebc3da87b70772204441f87e911721fec41482e7073607bc1398195093e2642350c25922490c9e00c818d1f560b2c7c982c71f2a07dc1608f9702c20b347cd80e902423e340928123017a18f49a48f9f1f52096c980880b0475063600c818d1f2e0aec15e8f951f261a8440286a30c7a0c9c8fc46a38d4200640c68f97057a3e4c03581211f1a)))) (q (q (ReplayFast.packedGroup 6 0x17d452443359f3e3e4c154841b092a27c47d584b51f4e49f4b8089d6845f3eac2578fa1096a3e9c1e9808f03e201b420d84950032008c11781fd040a3e447ca82a7050249f43e387cf10b65564386881923fa4fd420e841f0d224c74288850d0a26231c7c5836726710c967cb870d02c212cc2558fab1f42092c0fe82051f223e54130882485ef074c0ea97a6857709a42588f97057610fc28285372a523e2c37787af0fba093412583190592054c0e88f9a8577106c01b83c907b20f847ce8fa1092e513cb8c8f951f561c2ca224269ab2a3e8c113cf9904130c6419a832f1f16217c7cd418d808243347c7415584b2058494d40bd9f16074451440b987762dca03ec1c72fb500b615e86a2804f0724a1d401980fa3e7cb048f8f02aa00b47d582091312009c00c8f8b017a042c5ab402d81723e9c0aa8989004e01f47cf80191f1602f4085802d004606347cb8fa31f1e0714a0b8f3b2f7e12b47d0808f23dd063603e8f9f05763e4c3278989004e00647c580bd2c2e5fbc1134155804e0aec7c9807d1f3e00647c580bd131205547d5864f2faa3e6c15f846282ab009c15d8f9300323e2c05e810b059a0b1c7cd8f9503a20c749524027931200647c597ef05763e4c03e8f9f05ee3e6c01382bf058a0b347cb8f951f5602340fb864f2c2e53d2013c50502aa08240138faa82ab00647c582bb1f2606347cc831905ee3e6c03e8f9f0a163e9403480bd0046216c3d9832502aa119c12c826882ab0aec7c981551f1a00647c58069017a00cca9c91b51f2a07cc8b292e51f2250ac13f83b723623e5a192c23501021e8a0c6c0191f16141405e810b03190bde00c8f8b0a0a0aec7c980bd02160c740c6c18d05ee3eac104879e85ef063400c8f8b017a042c3cf802780fa3e7c15d8f930c9e1b0405c8fa702aa3e3401a8027005a008c046808f135e3e547d084ad0b3211dc07596c90d4e567a0c6c2bb1f2602e47d381551f1a01f47cf8035004603a40c6808d011e3e547d082c70b3211dc7d585ed0d4e193cacf89ae831b00640c68f8a85773e3c15d80b91f4e0b0c7ca82cb1f56023405e82bd1f2e058400c8f8b00d20b247cd81d10fa221a417b88b90fea03a40858023077247bc0e885050f9a179217bc1551f1a01f47cf85850b3224047d042bb857601f47cf80191f16042c01993290c7a108c42e914904920c64a6082f685773e8c4c481551f1a04a409380191f1602f4085803305763cec7c781c5064a3eac4f3820904a20c643cf432580fa3e7c01982491f525fa41728f96857700647c585051f46262405e810b00660aec3e581d11f3600cc35142bb81723e9c0aa8f8d006a008c04780031f4201ec256859908de1ee42f2847910fa17bc25f40b9806602e47c982bb0592488c05c8f9305760b2400c8f8b03a601f47cf851302aa3e340948127017a042c01983250fce21844c4920f011a023c0098f951f42109431e925504a21a9c1a1873285773e6c03e8f9f021600647c582bb064a1f9c43091f101723e4c0e9851300d202f44c4920f2f7228e215dc0b91f260c6400c8f8b03a601f42d281551f1a04a4019824d04925514bf040b98fca3e5c03e8f9f10123eac32782bb00323e2c0e98513017a008c1a880b925de5f5418c87f086a3262435042bb80fa3e7c00c8f8b02160aec15f8f951f360c741a8832490131f947cb80191f16074c03e8f9f0a2602f408582c1131247bc104c033011a023c1048f948fcb00647c581d300fa3e7c28980bd021605844048fab23de00cc3f2480982c200647c581d300fa3e7c28980bd0c9e585c11347e5811a023c7ca8da91f411a8600c8f8b017a074c03e8f9f0a26042c8f74227a7022744212415582aa089a134c1791e7505561348fab02aa3e4c00c8f8b0396022c03e8f9f017a042c4c48fa309323e64b9b879f1f4e0c6418e97d11f35089e7cb816100323e2c0e580bd011601a43f287d1115e05547c98227063a3e6c18c86a104d23eac01191fb1f4e0ed403e8f9f00323e2c28981cb0eea16fc7c785f51f451f9600c8f8b02aa3e4c113831d1f360c647cb86a104d23eac03e8f9f004612948fd8fa6844f3e5c0b087e5044d1a860b082691f5605547c980191f1601f47cf82cd1f360c74b04822684d301f47cf84630d4205547c980191f160afc7cd831d131209a2350c9890d411fc6be18f9a8d4301f47cf86a108c7118c7cb46a180323e2c0aa8f9304d23e6418e8f9b0d42008c992426980fa09a47cf46a180fa3e7c25380191f16072c04580bd02160c644c4879e82ab00cc0aa86a102c255947cb46a182aa1f9401986a1044d1f9603e917282ab00cc0aa879b85921a8eb5e82488cc71e1cb64445d876e252a134c4a7044f00647c5808b0396063608580bd0f3d05567cd807d1f3e582400c807d030e055416589890cb218f47c581cb01163e7c03480bd021600d40108027005a00cc01187cf0fa2033442288612292089c19294d31f4e141425a841f07a63e840c687750bda1394b978248831b27dc7ca86a524a9055682592c30cca1cb40954151824e04a4331407d80323e2cbf7807c81bf47743d7808080fb05547c980191f16054418e8f9b017a037c31e818d04d23cec22e831900463e6403e8467a64a3e5a03ec2691e76063406f863d017a058412c896300f9117615f82c51f2e3e540b082592a71) (q (ReplayFast.packedGroup 6 0x126403682e710ae22e4009841e85cf1c3441183bb05cd03160618f9f1f523e8c24c81071f2e03b406b80d5048218f44928f8f228a0aa421080c48483030c7cf8fa9124a3e3c1208f930c8e0cd406a80d701da041c8a28f971f460314154849908431094a9189d6866b030c7cf8fa904823e4c323807f1f5624947c7806f0046108412d8f970582118c7d180eb1f42126425a83d31f4e107c89a890c84b73e4c0618fa9124a01bc011825b08ce03ac19a8fa288cf3ea412d80c31f3e191c03f8fab1f1e0b1c1668f951f3647e48a8890a8843030c7cf8fa904823e4c323870504e64a247cb427381863e7c03f8fab124a3e3c03780230582118c17e8fa301d63e841db841b093212d41e98fa7083e07242fa8a2510b909060618f9f00fe3eac7d489251f1e01bc01182cb1382513cb8c94412f663e547c8824101d63e8c6c982730e0a1c3421042739f1e01fc7d58fa3096a3e9c2fa841b092a02340618f9f00da13149368879054e1fec7cb81ef076e5d52120c08d01863e7c0368fa901da041c7cb8fa3054e0a0413084992d81030e03f8fab0482030c2338f9104e63e4c58f971884e73ea403f8fab10023e5c1208fa30e1a119c7c882611f1e09cc43d882912163e6c43b921301aa058401182a903e60b9c95c823888cf030c03f8fab10023e5c1208fa301aa05842598f8f28823e4c03582a904e657d47c581c5010a4f1c21e8fa10a0a125cba5427381863ea403f8fab10023e5c1208fa30e1a05842598273010a10e211dd7cb1f15030e7d4807f1f5620047cb8fa30e1a0584492806f003218f43308f930552096c06188271056484c43e823b03e207cc7c88053064f00e4139c3d907c209cc7ce40c3864e3e5403f8fab10023e5c7d486611f26096c154863d04823e8c38681611f1e57d41718f8b04fe5f3c2338f910ca63e942fb80c288cf014c927432780fe3eac4008f971f5219847c9825b055218f412081611f1e57d47c581c5064e54e2120c07f1f5620047cb84b31f5224947c7806f004603ac15282cb058e0b347c98f951f36096c0fb82410c7a08ec90988272512242a120cf8f00fe3eac1668f9b038e0b1c7ca808d10023e5c7d482cb1f26096c03582a502c23e8c386890b104e208c90988b92532125c24d831d1f423e9c7c583e122ad01fe7d4892500de006403f863d0c8a190c7c98f9f289e3e547d1841b093a1c1c1208f9100a607f401c83c907b20f847ce94451f4109067d4807f0c863e7c3228f930c7a090406a8b1f049509067d4807f0c7a190c7cf8fa30e0e127420d86451f26513c7ca82b3124a3e3c0118241088611147ce8fa50bee1314924887b095620a49468f9704c2112e14082e28483021c9f894b680ff01fc7d141ab855a216a03fd613048226bc03f8f9f1f521c1c20d84a700da24947c794d910ee21f48fe841f08460f4c283850b1f423e9c7c5844b095a06ac3e8424180fe3e7c7d482e51f2e041c383841b094e1b044928f8f004619a4946824108ce3e742238fa529b221dc8fe841f08460f4c28397ed1f41119e03f8f9f0d8219a47d4892500460b947cb8107251a1c1c20d8f8f06a22df48fe8fa710ee12b4139c9971f4109067d482e51f2e041cbf495f280ff3ea412080d709563e8c7d082731f2e01fc21691392676124ca0e9657254239d203fc2411f523e8c38382731f2e119c7c784b11f4e17d423b8f170c0a111403f93f11f2511de1208fa31f1e12c47d385f50c061adc0df8c6707022c22233cf8f09623e9c7d185f508ce180c5e1446789563e847d180d71f5210b489c933b2542124ca0e9657173509ce12084ab1f42023c7c784b11f4e07247d185f51f521c1c20d849501ae1b0416782ad0e2e09cc5eb8951085a1e8499d941c84e70b3c7d180d701d23ea412d82611f263e44192842d255909067d4827304823e5c12d82611f263e441c7c1fd0451090649281ab1f1e01bc0118107252e5efc9468f95057e3e4c04681f72bea3e6c0358f8b038e0c747d182410836484c7b04273924a008c1398f93071e3e5c083928c871f09cc7c9838f1f1e1e6c7cd81c707723e8c24e8fa90e120b3c3608fa30e2e254c4a889f284e73ea449281ab1f1e09cc7d381c908ee3e6c2518f9702c21c24233890a894709cc7d38f8f039212a449281ab00de008c083929709463e5223bc4a91f5224947c780232c163e5c15f97be84e73ea449281ab1f1e09cc06481c703863e6c7c695d5250d09ce7d4892503563e3c1398f9702c21c24233890b1f36581c4dc446780d624940378019104e208c909937f047653c47d081f11f220f84029803884e724940d5806f0046041c94b97bf1f2a0afc7cd8273063a5e82139d1f9100a21940838019004611dc13991d508cd09ce8fc8805240207dc1c582730daa128e4c4953888ef0064011880708cf3e3489185850b323e8425196391211031615484990c8e5c5443b91fd24264c22061c0c51f1e0714154806b1f521c340b0892500de49b47d380c3010a119c24e84971f563e8498d869b1f3627fc43d4467855201ac89940c59f1e0714154806b02c23ea404780c500223e841f084ab2e2a21dcba592130a0a4b6411d436789320714285836700264dd2231c4af05825efa225cf8f0392070c7d3844b1f1910967c785f72eed0d9e0e2850b0dbd0d4624c92d486873e3c24c84b51f4e) (ReplayFast.packedGroup 6 0x1fc79d8269234e18f47c894d7246614cc0f88f9f205a108a0a3c0bb000e01fc79d80c3028e3e4c13487590f5e03b406880cf0032063492f8f911f3a469c0fe833f27ed051e3d780dd80fe3cecbdd800701da07da061c00700fe042205dc0190046059405d88131f3502ee05d8f9f0032008c0b29723063203747c99701000e03b403f8f3b056a3e3c0e380c281bb006401196ff02c902eebdb8fa30032008c0b297230632001c07680d700fe3cec05d8f971f1e0614104833106720cb47c98f9b2d1e0ad40e3863d01870e7c7d440bd8a9e154472340bb80fe001c1678108800f030c0b0822f1f3e094400384b104823e9a003c22f1f3e01fc79d80c3028e3e4c12c8251000e3e2c0e88f9b0046072c7c6809300ea074c7d3931b1f563e8c38594051f2a02ec154816104761ebc3db91dd105247e4171970b0c7a09fc7c891a1087d001e05d8fa3017a08bc7cf80750186051c7c982a900fe3cec12c80190046059418c823b0f5e477494c8239047e3e54003863d012a276496f80eb1f423e7416380dd1f5508ee03f8f3b0186051c7c9825902c202020aac3d9086d02ee11d8f9b04a202f41178f9f00ea01fc79d80c3028e3e4c12c802302aa3e2c0e581d31f1a3e9c049931b017505567d180bd045e3e7c0a38f93018601fc79d852b0a6e3e947d385f102aa21dc524423b84a208bc7cf81d103aa08ea128c25b1f2a025405e822f1f3e01d406181471f260aa403f8f3b04b20584033802304a2216c0478fa1095603ac1638fab04c218f44b14261828e3e4cbe089ae84b702f406181471f260aa403f8f3b02c2019c046885b04a301fc79d80c3028e05547c941e780865cb205ecfa303ce3e9c06181471f260aa40b0807f1e76096412880bd1f3608bc7cf8075093a125c7d58fa1012e4c6a128c22f1f3e0064011972302ca14dc137422f9f46030c0a38f93055201fc79d825902c21264b808794828f051c11782cb1f56030c7d1870b059e01fc79d8fa90e2e09945c94147845e0b2c7d580c31f461c2c24e82c31f2a02341648f9b054a036c039816100fe3cec00c802304a23e440fe825b13e23e7c0a38fa7057618f4217824702ca3e2c0e897d8828f01fc79d8067003207540a388b9007621cc193425b80fe3cec23280c284a30234033804104be0a040fa80790f5e1edc408882927ea490412d82e107121b1c45c422f845e3e8a120c2411f3108be03980c3059e01fc79d80231f52249413280eb04c20c947cf82e51f5608bc25a84af04a23e9c7d0831905ee5ebc289834709ea001419a426180fe3cec7d480c30e1a099416782611f3e198421687171725098631e807f1e76030c0b082e51f5612bc7d0928110c21ee4530425b854e112a061cf9701863ea2120d2d703a63e2a0a5c04324b903767ed925d079a5cb436187af10921182061c07f1e76030c31e82e70186249401186450c8e3eac7cf80c585824b3a061c07f1e76030c0398f9304ba253c06180dd0189037e11e8041238503763ad807500e64ac4038834f1f3e01fc79d814b1f4503167cc80c3018a01d4039866901c2008cbe883bd076652ac17e40c580fe3cec0398f9304ba01c44c48f9b056a02f2061c92500fe3cec00c80230186031412e826304823e4c7c88f99251a469c0fe833723c61254195898927ee3e7406e93651f3d03767ce8f9b1f5612c4255842d1f4e1e442498fdb1cfd03160618fab00fe3cec01180dd1f26031494b8f951312037c8fc40dd84b6030c7d5892500464a3406e8f9f25863e8c03f8f3b124a006420d82611f22469c0fe875b27ee3e741a88043066b21843dc972c81bb006425884311f463e9c19a803b01ba09148fa433580fe3cec7d187072e5a1ee443e890d1f1d096e03f8f3b04b60b9e1348f9284e74664125426180fe3cec02084950032008c9b980791f421ebc25688571f4e108c5e997af2639096e0618fab0046031494b8f95131247e48ee87af03ef01fc8fb40c5856e01fc79d849513121e547cf8fa30e0e16cc0fb8f95285607cc7c840c3924a01fc79d802305823e8c075841b096612bc7cf8fa1250221843dc80c504824dcc0208f912892030c7c9424180fe3cec12e82631f2651247c840c5924a3e8c03f8f3b095e3e842598f9f250221843dc84b51f4e106c0618f930cbe01ec03f8f3b0032001402180411f3a3e448d381fd27ee0c6419f88f6818701fc29d8f3a80ff008c037892500fe3eac120863d018a030c7cb82c104e61b9407540c39f460314120863d01863e7c03f8fab1f522494037802309321c3412d82cb01d612bc1a18fa110ee0f4c92c40c5848218f40618f9f00fe3eac7d4892500de006406a81071f2e3e8c24c80c51f26197c17382611f223e64029882103fa0cac01c89e727ee0f241f38f9d083e3e848fe97a885cf090403f8fab018a3e4c32f86591f52041c7cb8fa30e1a030c7cf84990c7a3e3c01182e71f161094b8a887710f647f4414842312161414b938f9a85cf03147c98fa9020e3e5c7d1870d01863e7c24c80ed048218f40368f8f00de00640e282e72e2a21dc43d887323fa20a420f83510846242c00983d31f3a3e6c45c8fa100aa5fc4ba742e7848201fc7d580c51f2619647d181071f2e03b406b863d01863e7c7d48f8f004617bc2fa8fa705ce0a9c1558f951f36276c3c3958b067652942f542e7838a))) (q (ReplayFast.packedGroup 6 0x335a210c41b00ea01cc3c381e1059a0ed41aa83c72f565dc438a92f888370b343c3977287cf1e1c25a92f90d565cea1f2d56d26b6014438a810887771264a0b43b3838a07aa1d5d45926350e7eacd8fef0dd50e763a985d103431bd43c4419b833606840ed859c873702641428fb487130f9421b4347838a2ce21a1ccd1067f331c1f78cc886732e345c18b84866f599c90391b8866b1b14b4f43338dc2537205fc5531122225442b87f9083a032405f81ea86631d4c3c6432d870e0e4c71c432789164844866432593be470497142f7856a095473242f38942503a173c4270eba135420284432e3648b48c9919900710b9608d819c85c7015c05942e18af23c82161c56b255d0aee6a78d5e855f3be4790426f971e19c45c6426984d209bc7a48255203509be12f82531e8d09a680a8f4504b2404a132c04901e206a4a05819084c71adcabb42618bc607848ce425da73218ea12dc4bb0e1d095e1f4847484a322f4416949d0c5d090612082511eea095c2fa8f5484af410c12e8f5884a33d7413182571ed217d47b242418482406483585f520c50906120825104aa409c2fa909a84a33d2c2fa8f8684833e04848423f8b0208f63a8876e84770fbc31642398c2a59a211bc42f29f108ce1d2932c845f31d463484bb1899089e7a087071e8508860ed969284131ca4398834c840b19c4305894683ef15849d641f38fae04da0d5c6ad12ad06563408bb6831b1534ae2414786e63282065cbc91e29030e0f085ea81831cbc393834a8177126c0ea88b880ff046c3af407981fa06aa016c0ff2665008ea1289832af23b4200cc05b2e9d004607b93bc800f006418c80231f2602ec7c58011000e030c8d38f9125d25fda00cc0231f2602ec7c5807f1e76004400380ed003200b47cb82a705563e547cd8fa9040a298406e8a310f5d00b60118f93002202ec7c5800700f23e6c0608f9525d23e440fe802c818301e47cd80231f26030405d8f8b00fe3cec00380ed0032081406e8f8d24d200ec0208f910526088a03cc0071f46008c7c980c101763e2c03f8f3b0022032c06380ed0572446c7d580790f5e4714a9040dda86256448b240239f3201fc79d8f8f000e03b406e8f9124ce1ec43ff801105523e5c15a8f9b077a008c17c827f03e603040208221056e3eac7d18fa92542051cbe896db06ba3e9c3c1942f269a17d45c5414781763e2c03f8f3b000e03b406e8f9124ce1ebc8ee87dd00220ad47cd80cb018e035c18c83330652054c11e937124fe141431e843f1f3d008e03f8f3b1f1e001c07680dd1f22499c3dc887d00220abc7ca82b51f360adc7d58fa305523e5c06580d700461c141798593121a13147d385ef2fa21e1cac585eb0652529206ec01105520e72060c00701ae03540679323002201fc79d81471f360aac7cb8fa3044e08ba008c07f00220424003401181ba004406480bb1f16001c07680d701aa033c03f8f3b2c0e3e8c7d5849b01823e9c7c98f992fa23e6c4e2952481bb004406480bb1f16001c07680d701aa033c03f8f3b063203740ca8f9281bb3e8c060d6091f3e01fc79d849b093a3e9c7d586610575004600880c11f2603740a3d6bd00fe3cec8d4820881bb02ec7c597ef002203047c980dd01763e2c00380ed00fe3cec03391e5000a01043cf8f91063207da06ec08d1f2a08148b286b124a903060a380bb1f16001c076807f1e7608cc7cb80c1076e03743da87b70ff620a47c782e1038a0e04ba240c1828e004405d8f8b01825fbc0a3818d000d030605d8f8b000e03b403f8f3b011a022c0608f951f1a555c8e34233828e004405d8f8b000e03b403f8f3b1f1e07148e38f9906320ef4119808d0116587a119c0bb1f16001c7c781c5031b03b403f8f3b00ce0eaa0a3c00701ae035406789c4802302ec7c5800701da01fc79d8f9b03a200440a38f92802302ec7c5807f1e7600447cb8f8f031a469c7c891e7045f01fc79d91a704133e441318fa88023063403f8f3b0022097c12c822f1f2207f47c94011800e03b403f8f3b01763e2c7cd81d1002254947c94011831a01fc79d801100823e440fbc1fd000e0354124401181763e2c7cd81d100fe3cec033800701da47940c68f9b01763e2c00380d5011a000c0088f9503ee3e440ff822f04121ebc8ee823310423e4a119c31d047108be00380d500fe3cec12c82491f25082600380ed00fe01e479d41f7831a02ec7c58f9b00fe3cec12f81f71f260c7449d41f7a36606367cd818d1f2607dc0078003063202ec7c581d1000e03b403f8f3b289601ea0fbc0bb1f16074400380ed00fe3cec03388b90f5e3e8c0fb82091f2e0e6c7ce420981763e2c0e8807f1e76001c07680d1019e00640fb8f971f320cac19b82091f22010412f8724841307f49fb41f780fe089c79d418d81763e2c7cd81d1000e03b403f8f3b028f5eeca9240bb8176057c0a341618bea16fa0a3c0c3017601fc79d81471f2609a43ac8160828f001c7c780bb031a3e7c29b8fa703923e8c24d852b1f4a17dc03f8f3b0c0a051c076806703ee08bc2178b8b1ad2285c104422f9786360c4d78209846222e20fbc0071f1e3e8c05d818d1f3e14ac7d285f70a6e18147d381470a0a03b403f8f3b00ce18f49688fa1004e08cc11b8b50831b051c42b8fa30176141424c9701084505860a38857000e030c05d850501aa) (q (ReplayFast.packedGroup 6 0xb843a089090a2e3b6c44586b926ee3c4a346c4370962385c07496210a9209f43a08ed284fb0c0420c827d099e169c28b888b113a23cc88c868d0d2242b2484c4cf1211243e75a8e911d6e3ac47398737099e16d4484d61d1efd1b4e48086d30ac215dc21b914709624a5407496210af215cc2a48eab1d3e3aa448486b31d421aac7528ea91d562e24340890e92134a544848ea71d4a1b14803910b1d421ae4b18490f9dfe4414347827d21552426397872b0e62241e3588a450d511b4e2b08577228e10dc25892950ae61b4c480c5610aee10dc258843b2c4252a20a0c13b028200e247cc1571fd11a6e0e1869a8ca7187432942c38eb20b0a336c1c30cd923de021832686cf03fc1b348e981fe5362472c7412bdd23260468fd8918f03e4530479580661e523bfc72d0efd21a612c943890c3127ca8747a188f65f9a1acc5770f4108fe1ac823e90bf126498a4845852a438a231c09708c5210e13f8e1890830244947483f8c3a3fb2415c0ef1425208e01e8f3e902715847ea45e98a0e17a2268c1a709a1202e2ae93b28e071d8438148098eaa42320d1c1d70345079607e81e4900f01bcbcb47f18e9a199a3f0c06923ad1e5601097328eff138cb3147038e6e3c2236ac30f2c291b4e7478eab0b5a3a7a110c59904411b3e02e91868d3703c494e41cb8396292a2fec05b07b6123420845af858e1a949ca457b8b7a22943fa42c98592093a2b4c60b0ce61534381439987de154480f43978aee4eba1c1d43f0ed108d691d82351a4215a46848809046a34842b48d090b5e34fc2d688071a7a1b544058ce90efe243c1cc8c8d072e0e4c69d8eff0e82204c48288b70d9e1b442bd83b7136226d4aef85fb097a335445c86d304fe1f841c181b10aee257c67c43998daa34ec2d78d3f100e34f411a8d210ad234242d6880b19d21dfc77f87411026241445b86cf0da2243c1db89b1136a0c64aef85fb097a1a6c45c80cd0fea210c41583988b5f16bc69e874b2792160466a457b8af608d469086d51a7612ec41145af8ad2342439d82351a42153c36a8d3b076e26c44da87f119d212ec3ca8763120624143d388b704b61c4c2fc85fd138e0ab407e85af11721fd4653882b86ea07a23cac6d50f29208e11a8d210ad234242a786d51a2a1e547e846ef859e1f3a2b4c6ef0ad208d46908551104515a636986bd0ad1209e3a38a228ad333a441182351a421b5469d84bb104e240c48287a7116e17e42d2882b1a7e16a468a856919a920ae36a8d3b046a34843aa87890d821e5412d48278daa1e543b448258dc65372411c8d91a7915a623c935f2b7e329c26e82351a4212ec38285691a7a1e544118d330e7215ac9f494951a7e32341c986cb0b65208e3ac95c2903305c42a347038e06456240bc085014a042240ac45325be11423bfc77f1a75204e3bf8762901734ec11a8d211a7e12ec3ca95de9013153c69e8807acda33523f0c2351a42153ca9e8905116e17e411a8d210a9e54f447d88890f5a1b4436586cf12f226c44da84bb19d24f3467c84cb0fc248a428b8f2b0fcb21841a847a389ae24b23d0c141080a13fa3c8c61529f2199416587e48cab0914107457b8fe233a211ac80719aa1b5469d86030b4a1e4469e874b1a7e1d3469994bf122a232436586f90e9e1e8c6848751191a1cd43d0857b168608d432a90050a16444a3d0c7911a7a1b5469d87a1100f1e4469e95d719a91e8e3d1860303be201c9f0931303751e8e55886030f2234f42d286d51a7615fc1ad879f0f4644ec6998d3f0d9652fc48b87a7120d201e3c897891a7920061fb84fa8fff15cc8be479195a6180c2d287911a7e171c68a85cd1a12133c39d86d50da61e543b288fd113a16340c385d10ba626cc4db923b2f220f140de80a52b351fc635e86d28f9f506c3b247918daa34ec3c887ce8fcb12d437f47cf8c0616944d989b7246254dc47e8385113a329c1c58cbf078a0dcc1b08bf50fca5e442e785c90f9d1f9630185a50b9617143e7cd09230234523e6c4cd22f216343e5c12d2cbd1f1e217875909aa14f23d1c6d51a761dac3d0c74d168619e4699477f8cfa1dfa3cfc74d27911e6e30590348f2b34ec3c8c68316851dfe35c8d2a8ebf0fbcae28703ab4218b2377ccf922fe2b4a36ac6b70da748fc5fa46a794fe19e457846a38d463cc43698f348d471b143658f2e8d433ccc79c86c31e6d1a6e0e481c7121d197e10b82191a59194e37694ad0d5118be09183128b7f1b14a6a91b88b6751f438742058d9608122c9c05f24c514ee33c969a869b0d6c82c4273869a0d3c16482728a671d2c4b4451186e23062286c30911e5128e47488c92069119e24c84c0889701241f989e1013d10861ac94528837153cb5843e78182199a1f2c1df0bd50ca616681e10f0e0ca41da43abad5a3a22194c421075607843c381bd083606fc08d8093070a12d436085a51272112c06183e70eb60f94399833b06525b0c1e38f63059e041cbc886ad0c0e54142a4822508ce128c9a988eb09530dc45b644a3a6a62f6c77f8bdc88cf089423393530e222394775877f1655119e112935311d6119c23bc37116cd119e33e846596b22ca2225c1e10f0e06f420d81bf02365d4421083ab012612d43ae844b25f24d6ca52833b12da04f4baf444b859a5b0c35583290e060f94a524431adee3502212cdbd06e2) (ReplayFast.packedGroup 6 0xe642b48db50b9a36c24bfc97f1b591a761b78e2a858b25946d742b5858a0ad434e9174856b1ac415a87a893430dcc61942b5858a1ac415a89939b66121e1b98c38856b0ad43a99532856b10340118987056a11666d7837318690ad6243868b0eea0fbc87090ed1246422422b8459056a1a743c590f50eaa4f54875864f1ce21b76b0086dc930f29fc6db497f86de38924b2c36f1c4d24f61b78e2e858b0b143a586b1147524de6d68371198d24a66db834386e23342162c343058a24f43588275041646f449b82c5081a008c5228785124624a41ba8dae927b0dd46d6493786ea36ca494c3ef14450d0e162840d0d62291439a87550ea61d2c3c2802306862bb45758aef15d20fbc4914343837604b41a187a998660df46634343aede008c20683431246576426683ef0f51248e87990ed0b12403a3d4ce931d7e15343d4434399b23324669834319a215a466546259d165b4475f446d8036275c23680388a833b1446e8e7687af006c312426f8b8e17fa099c3ef1c4d04be1378b9281c30e941e140d18b8e01d62a485fe80e7175c2a0401d8dda52a200dc987003a0d6c00e8b7300361dbc2c0951480e30f2c1f9401d803a24f449b401d803a5452037c69904b601962d296608053153c7e8401d92ca00744bf8922803b0f5c03a806f2f262d0c032801d025e28cc0148177037e01c414f807300de3d32038c987003a2d0c00d807300de01c41de8f4c80e3261c07080d10f160f1438a82fa8053261c0d280e101a201c41c28b59078a0bec35d86bd2dd5007600e802916fe088a038c987076e01cc0388929026641047f39023008228f2494c98700de3de47ab83bd16a23dca099c25504b2416c1de9050825f2d0c09789a100e201bc59c818302f6152409683d700e601bc4948b7f1ea21da44c988fd139622040994993a23e23f44408133207e264a099d3e3026524a6039806f003a00a4111935284630c241188391064104be5a18987025e0192491c92912452dfe00e802928d125fe1ba837f12fd2df616c8bce96e715fc038806f03052d6635a97b496ab04545aa4b57893210725aac58503212d46039806f04be094c7b34065803601d403880650ad6541cacc4b438afa5ec259cc07100de15ac0c14b1f839207aa584c4cb2a592b7612f8f6695ab182c338862c95272a4caf68bf095671ce439e8b5495631cbc39587310cd65a1c9614a7f86e630f2423c2c5108d29de6d684bb1b79298e09481ba94c31a4c387439f873e566c9ab4a4d98a231742a68c52949715445f44011a1ba433c25290cf2052435c7f980111eed29260288086947331948734a3794ee3f2a518c7070e1a430a514d36110071af440149839a02260c6884a2787460f0a512c3711811288e1bf8cd091e323c4b6a957b1d7923c6768957b0cfe2e523f2d3ad2a611b7e47887e50fcd004e9ba80130dbd287e2ca84ad274526262fa8988942f26e4ab186da8847129c21146db893a0ab438586da83cb12740f249f38eba150ca93873113e527c633d89f085af0b5c16e8c74855f1cec15740a1892e11f425f923501410546049815093ff15bc28149f7a23a14024f9d5851fe127c670a83711a6913fe0a084fe93cf133c72449e3834a25c220dc73b0835278639989d789ca275a26fc2c309be56724ebc4e3007127462a88bae82a310a40a8803882571cb409549b58e0e26d24e2c54d0aa22eda16dcbdb16520b6c5bf43ff87b60ffca8049b9893a1c2c26246958c1e1b0c97542818eca23f446987cf05021a5245ad5cb06ee22d24dbc37506e22ad24dacee71e3e3c2c2a58ef493673c4478285ad1e5926c6513814e9237074c48d4955895e25524d6c1012fc9228e04a88a29323022c939498d8a12072a4c4c49701fe009c96549839a4e16d4681469388f61a4a4bcc6730e7246ba48bc917227d25b6034806b1fd525a603780512049259e1bf837d2435258e02a84148e13442438490ba92bf07741e191ca92b7452c0e546a3811a0a9c42d46a18d461a824acc72b0e5e199a4abc4af29c1254e2bb93cc929f13542b084fb1026253c7c4495189761c4a4a7c3d92e7107de26a81f70ac2204c0a083d909f5252e99f8dc0803f007c52649478c1e40d249dc35d02fd24665b986811c5d245eb9c9526922b036cb8d875d23be4ed2487c4d509f524266498cac825704acab64907a9da3362480cdc30aa2372245ac37f15b91df62d281450ef9223e15a82b120d922360ec8f4e9117358cab048478e561cc4bcd474195660dc41bf8ad48da7177c9b7469782463c020cdc19b0b411a461c992248d1b0e4c8c242e185c215e664e8375154d0b861bf8371159109f62b085770e5e09f4395843b040e588a13ec5610aee451c21b80e92c421cbc3958731120e09f2157c73d0e6e35fa13ec9010da615842bb8437096203a4b1085790ae615241808419055e0b84346873b099e09f475b890f0b6a1ae428b8ead26ee222a346c54905c23a4434687371d391a362a4868d0b523a72346ce9d0d1a3a64b1a90071cde1ae4749468d8d661adc7498c372d662e1a170ce97228e10dc2589295087618f424a84191d62133c39d85a70a2e222c447888d113a241448c88b5248a1a5c3b189ad0bf2070c07f8ecf2322239415c87070db2211c50f87d0855f3b348a3843709624a542a483010832385c267868d055e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0e1a180d186c20342243c21b16b5116638f823a84670fbc9df88b311ce1a64b40825a81a308cc0118db701a236fc6d78dad08b236bc1f78dbf0b8e52ac6dc8569297236c222ccdb52e9a0dac3408b5a86d70fbc1cc87190e3651dc31640d1846603421b1c9032f5a0f12068c3631b7e36f415a8daf1b6e008c2068dad07de03448c785c70bae36d4ba68583097643ba068cdbf1b6e0dac6a4873d01a20fa6aff92fe8757086c33a951086c748bc6ca4333858a0c061b9837117c90b16602837d192d0ad66db867d1b79008e011823306e20dcc01186bd17c908ce64b837d0d7a3012011c2332cde25fc1628233004645ec35582b50d3a116440742b59b6611646dd4233926e008c20682b506020ccc11994ab0d5659ec1b186b7090d0d8e1b194ab0b4a13341d58ecd08b6162c45086b711a20fa21d5c4cd07de46741d394ab0b4a1b8ca6e83ab0d021adc13c8b9108b618342c590a3113e09ac5ff83090e7a235a1d5c6e329ba1d4c0328d6b0e7a0e6475896cf2dc21adcb468c4104322e42119c33304663a0c75496c71d4619cc39c856907323a3ca5c8e9e84670ccc355823306c70dcc35b8c34846713341198ecd1d8e18341b183ab0d821904a6e86b71ada3114184935928c50eae306845b25d65b5c2d288d5231e35b4184874711ad0d8e30684cd07de46e403288bb0e6a1d5c3ce83091ad908ce27784cd07de08cc1d5968b00ca1b042a687570eaa0d8c74a423387de3b0c30587390ad242741cc8e9706123ac41198d6a89df1a043398b8e86c70fbc30587390ad242741cc83091ad249846b3433386e61adc61e4301856a1a7415a802306660d8c4b284cd060252ac2d2836f1c66116c2c588a111a21adca318c1c87d3518c622430187de0dbc71b8e331c6225e433997092ed20c041d5c45b27890d8e3558022866724f415ac0231b6e36bc6d98dbf07de133465782b51b76116c1998db90dc652ac1f485a5248645c42c5433387de15a43398db10eaa019215acdaf0dc20ccc1f491951a91008e0118936825f006c1e183a92f220f1a011c12f00460ad4bb6802306c60eac22c812f08ae0ad222cc45b07de1334a8585492486221443f88d111365b5cb40858a875704bc01182b506d30dc411a4363825e008c1a182b59b7636dc6d78db31b7a0ad433f8b5a856b0fbc22d8f852d024f12011c93700461162032c45b07de0192011c12f056a5db4097840d00460ad41a1837111e20fbc3a9900d046901967c2806527890ad66dd8db71b6636f46df845b07de133433e93c52d161b041f4402380460eac27783ef056a3a9c7658ed11d8a116c2b48979278a3a64ab483018d82498215ac3ef056a3aa451f8ea2856b0fbc18084cd056a3b0c7638f852d1615442d285490c023aba15ac4cd07de1dd456a82b5201e0da40d18ffa86030c041b78e2b06de38cc22d836289df3a8475d8ebf1d7a3ae4266845b271e1a542a4932b0b4a181475643ab9b7636dc6d98dbd1b72116c1f783638d864f12097c12f06c359bc657412f86ca24dc1b08457025e0d8401181a3030e10343ba836307de3fec1d583ef1d4e3b141b495188757068c1f78ffb07560dcc3588c3e87570fbc0c3877515aa230448183692b923aa21b4c8c3110e22ec44d84cd24861634279850903a6192c3f388af141a43c21b1c34306c336dc1b48dae825f04bc396836307560d8437686530fe10d8649b836306c2115c097836306c213241a183ef0dba3b14a85854909de221446095190cea2e4a36ec3ef06c2542c2a484ef110a230456a837119a51736019969086c336dc1b08dae86c70d941b14541abfe536a1f4cdaf2e9a15349308db086cb402441f85450ca50d8e49b8023025e0d8c1b2845687571ca49d18a1f264d0d96097802306c61324206802306e60d943588987187e0fbc15a900e86cb0dbc7178e372b8e38c21b1c40d1b6e36bc6d98dbf1b720fbc39c85690b9a0e646d889231b6a4e8c378926086c30fbc6d98dbd1b722b5446188872bd2490a15ac60b2a320ad445d430186de38c215ac36306c21e7487087390e8e0e946b6412f856a15141b2874b2c8e11bc1f4873306020eac0978dad0d6226821d5c74b0e661bb4adb8fff22e904be22c812f1b661ac4243412f88aa0eac36e83ef0a823b14a8585492486221446095190cea04ba2a0c3ef099a542c2a49243110a21fc460886f11362b542a0858b2d963aba36ec6b114fd0eae2668db71b7a36e41f786710c162b5484e88c30e8e221c6a492430a9252821b2c937056a1514804836486d736dc6df8d491b6a1cf41cc4365856a1514206802306d636cc7508e831d523a8cb6385690e72403c747839906ca3a7c85286a524c10dae22c869f0046103426686dd1b7a3b447628ebd07561ce4305900f214a0dac84e46dd8d3e008c206892907de403c852836507de36fc6dc85cd0ad22b546d888c30eaa5aac29e44599b5e115e1b88cc886d30fbc6df8a3f1b710ad615a83690d621ea4358899308ae261c22c83ef0dba36f41b98c428dbb542c2a49243110a230456a8db906e630fa311c37306de30721b4c2b50d621ea43588457081a0da44c944578c3a1bb435443698046261c22c868b0eea13341f790a51246403c87684570b9a0da41b590e10f0e1aa487a86090c460acc84e973921d6193436e8a188b9b0fbc6df8db90e72) (ReplayFast.packedGroup 6 0x29dc94f81950ece23ec444875b06960d4cb9f816902ae114c20086c10cae0e2c28d8732880324cc49286670e5a1bac02d8401037e56fc9ae85a29337266c41c4983a56210a42b444e79862210c6138c5b0f5908363ad973f08a210a43ad83532692055c27340c19072246426f929f032a030436094ab1b5606543d6898306e258aa060c9ef0eb624cc18c89250cce256438b872d0c4203041a9973f02da05a40ab815b0346114c37586dd05d65dfc02d820d14ea28da59cc8391232137c0ca9120962b2ecc3408eec832b0654576868115df3b947744aed9746153c5d3499b8d6e266a545c37706de326a4cdc2251e9a300cb2145cbabf23a6c5f44195aba215342a8819489bf1d6c492842f02be15ac2e595a70586549c27084dd1416266cbb8921f048a137c041970f089e04f4a094a3baeae2a2a1f2c75b233a0f941a9438b94762a84890838b1bd61a045b04aeba47208d2561c1d500da0234158926c94ef1cdc53b4a7f958229fa550cb770d02395a545cb810d02399a53fcb310d0232ea53bc73b14773c1c3408bba94670f64b104a2b8c421cb430f814109f9288e334866709625e3a48cc91906de48ba506c0d72c09282e396852f0cc904ae0ec812a93ef3e0c27e49f38e6e16a48ae49ef8dca10b433449e183c203aa4ebc42f0eba057c2b582c306aa569ca9384dd0412562c3324987896a0b040754839930e1d8447586810cfa12a22e7c1631071172e0af8925058610bc39695a72ee2173c2e5824701d60214bca49cb9a6226861b88e108a371d6c264872d0e625dc41a98419028a146a1f3c75b057e0b041f34993848a5dc24c3c987249634b237bc6f70dea03aa4c3c6830ec22d9c1b888ea92ff0dec1bf8cba92cb1d6c3339771085a1bfa4a5c5ad0a9e1eb2498c42f1025241e38782ab020224c22adc55b121d0ad615a85c38d6e0cca26cc37306e21adc5f242b5ae0e2b0c4b285c300460ccc15a837119b6334466b89071296152409f84d892970e4c8d184878d6208d215ac33312ca170c0118db71b7a325c6e082b5090e15244bf84d9955e1362243d231120a22dc6de873d129636cc4bf84d71b7a14041f584872841252e6de894b12ff04b4243871c9297252c4048db4929716a42fc8aaf14ed170eb8380230b860dc466d8cc919a2335c63e8737120e0e4c4a583e92346331c3578234929715244a58e848b870ccc0118db71b5e352464b8dc1056a1d0c91888fd130e36cc4bf85490a9a5d342e18db092ff0fa44bf4987899a1e941f7897f8d7a36b24a5c8db2a6d0cb64a5832d1ab90d1e0208346865b252c1968d949297252c1c3933f1add25e62679340841b083413d487f93de21fa011c97906021adc011497980461adc162496598fa0dc46a4402380462b0a49ecf270f15233e45d88cf2d3d24de2ef80ea92470424312491586e22d6a3c6c78d122a11f423d8fba922b431c2408fbc8f1b3efc869847f21910c4e153906c8047008c189813f0f19230e4ae86249147174c37e878e8f1b1e3445141a18eaa177c0d0478d8e52135c26d878d0375228e2808491037d0c4e0118caf11461afc09f831287af230c5994313837e0c4c39487270a02400402d85fd288e2b4406a83c504ea1e0c354431383760c4c26b84db0f190c4e0df94570a024004505805b07ae2b4439983c5074a0c4a26cc4fd0a06136420888f980b606fa451c023027e228a3c6d75112721e3246bd7511fde448a451ccaf0046228c3948501037606fc055829f0bfa10441e280350f0a4a54ba848a3995e008c45184d70a0206fc055829f08220f141d289ea914732bc01181bb037e0a7c1e283a92ea25bf401a88a291ab27ac20848c3843e2c52451c13f0a022abcb16805b08210ad615a8dbe913f48dc1c4489b83b206ea404c7ff027e15cc300893903750bd62e982f50789188e1be8c4285eb0bd4311439f90120e7a311c2ed0c465b120a8c15106fe0e045f2415195420df4545401b8036054243fc01b13ed20fe00d88a29073006c4f9480f80365e0a3f8c01b13c11ea600d89d68257006c09544ff803613fa26fc01b09bd07de00d81f68d9f006c3674141803605023a3c01b12291c6e00d88f885cf006c173425d80360972375c01b2ad90e7e00d839e8033006c00c46dd80364fda34ec01b10711a5600d90be8ce7006cb974641803634ba316c01b2f21189600d959a8c47006c37545c780365d3a2c5c01b2ebd15a600d971a8acb006cb5744ef80365b0a22bc01b29190d8600d940485d7006c175434380364c6a176c01b05d903ae00d80ea8073006c01c40d180364472011c0d106021adc011423384663892137c3ef0ad108ce0c68e2880eb28ac38740238686008cb37807480470344277836100ea0344011826f0b8e175c1b78e271c4a38b4948969d046509be1b0807501a2008caed86c104de0dbc3118e271c4a38b41f786b11c661834b4e862d2686096a137c26f0a9215941b786231c4e389471486b107de132c719969d2b9d01d603a834381a21af4180407580ea115c0684075881a01d41a18e7d1da2189475a84bb11e243c21a1c075068603442c58e7b1d6655a4478836a8b17162c1b88e848b170dc42c540758686008c137854900ea39ec7688d7d11e20fa203ac023068603441b88cd90b8e01d42c5ccc70a8319f42a044ef86de38d21b0c93d01a1)) (q (ReplayFast.packedGroup 6 0x12dc492815b080e0fe430a875b041a110ca7c86bb048a00e43398969025210aa273cee70d060f964e28aec841b249400d84b702b6101c1fc85690336139c31c875b29f218543339349085a0f9449286ad2286295ca7987f10419139e00d86bb048a006c25b815b080e0fe449280390c2a066c3ad867302525c14215c1bb01a21a0c3a0415b896e066c00d840108a615240ad44018c2a18ec356875b124a020c1c794f90cce10b42148a570ad210020adc01b0c2a1aec356819b096e0f9435c875b08a6113421695bf02b6199c4b286c12ef6295c16085eb2e7e1cc42ce842b06aa139a215d34b01a1056e00d86150c761aec1228223243a01640ad83550855056e00d86150c76091435d8925096e11341118059048e10b40cd851702b60d0407583c305f2042228bc01b0c2a1aec31d84dfa43a05ea1f2c6150eb6249421794f9048a030422b83e50f224eda060c0c10c7512de00d84358d760cca215c1bf151110162e4860287cb185cb8943b1880658ba1d1cf4d01a10e2e22b844c86a715ac215433b996a0dbc64e432f9bae153c6ed432baeba32d205ec0bd1caa15347254181ae0a0602175d5bb15ed095e30c891683c70af4528419b8d66006a0cac36f06ee328a0abc5511755006e00d88390d6e0344340867b18da34a2095c1972931006e41c801b06aa1d6c35b81950746066c06b86e50d6a055c303860323d6159c51185c5068204aca4c97510042046c94941578036065441c83550746066c37286b501ae055c35586b70ec2078c12b9499065656fc25884350b060bac1a081a30efe1672195c0d70eb619a433283410e5a0bac9dc85830baa5d44010811b010e3dba175c17f030604f40434257907204ae35b812a83c7006c0ca883906aa0e8c0cd86e50d6a035c35586b7104a1d6c492842d13ae19940f1812b096e511c7e1844c83c7178c12b412b82562a4a0abc01b06aa289c41c801b06aa1d6c0cd86e502ae170a0cdc92509dd0656a57801a82af24942bb842d032904ee26b819b02361682095c68101a303441b8837d162503465978373161d032e58e8b3a80c70dc4698403b81a65a0a00dc01b123220e4498803b019607840f1892503c215dc3ad806301a1032e01d8919003615dc41c8931124a032c095824529ee0d04197844907ee05040bf412b9072246400d803b01961b9c3728577124a0bac19d84512ee24ac4375808502ae04ec09580ea85d7246400d8577124a10a4175832b08865c3c0a084f70da90cae48c832b00350bae41c8919003600ec06586e705d5032e2bb80cb0a2e15dc06582eba9560ec2068c9250aee032c38b875b13de199cbdf872d0c42187c22983590e3605040be40cb8eb624941238a2b0ccd00ee48c801b0aee24c449280d10076056c17595bd08925e941fb82450cb2032a01dc8391232006c49880d10dca1b9c2bb892501d602142288453085253dc17584050e3639a4b7e969700750cee2bb8083080a113a175c42929ee419439883590ad1034648c801b10720344123851705d50caeb17803a85d703442bb875b124a018e38b8063032b28ac3324063848a091c214842d0cb6050417588412f7e032c112840500c503463ad89250cce2564396835306b2055c37540cb81a219ca00dc01b1072246426f80cb03c206540f1c6e30dca0caa0cac925107224640f182470036032c0f0833b09be1d6c38b86b50d561adcab391eb2eaa04142f2803b037a12dc49c87328197006c2d288391232137c31e8319233a146c36091eb032a29dc3b3838b0f5a0f9447e88fb120a2c540658881111222dc2fd84cb27c6456428c86df0bf1146e41c81e3048e283448c81e3003620e426f919d048e0cac28bc71701a6559a0f1c01b1072246426f89ef03c6078428b86e30655145e00d81e303c220e448c89ef0eb624cc26f89250cce1c5c15f80eb0d6a04148f585e5007612de30f81bf0f2a04f437541e3907224644f7801b0b4a137c8ce81e30d820cac0ef9065256210648f5819507cb1eb41c593a116290cae8f585ea83c727bc4ac91eb07c903061c7844c803700ec41c94ab0182006c12395b52e4a098a00dc8390d56006a01dc99514fd006e41c94ab1232137c53b851b253e1d9c47d88890632006c56f8dab0b46145c265899b2726074428c401b8182091c41c801b01ae1b94b02401b896e078cb7c80c124aa20e448c929f048a091c26f851b29561d6c382892501d6205c0768085044a006c360865929ee0e2c2288a3b22421eb44a58a390b960cac11280eb01da069489087ad129607542db8a390b9605c47ef84c50fe221dc43c803b0f661fec03d81eb1e89172e82a9049202e2b0c82b401b8e2e210400d41e382b6078a00dc925037a06fc09e86eb0036199225bc8390d56172c35a883884af1b9421684b704ae19922e5c8392956246494f86b71862210c6158c03184e172c4c544b78dca10b425b481781d60bac40b451794ee168c4c18517133716b48a949839296454a2d1c9951541078e0cb81e28a2f1d9c47d888911fa220456f84f10996456401585170a3205348a594fc8a374a7c0ca40c190722464a55929f01820e1441c851b0e2e1b0459c8daa8a375c9415f9566818324643ad89250182020c4c18401a5560d2a060c9190eb60304958973f08a1030641c899b01821c544ac40c1818220e448c84df2956) (q (ReplayFast.packedGroup 6 0x2dd253aca750dc92a0e2b0873d27960fac1bb941f25910c36554845b061a15ca53ac6bb017a1c6c3b0835d0b9215ac86d4a318fc656fc9f44a0d9b3a32da49dcdcb1bd637dc4b48f7e8ae74e44b6b93850566596205ec6e50d7602f438d857312760ddc5068d050a9a33d2506c73d0eca23f445e860d141a153411d8cdf0d7a5912506ccc923d626565068cf10a9e33ca49dc1950ae61cf405e871b06ee0dbc37286bd16b115ce05e8573154e24ec2a4873d0e361d9447d8eeb11fa227409f850307d6507c53a8377150a2a0c53c45738ae630a42b98af7017a1d845ad813f1462102a2b9caf70ae61cf405e871b235e0fac281813f13292bde05e871b15ee2d3c68e8d0525461cf43b288fd113a2a0c2e44b4f86ee02f257bc9950e7a46bc1f58ac1ac5e1722553c809132929d67498ead2c322bda49dc37706f62aac2a78aa69073394c41c47ff8c1a427205ec0bd1581102e0df80ab155e1ffc2b994a30a0502f620480bc872f0e4c8d14233827e15cc1cb81bb0a064f8420596412ec902f639e871b0eca23f444e88bd017a2d445a78a75127608cc55786e4846708cc717493b817a1c6c39e876511fa22f444e8b51169e29d40dd93e10ec215f449d4a758e7a1d9447e8881117a04b453a84f123720fbc71d86bd16ed2d3e38d80bd0e7a1d9447e88bd113a2d44726873d0eca23f445e946d11022d3c6594b518ffe04fc2b9948b099206ec281818707d646e472e88db0b1902f605e84098d761b92119c8810466389a05ecb83081202f438d81950e7a1d8c47e8881117a51b45a8831506e236643b188fd11020fa42788e3a88131cf438d8409222a53acb1783eb0f4622f444e91b91711102609f873d0e361d8c47e889d170e4f0428183eb235e2e245c286b308122e0465c4b858e7a1c6c3b188fd113a04fc5c393c10a060fac8d78b89170a39825c4d695076238fc7308e5728ea39725c3c5771c5a2e1638d85c90d662e045c1c6bd0dc92e0639e8763120a22dc48187a7034a28045028e351c4a59ac981825b0d321c4c0e489c70d9247425bfc3eb025a140a5bbccb506fa308a5b9c55b07d646e45ad4aab86f62aaa570d5cd15c12b065608f7096b70ddc9644b5999360fa464c4a7d86fe29f25a8ccb5196206346594b4f84360c545ba84f116ed24be497870e968745acadc4b3b9c160fa46e749378d86096a2f0c5e1126d2ce6a1a8cba9417029407543e781fe3f2212bc61504ad0af615e83e693731d64505436b8aa20daa080c1011371058624d81608cf703fc33d42b181fe0ac21ddc0f707752cc63109208962b07640cf46d38eaa1b4a3cac0350f292bde0118ec08d2f0cf434b4af5ab3e3d4a17bc04105ed2bbe24b944495db019c9fc4ae380d25d2a453c4b52f8d07360e69270839f073c453439b859e0e6a071c2a901c5095607e97bc805b072401641618392058206fc25501bd2b3e81d8d8095875bf49e8467b89324c5a158c1c91fb907ee15881fa8ca319ec3284aa1ae42311254ed42304690bae17585510a9e2bd24f3c0a7037d20e64f38e468e371c6c35d8838946f33ec1b88de08e371c6c06886830bf128c62be8a368e1328c43844a638e665c145314a9397d20dcc64d4a859a0a0ddc72b48398e3620e241bc837279d2a0eb4a87a319ca51d46894a7f94fe369c6604a7f86de52f253cce6106ee34720cac1951b420dc465d4a778996143447e4a759cae13c47264a518c2a11cc06084af0cd104ae069812a947708dcb2e9654946f24ec9f081ba945707849ed42ff85360bfa3e3c55d0f8d27160c189c51e01285e39e8b4e8ccb199450b8a82944f2cf42a88b369447321c2a88c80942f0dcc54e4a0d8aa21534681462386fe188c54249f194f20dd459749ef86fe0dc456749d78e761cf46bc49d18d8a3ca24e2c1850232060a4bfc97f2bc22b8a4cdc55d276120062bb84fd0aee20040a049838e7a1ce46c549699bee169c6f5471b8d6e1c6a294c5291ac9259606983a904c60f140ed87158e2a1e3a4acd5d115dd24ce39e95e492331e1c17a461f8e72187a48bc37d06e6328a420c4cd28c9205e77885511e351fc6af18cf687030e0460d47ad9b9637ac7bf8df68f53485c9f647918f220dcc1b88bde8f232ff41be8c788eff36242a88d7683bb07840ee853e8e371acc06886810b6f16dc651837317e11b9660188432ed62f8a36fc101142d19de02e80388ccb0e041ba8be08cb715dc9e5465987de391211bc759046d188e1be95f08c3f1cec39e8d7a8c2f056c21545fb88b64e3209dc13b278117e6094826a8bab323c1b88d5884d72fdc1b98ca88137116c135809b1f6d0ed6bbd83b48b9727ac20745c98ec20ad22e2c2ed0e2d16de1b8837d1821168e590837d167d146e0bb83c283375fac99a87888037006ca58819b0a36168c1b78b2f0d0632a22d1cb310d06330228dc3772e05146602c805d037d145e3d4859c88572fcc1b98ca482b70df41b88c1282530df4501401b82b61a0c094819b003647ac66b401b80361aec0ad86830252066c8f5862282b7100400d4129833604a40ad842a82af145c28c867702ae2f0a28cc9d11789145e341867b1e2e154477744b78aee13ea254c0e501a60bea215c19b0252083433b93dc88031aec068420d89522d120adc68313e104a60cd801b096e04a420184010aee114a094c19b0036) (ReplayFast.packedGroup 6 0x238c60a4b7d8d66280c5494adf86fa48f2549c6bb15261acc39e86650e362b7c1d88cd716262df45f24adf84661992549c6bb0d5a08d4359873d0e362a4c56f826b16a210ac3a98147171a51ac25d8903120a2f3c3d388b705b2292c0374adf846a2b7c3b289030bf21ea43d392532ca22fba549c6b30d5a08d439e871b17122a4c5c7c5490c0d2a4e38d876311fa2274440866529362a4c5c6cbe706e63262549cb8b0f962a4a5c5cbed06e6327a5c4c0bd046a1ea4471826a970f33ec4718cfe8f97594c3e5917896ef345c4718d1a95bf2f9c675925319dd2a1e0ba8ade828f051c5f746658cca0dc41be837f0d762a1a332c6bb0cc92dce1bf8ab986e22ae25b6cc87191e31fc645823516ee32125b3cb5112a2339a5a2cd2316a2347a5a0cb35168a08d449b8b4096bf0dc453d4b13ac92333a4b3c9670cc9143669a8d171a16323c30784cf0a1a32a254cc1712ab50e0654c838115b12a661b9837515311f36226802285b706ec0df805916250b5e16b82da8c4f22f4440889d0f9900c62e69198805f00bc01886269643034c8174a8f8ac24ec218ec31d1ef50b5e16b8e6d05ae2dca467c8cf28d92a365488a8f00522a324f3cb830ea62c8437a8b5d13ce19025aec5dd0b2e459c0754b218f121e2c2ed859722ce230a56ec203268d257e85481a50e521e143c085a121d2444c4af81b7057240dc7e280f12505285e50b8adc8de31bcc37880ea96372c845d34a17942e0dcc58d4add96da2d7c5b38b6515ba2d725b4cf190cf23c7a59dcdff16a2380217fc05905fd2c8648288b712061e9c5d7806f172d133644e826f167614342668b6917562e942c3938e8f9b2da43e68bbf173244445de4b1b96422c5c58c830d16352dae2e887270f0a0f144228ad1004a50525b4cba3175a2e5c7bf8ba496c72dac5b48b5d16ca2d8c5bbc60f16ed2d865b58b6916ba2db45af8b6316c2116c2a6938e970b2d7c5b2839916b92e0e1d3978a8ca7187437686532dbd0c8e39e830906452e067018dd11c1a0dac6f04b778d86116c25d888296eb355c6a88d4b126e35525b9c2d9185d2d6e5b78e210cfe383a2a0cdd70a82371250bc73b142d2d6638d8d8d1aea36141b58d70967718343078bca84df2eb45e68b9d17aa09bc5dc49858e362cec6ef48278c1e26144134b519eda57ac29d4b0d9bbe382c6e78e1304de37ba581cb6d16ca2dac5b4893716b913362668bb495f7132c2a5968a882f2bec3b188fd082e13341f488f30c16373220bcddd082e375a57dcdd91bce0c346e34417899e105a4bcc45b0b4e25e2491cb0d15f6152c58148a392460f12072c0e501ce0ea44514b29837e2ca40dd4b4389ba56e240ad6e5102913862708b42969f5d4489181db0f1d2ce62ee9730889f113c011432f865e15342a88de89653016c5894b238a5a4f7a589c1bf016a034c8914af781d245ba570c0d501ae1c0256fcfc3037d0aee72d82bb0726353c6cd4add8cfa0daa4e8c6c313a12ab6265968a95575f141514547a17a424412990628a7b151c0b5853c92bf440c4af90a895533b4473e84bb1d690c767a0831d1ed52a9e01196c8953f2a7c322864721a12a7e83c86432109096654f95131eae09648284a9fa0e22b748204a7794ee2c943078b2294ef2ca458d8b1316222c6430f8a770ec5104e02f841294eb03c48e64289a07a3ecc144906c938b29f453a843c92bf1a3c88943b5938a0ed41df4293852658ea1dac18312be4f7a166c2cd07692a2ea48946c800f00fc01e8006950703dc0f745b38d8a16ca384c70922264304385910694fb4f54a1695da94eb03a490549c785821bf24c2c38528f640d24a6d0d1210a191c86f4921a6f6124a251c4a304b5243eab48e88881704fc20548db8e761cdcb7145738046336a119d17f046502f605e857318f60dc46a348b59a9a35446a9836b1a9515ce1bb856786de31e2269c17702d201ce26e875500e5116638f84f2817b02f457543f188b21e921bdc4bb04b64c0c34c8713138e0ab40e491d0861b15341f44189926a3d7a05ec0bd0dc904ce2b0890e817b1af405e8189061a04cca5c85670e7a1c6c6188c2d06f61d92099c30d1512062418680bd0ace1cf438d94b90c021694099876511f63bac4a68c30826747ac359917f0e7a307c0998c28861b1aec38d80bd03120c3439e876511fa134c35b8567268a2a2c1bb873d0eca23ec77583f119de569467543f18e7a1d9447d8eeb11fa22f488883f12b4a34b2269c8bd22fe2dca1f8c73d0eca23f445e91112d490c360c480bd0e7a1c6c18691eb0d661d942b393451c6a38e41bdc8fb1dd6236cb33430d83120c348f58e24861b0624186873d0e3647ac71781338266507a186c189017a156c1f5917f0e364394269418983122a240c48a75017a45fc6108551184d0626553827f14ea02f438d88b503120dec1bb836f1556154456f830d0d762ab2186c73d0eca23f446988bd124218a4306941f28da2a0c1f883ed06190626553818909a71aec59c4189954e29d4570855115be152438d873d0eca23f4269941f07d64f2c0c444d386e24bf20c4c8b507da22f4a36804d04fe29f4469889d153e261465b845b0ae6134c0c49126954f29d405e917f154e0ddc1b78c9b0aa23282553ca75017a45fc38d86bb0e7a55bc3b2860d11fa22f45538551047638f2553ccb3284e)))) (q (q (ReplayFast.packedGroup 6 0x372a45fc07504ce054445f840b92f6102a45fcbbb246223f445e804d04ce09fc1db88bf0ab6236c1f885a291b7236c5d688e3175d236e1b8821b28da377a45fcbbb009a05442ad83711c1a238c7054485a46223f439b83f106e22e14a138dde80eb48c448288b712061e9c47e88bd009a0edc0a88485177601d44f7837f06e2454c3a0892b14f62b1410d863304a20fac096892706f6153c5478ac88f4b0fc456345a38b4616c61b8821b0b5351b46e745a3a46223ec77589030f4e1cdc5cf8b9d128625049e796752c6e1b14497456f87d604b44ff8af287e322f41f84485977601340a889f900eb27bc03a83e986e20dfc5624075a46223f445e837f06e21d045638a7b090a0fbc3d2404d809a099c0a88d31169233bc340807507d2349c1b58cff034a26fc4e183b722fe236c68787650a9e240c48287a7116e1adc1bd8d4287d301d402681511a622d243408cef1a62202467f838387de2e3c1c14075809a2adc1ba8cac809b1c6c2d1826704fe48c447e8903117a234c3d38b1917760fa42ad8235237251b4026856f09d216c46718ceb2c6e1b142d480752dad16c691888fd117a46e41f588d30c1a240c3d38b372c5e335a2b7d23111fa22f4a3688fb1dd6240c3d388d30e6e2ed459a898f19c633ac10985b12c6e0cd436293cf2cea0754387835f2f45156e358826687d32eec13385a3246223f444e88bd07d22e1c35882352372238c1f58cd70ab615bc45f8d0b279616947bf8b7687d3099c5dd83e919d52e1e91888fd117a1ac411a9111170d2eee35b8266976b44445d9965119e52ece691836b19f52e9e1b5915296331adc3588b1904692cde3628a609633238c3a04aa395460dd464c45a38e36168a58bd651090d2c3e6fe96511c15168e13381510d6e34b41f4c8e3090d099e13387a887330fbcad683e884cf2c641cc826712ce0df41b885a31809099e1cc8b19122e2c3c4b382670b462cca133c967003648c447e88bd0e6e0864a379597225a08d430486ab0b46006c6698cd70eb60b64b278ff904cd2c3e5f289670b4715dc5d343999632006c91888fd122e05441cc837d162e006c1be923111fa22f41b8821b0c6630241f78c068733006c91888fd117a1cdc58785a317662cd41cc8b369767006c91888fd06e622f4a418c9b07de2e322d1cb0f003648c447e85a3043247ac5dd4b0f803648c447e88bd0e6e2f9c5f48b0f176647ac1cc491782a2462c0a8891696331c6c58c4b2b86fa0dcc6564b1982a22c644b3917f027e58b47e181bb27c205f42bb85c896332c640a88b2b18e22ed4b5c96cd06d65a9a5dacc6b189e0dac62c4b2b82a22c642db8b2b06fa2e341be8737246223f41b988bd0732326a595c151246223f445e87372e3e0e64a8f8be687330e641f78a390c652c665da815113f22cac2d1d23111fa168c58b837d166e2cd45c795fe962f22f458b8b0f16320fc61f783f08f4b1c7c3d24bb593f22ed40a88c7117822efca4196b907de5b325e0d1eb188d2efe4608903177b1d941be9140977722f41be833f0c652ed64fc8151246223f445e8bb5122e0df4a4191eb067d2ed68c5923111fa47ac5da4bb987de18ca5dac8bd186a30cc5d9c3ef0c66086c5f249eb93d613fc2084bab85924d4a525c2ad2db9289e51c8a4b0aa2289c1be8b18949728e410c821b14952e8e7a68b759f862a4e0b981be8bb31764acc4a89a46e533a17bc1c705ed243e8bf8a8891f315a48c945178b8e145a139c16304e5028607a80a082a31aec0a844ff827a23e20a8c1510dc90e8626a856109fd08ce1b88db482a308cc35681510cca0e8430a965704721d6c35d94af045a1954a2d83f90ad2298c22b43a182a20e84381c3b10cc90e8635d86b3046605448f586ad0e36243c1d08a9317121c0a549c3550ad62dd404282fb078d243ea58891d121e0b3c5c48ba2921f0d54b86919b2ac9054611994b10d762a4c2a481510d66181c35682330e362e9c3b0890f1d0e238c74641518d7605425d3c355027e58b47e18184952708cca5886bb15252e9670f823495271acc3568a93059e1c6c5d1c5f90f525b4c56fcadf04692e1e5c382348cab0c3c32a4b9b89aa15843ae815f2d111c0ea5887030ec61f2e48187a70f9617e2549ca93078d24f61d2893c9733175c8c74b9782be05fa5c4c32f06e629325bac35513752a4e1aa8232944b54ecb2845d58baa2db41b88b7484671aec11987908f971f2c1b8837d2e3a056c60a8937180d1f2e11a8147171a24dc21542338d7608cc06843979a2e33ac67d87cb046908ce3328a93144a08cc1cb86bb07620df4b8e854f22fe30da1cbc2330d5a1acc549871b0d761cf43b18905116e240c3d3837d0bf248f4b8e8b51072e2e5ca8f43978e7a1d8c48187a71712313c1cb8c06846719941198a2497270dc47014a258d7628925bec371065d2896549871b0d5a28945be837106fa5c74604855117252df635985f8944b2df433286ad15260df438d8b8f0e7a1d8c47e8881113a48f4512951f0f962e461b88c0c96fb2a4c1be8b7d0d661ab4549871b0bf22e4c2a48a4d14621ab438d8a930d661cf42fc946b172248f25c9c73d247a2d443b18903120a1e9c45b8b932a3e5c745cbc15b172b1d4c0374b938e7a1d8c5c8d51f12061e9cb8e8b89aca21ea25beca9306fa1ab4a4d8a930e362df405e83710f52) (q (ReplayFast.packedGroup 6 0x24e4555421d809a1c6c03a801d02b6028ca4d86b122be0b2430f821d09ae0c343b289030f4e2c0c1b88b4116790c366c08f4d02f245f2137c0a52c590876026915f01460b240ad81510e3601d400e947329361ac410e86250bb61e24394859d08aa56fc234830d041a0f94137938f27b90c366c08f4d048305e44b184490045087606b80a52b220f1c151974302ee05cc09e8037087e105422740a3803a056c0a8804d0e3601d41e282cf05de0ba410e82410d82099c1b2839f0ea60cc4186871b01461cf445a8b59074617841b88c828747274c4e689d500ca2722051c71b01450e7e10e804d02a21c6c03a815b003a0f14174824104ce1b041678f27061a1cd40514365863e0cc437a85dd124a1a5218fc6fd1e4e12bc25a87290b39099e303857d004509060ad821d009a1c6c1e282cf0f161cd43a98241041a1f3c91386c327b9090602681510e3601d400e83c504ce09043c5875302b61e3c2d2873526ae087416782f5061b0a7cb1642f58e361d9447e8903113a1e9c2ea82f506e20c0c1978b0d082e1eb217ac2350a1a2d9c5a242678f161ca43c785dd0bb65de434a4241a8b6174a10ec6b10039028e3e78b8106e215e4696401d82b6054435f801d02b6013438d80750dda1bcc4e080a3073e0ef45ba83a28147007402686ed1382056c0a886f30d821c6c03a83c5059e0bec082962d014608743c8873d0f9e2e041b88266843b2acc3e78b268147181c28d81be803b056c0a886bf0ec201340a8871b00ea056c051821d003a0c341d482410bca58fc1b280d1078e0b245d14241809a1c6c03a815b0146087400e83a705ea090406842f58c3a194cb6f8ffd1291090616482f5063d00763b08151009a1c6c03a815b01460874186801d0f121d54120439f81a20c7e1648bab233e3602120c2c901a2054438d80750b6e090410d905905eb0ef45d142418e3601d40ad81a5076e0bd4b1681471f860902186d1eb056908761e2878b26ae1e3c254963f0bca2daca5a40a382b6054435f8151009a1c6c03a815b293608742db915f034a0edc05187850ac60bd41be8a17149a086c1b89541140615046048c070e320c3217acc830eca240c48287a7116e15e42ad8373130225f41978ca106f63262051c95d003a1e24b7c82c90e521cac393859d0d3e11ac10788c308da028c09e81be843b01340a8871b00ea056ca4d83c50f161d4c393878f22be0f0c10e817302ee2054011421d837e06ec42282210d51056e02694b10d6e0874026871b00ea0c7c36086e10dc6245c17a861f0f2203443b2815b120608d421588cb128d0bd637085a30dc62494374871b073e034c8bf85650b62562c068893305e9168e37086e3124a1ba438d812b0aca0bb43c18787078e0fb430f80d102b60bd21f6c7e309ba28c4adf8818863f08740a8871b00ea1aac18f89170b4617141be83712e3a30547d683ec8b8b320c11a860d0f222e340a380d12bfa2f845f58bed061225e22d1c71b22fe168c2d8c37d06e25c74603836b1811168e11a855b0f225afc068431f809a054438d8075043a1aac8af85b7063e12dc068456389ae1e8c4f5881a896f086c1be83712e3a30541f6c41b18150c7e11a80d1190657f42ad87a300450bd611a879108561d94afe890311f62f844658833104d0876026871b00ea0874a2d89190c050876a2d82f50752180c2e885c480eb0134a588074842737f4706825b1b9501d62d1807516e6259c32f807504361cf433e40758ac601342d880750cbe1a0411a860d02a21cf43b2941f225a23f448188fb117e0fac8a98741043a084c44e8aa30f4e20cc552825b12a20fb436486c705be094c01184b7070a0c8418f872306121f84893865b193d12de02681510b6201d432f876515461a0411a802312061e9c3a0915304b61b0445f8aa5283e0fac3c58729096d22fe5d38aa28af32ecc675406f8aa201ba03ac5a312ce197c03a821b0af219f63b288fd117a51b43588ad28af31cf45b94075809a16c432f867d0d820544340823500ea37c46418765283e23f4481874111a61e9cb6b870f08f62a8a03ac0750e7a158e63c8375153501d63b288fd117a2a9403a80230ac615e2340c6b112cd19f6026896724c2320c32f876511fa22f435882350af201d44fc8aa480eb1834888807518fe0c2464c465f82a2182e4f791308ba71e3c2e885d30d29168e2d189f08b631adc4b345a386fe2d7a0adc21b2442056a2adcbef17ce0dac5f442f585ea1e3a1c1cbdf17c22fcc5f58be90612182c03a426797ee323c69a865f2bcd01d62a68b08809b099c03a804d0cfa1a0435b820c809b05441338075009a1adc23b8683249501d6026815100ea156c1c185b10b462684b88821b06e22e94703841b22fe37d22d1c38300ea013445f85a288173c741b58ef2870716c41c181510816099a1c1c5a300ea01346ea83710706379245fcdd506e2381c1b58de48b6301d4026837f06e22b622d1c075009a05444d04075809a099c13f83b702a248c447e88bd00ea2eec45f855b11b6249c2d885a32462240c3d388fd117a121425d9651244e0dc410d863304a20fac0968503277615244f98df88b6348c447e88bd041a238c24285b0924f48c447e88bd17260dc45b28ae51c01236e92588db2462240c3d38371161d238e91888fd117a0dc41068dbd04365aec31948db86e2) (ReplayFast.packedGroup 6 0xbd630687692a820d8c3628bfa85df3d340bc9067212e094c86040ad827a02b2173cb7d13290996314826485bf1abc12042af8d6a09061408629003a0aa412082a12c59090616f8629003a0844191824106da0abc173837112020d943148b81116a1cf489694210c1a0fbc6ef42e78a921d845118e85132a488439e87f1225a4ffc0d0860d08de194c11a42af8c52007410882a922560c341b882af0d62373a157c24105be1da447e801d04220c3445e93e506e2241445b89030f4e22041b6839905de37745ca8dda8483007410883390a920bd412082e7050244b48bf82ae85cf1c643b288fd04a22dfcbc6424185ea0ce41b6837106ca240400e82110482183424282e684834c3c120436d971e0ce217ac01d04224504896860d05e90d9631483478d620aa219cc01d04221da447e88bd0c660ce41f582810c522b0219cc01d042218a4154876911fa0c34aa0871906e222f4a3686b113090c8e01b940c861b0074108876911fa22f4a3682f58c52121c15442ef8c520dc45c042e788163b8216fc6b70c520aa6112801c850f36243bf854f1ade4c646bf428192ce1af4014426f90924b2a134d23111fa22f41be82350c1a51b413587370d8a0a02132d1eb0b9100a63148028848344b4aa0873d0efd00a6120802907d1090655180298e3600a41bf8029046208441ba8241225a1834132823484831cf463c40298e360a1c118821116e61cf4014912d0c1a2b4a014c23104220a1c01482a904d22dcc39e837d0eca23f4128978d025a0fac9dd85c9133609bc358824084d308c410882df0e7a09a43b2912d11fa1834128856f2f190b7e1088abf1be22aec39d82df28462af216fc6b10c450aa655c873d0eca1e9447e42878e362a6c39e823104221a0454e40298e6e08c410882690e3648c489688fd0e3e183445e882d113a08d455e86332b520fc41f5812d15f22bcc9dd899b13fe2c145808b0b005211eca49426f8d6e0892134c23104cb1ac411242598b6a545a124c3ef09e509065488a8d09762a52118c01d225d0876679865b1a210836583837f1a39061e47e890311a61e9c530415d82ba17620a3d71d028d05f633a879a82b7188432a40a385ce204a03ac0ff241901ae1e68aee809b1ba42b240318386099200ec04d2962013438d8075003a028c035803102fa0ef41778787034a1dd41db8585061a125486e902921ae07242fa857b056101ae051804d00621e1c3c183a7003a1c6c03a947300d61bb437a8625025e02941378365037e0a8c55583ed0c0604b40bb817313b613240ad8f4d07c9056e0ad804d0e361da412c88fd2b122c6a035c151009a1c6c03a801d0ec251cc05180310f0e1e0c1d4838504fe056c1db89c1030e0d9432086f1095e180c10e90dd216e420c6c090d521ae01ac154820d16c6023c1b8891b06462db210ec0a3009a00c43c381510e3601d43c1801d0ec251cc0ad818706ca190430183a90de212cc4e081a5076e0ce410e861f0eca23f448183470f4e17541cf83a2843b0874bc982b4843b05b40bc853e830f1e1c1d386b10dfa12bc259859d252a138c1e38241056a113427f841480631c6c03a801d01460874018817d853e0a5a032c755050d00c60a8804d0e3601d400e80a3043a0ea419c8151009a1c6c03a801d28e6028c10e83650c4a0bd40d0839d00ca00c41e340658e7a320c1b888b48063028c0a8804d0e3601d400e82f5074e51cc10e83650c4a1d4ca5486b1073a068401885a50eca019447e83e50c4d00c6018824880cb0544026871b02b601d400e9473014608741b2862505ea06841ce876511fa227444086b1052e02ac04c94a9096259ec2d28753092a2bd430486eb02720a440dd818703460e5c134823504620194642845b18fd01960a8871b0eca23f444e826911f620cc0be817900c909a61b8832f0855019641d88bd02a201341c2871b046a0194184832106da08c434787cf04a651b44ac906884632274436858f19c24e34688417d82a2013438d876511f620cc47e889d10760e1403a81a5076e3cf4134817d0a9210ac11a841700ca1f3c118832305be07148e7442b86e24ad43d68984882f0e1411a806506120c841b6868f10d5019664f8c9b1946019464c439797023b9c1b8839685eb087402680a302a21c6c03a801d07520bd419cd62d027e460c055975115865bf401a85770822140217ac0a30592056c0a8804d0e3601d400e821d0d6251cc1b286250672105c2d285df0962187c3b288fd12060d1c3d385d5074636047a682f50a8e05b40bc82d30e161c2487e903906ce401220bc21d02a2013438d807501460074a3983650c4a056c16483390d6206941db87890e6a1d543b288fd12061e9c2ea834707460e7c6c043a396c20f94266439f8eca241445b89030f4e05447a6816d02f225b41cf837106060cbc20b8b3b12d2443a1cfc235168a2d444d787f106f6339a1a3cb811c360dc42864339834a17bc1e385d10c0247ac0b88acf02f2103419c905f1ff63df41a3903086cb029414bc1bd037e046cba8421d809a028c1d4801d0e3601d48af86b10f2a059410e82ef052e52a42ed830da8b6189214bc3bd04fe0694164892512da40a482c908321be3fcc31682b7038a125414b829f21423f04046804701e249ea10ec04d0e3601d405183a7003a51cc10e87532952176c31296fb014a))) (q (ReplayFast.packedGroup 6 0x421483689550d4a11e48aa80f312d640f47e7811f03fe19da063c43920f6031c83e849b01da035c80e882b0f5e1ed43dc88a50ff621f425f84c508f212042a290770b0a16ec2de85050da227649bd9085269241fc2cd848b0352402a21cd07d0936187c43b88750f6621943de843920de041408385a31f6510e683e82ab055a0a9c83a908520da189c7d9847d01e640f40ff858920ee01843178f5f087215ec80e458992e625dc2c28589034a2c54805443981ae033c1ec8443007210e48a686572e0918be43488228c4f040c7af8623918e420a30fd07d01da12fc23e8fb3020a00348374609a0fa420424d80011f66040c082906f001a3d7c80e907d01da1806033887710e61ecc016800300f5177e006907c800341f4840849b01da035c04480011fc601a40e988b90fa221cc45784bf08f2120423e907720f615142c285bb0a0a14242e9d37b20fd0006000901c801b5c548414001811241f4840849b01aa174c28285df109200b40338001001a3d7c083906f0c0241ec23e80a108c209fc14782850d1640f49ca906c8c03019c7af8085228d177e83e80ed0f5e21cc25f848108fa41dc83d91470886284c7af45d3a1020724044907d093603b42ef88b92d5221cc2c284bf08f211f42e945df80ce3d7c0428a0f142a14ac30245d99f9e17562da907a8ba7151483d45d1835e474cbcc45cf8f9207142e6c16f1fc517164b581751f9d16fe16a81ee8b6b06940d4900b023655722d8d2a720e9168e4158f5e8b1f16640d1457b92d63f3a07cc8730fea03e42fb81ef05ba293a22cc631110e1162026c965009915e607b92e6842f2e8467682171899159628385648adf16b492d88e48acb17a442e884d0aad129e2cc8948835b06b4022810f011601b425382ad019a1f243f787bd0322027c2c2847908dd158e04693208ab703dc92684cc8a8f266419445418e0e130229ec7f70fd61fe48f881150396064428285218b0a178a117d0d71f8242dc82c828f045d14362868c4a8a3714641114511844a1abc00e450d8a1a3124b088bf88a1b2f446248c6e89fb574c7d844f384220072271c71b261d13862708cca86431d0c41b832089c30dc46d844db8e3659d2003c00700f50bae17589228403080431744d3adea2d1a266c0f7010112de23d8997079a4e72252c0ff2abd1216036808f093e216a236c11924fe1b3a235cc55175233d2234c6b50d6e18a4112801d0dc9113e9e084fd0a06136c594443f86ee086c5bd442b815a02f21ebc21907ad105e1f7867f0b7d102e44f843687db14d4297820287d3120489b835087cb125c23d8910876b1f7442b8513094a4d9caa943a3808601ec84780f720410e7e2e68202873b0a7417c439996962d3217ad079094a420204ac0952b0e29ca0b1c40707f2058c22b42738aea4632125c72d0c321d742b482730071058e0b182f50e8e092a1cbc813084e050217ac75d05e90e0e11b8245085e5adcade85cf08ad0dd683980ea86db183c97543658d7205421b1d1292df90ce662b8131152d086610d821917c90c3611a821b0619032e0658b1d04322fb2186c235043e2c9217ac3112ec10b7ea678474855f26dc655837f15ad0a1e1438bf906e632aa143c37d0a2108260af94dd074a466cb868209209e3f4a134c719240909960af89bb149205fa120c15f085e0b0cad384dd0412562c4dc4139833204e40dd40ad8e360a0412080ad231202b4140880904821abc12086b504820abc143826515be1ea41348a090d8a0d8a132c281048202b409f889b04c90abe14080ad04820abc1e286b509520992157c281015a09041d48265827e58b40dd84912dfa1402056c2410d7a02b20b4c4b109661e3a056c281055e02b41e382f512ba0ea413282410d5e0b7c0df81bd02d204e40b98177224601cc5c4830d11460bbe2ed86f529510b7e12086af05020abc17a895d07520e9c31480a70922123c46182df06720d940dd42df855e0bd41408241014e230c24784910d6a1abc05683c712ba099416f81b717120bbc2ed830d13ce1672177c265055e0bd412086b517120a0405380ad078e1abc24888c305be4f841b68495045a18a411283b72ea200cca0090372152400c83390c105de25b407e81c513c90db63b0854902f2160c226842d06190b7e1408629037627d4096817305be17e438484b3089d02b615782f5050209049aa91670752029c0df811b22461ad4b1f86af0c5202b43aa85d709ba457c29e89c7085e1722056c281048202b415782f526aa459c1d480a7037e046c891812d020e1ad4b1f86af077a0b3c4ae83a704ca0ed416f830d0ed21d4c37589030bf21e9caa186c129522d742cc892120210d963aa85e10da614f4396873106ca059c290844e86cb56642e443398fc6068446b93fb09c10bd61578265050209041e282f5014e1abc35a82fb17060b049ab830d07ca12dc4ca430d861a0df4068912b04690c3630f876114ee12dc1c140d18432034217ac28104820abc1e1862904ca08941e282cf037e06f4096851b02721abcbad86b50952448c26982df0ed2240c3d385f90e221b043c7878b0b32257c8334287a4621da43b2873d050d0abe12086bd055d0b7e77383e527d62652157c2df055e2b7c2fc82f5070a411c3d442f584ca0b7c15785f915be1d8417a830d11fa48c45de8c76861b18a445e8a2728d9) (q (ReplayFast.packedGroup 6 0x1e1cb6d957d08a6451a172c49720f507a680e803b1ebe00f4018907f001a41f42fb90cd0f621ed43dc87bd0ff621f434d900b05ca41dc189847908fa07a2189d07d01da034c4b5809f097e3f3c24b85d485cb00ec7af803120fe00f486687b910fa1ec43de907d0bee0034069848112ee0f944b585d883db16d47e7403b806241fc006907d01da034c0818fb3203a17dc01d9077090207b40d281af03523f3c80585b505ca09be83d8585092e09bc4b941ed82063ecc83e803b20ee1204018907f203a17dc07689770f821f143fd887d097e03244ef403b807641e4083906f001a41f406b83d908865ce421b852f21064d243868717084900ee0818fb301124074083906f006241fc006907d01da00ec83b831308f211f483d83db1482129c2c2900b0352070c0f684d103223f3c08a828a83db126403685f70fe61fbc3f4887d019a1fd447482d503d90c4e83e8499203a040c7d9803120fe003433d887710ea47f443287bd12d63f3c0d68009083a0bce285828b82ce3f8a0d6c1031f6640744b58fcf01da034c04f82f3034a06a42c2814b85ca402a01dd01d02063ecc83e84810cf621dc8fe884f0b5607e47f181671f9d00c6006907d01da00c483c806d0932052c7d983e9020e41bc80e803b20ee120402481ad20ea420c386846710ee21d48fe88650f7a217c1a882f30a0a2a7c2c28662835b4074083906f011209543dd85c480770fa480e810720de052c7d9808920fa00c483c849900da003407680d700aa111c01d847908fa41ec1ed8a41094e103c2c2900b09f2070c7e784d1035a1fbc84280cd05160c4a01dc3e9020e41bc0a58fb320fa00c483c849901da00ec81e80f30f8a21f401b84c080770fa4223814b1f6600c483c800d087200ec31c80228077407483e849901da00ec2f784bf10ea1ef42e24439888e015429285270a3a49fc1a787330c6e4c2c2c9960f05690fa6006803120f2052c80e81939f663d7c01e907d093203b40f381a30f7e1fb43fc886710ee06cc83b8193097e1a6c23c847d0713402c0f4ca4320f5064e83e80ed0bde2c842c282f308fa41ec2cc900b0352070c0f4836f03250bce07680d312d6027c43085d8836706cc4ba414b820604147af906f0c4641f4006803120f2040c7af901d03460414837849901da035c3d787b70f72218c414887d029613142f790832696242c83a80c30eea1e1c8428a9f0db5068e282852707763f8a0a5c10520de052601b907c81730e141dc8255077e2812054c10307d64074082906f20fa035c06980cf210611349a5870d084a13bc05c4031801a41f440e852320ee420c0188fb3020604147af934b20de4da438687b7029622ac83d89d90c7a1c6c344403181ae0034841881d20ee148c83e80ed090202a48378107203a3d7c1f480c7210a00c44ec968f20f61e044cb87050bcd031e24e8540806341dc83e84810132420c00680ed01a64d2432e80c720f6124c24b84bf0bde00ec590945d0f0e16142cb871b0696402c76b8a111ae600c40a48fe2818f287c35796ec8153003483e809901ae420c29182cf0e1a02a4222810881534f541c484250cba1c5a006d07d21020034013c5f52039003684080c720f200347d9901d011201b483e849b01da0724013807510b6079c7af8107006e41ba013c02720fa126c0548f5f020e41bc153906d0bbe21dc43a91fd10ca1ef421c907b07a611f427a82f308be144c805858503463f8a21cd07d051603cc81e81ff1b510a2e23c848112aa0f6c83b40a9804e41f424d80ed007a079c3df8877097e11e423e848120f641dc1ed895520da0a2c0d9809c804f41f424d80ed210a009c83781071ebe02a412fd07b08fa0fa425f40a9a10a009c83781071ebe4074036907d0152097c48683e983ce21da12fc02720de40740e481071ebe41f424d80ed01ae1b3436883e920ee079c43b88a9097e16f423c858529c1079e3d9882a81533d7c80e808920fa00b43d7882a804f0224036907d055a1c2c03a901c801b031c83c806d210241f4082906f203a003483d808f004e4214156870b00e9009e83d83d3203a041483781031ebe01b483e90810d8202a401390768153126c02183e508f629ac43b887513125bc412f884f10ca0a9c1fa88cf0f41009e83d808f203a0414837806d20fa009c83682a700ea00de3869082804f016c83d901d020a41bc081907d01aa009c01b8299272a1ab4ab940379ebe2994a59903c804f0724036907d093603b43d787b50f72009c3fd887d0b7e1312006d01d03920414837806d20fa126c076800d0f5e1ee43d9885710fa1a8c05484bf020241b41e4847912aa4212006c10520de41f424d80370019047e00490cc815341f4082906f0202421424d80ed097e11e472c84c50e0a40740e481031ebe035c069841d11c21414289863d1fc64b74570906d0eea232444b85bd0b0a4e8c2378733006a1d5c0b24037a03a040c7af907d01da1804082906f01ae0ab4153908520da1a940548471006e36a2054c10520de0a9c83682ad210a040c7af80a920f9031e83e90810936182421c907b07c2031c7d98103020a3d7c83782ad054e177c842906d10ee25543d980a9815212342d7907714ca079a063d08120fa126c06387bf0f8a1ecc43e85df20de041c2d140c7a102182421c907b07c2033c0638f5f020e41bc80e82ad054e) (ReplayFast.packedGroup 6 0x161434b8191022a3f8a00cc1a5002641dc0068003203a0374395873120fa03b406a80191ebe019c1d189750f663ecc08280a9014a029c8378a45299641b483d84970d4500660d2801320ee0034001901d01ba41f40768107020641bc7d9848112ee1f043e287fb10fa26a484285470b61004e0068003203a037483e80ed00323d7c083810300aa41bc7d98089008e41fc40e844720f201b424c8123030a05d47e78045002602743dd80b9117241d415683292109061680e80191ebe01540818fb3008e41fc0918447103a041c006872f0e5604ec841866b0d4e2bc42128a9f0d56539209dd06f203a41d41df8ada824706940d481af20163f3c27c91d8808f00647af81031f66003480e80d3008e06940d48f4f2015011e00c8f5f02063ecc0068003203a037483e89df0ffa21f4091804707b20f6c83c907b08fa19ea091d07d203a003400180dd0bee00647af81031f66041c837801314cd042e23e83db20f503760e381c520ea01f634b8fe2808f040c7d9800d0e561cc40678047008a40f47e7811d100d006603b807d0032060a064c1af03d901fe336900a8033407403e8fe3038a01dc033800d20fa03b440e90790932064c082906f01921ecc351906d041601fc047808b20f6402c093801880ff003403b901d103a41e40c9810520de019c03e8fe3038a41f424c80ed01921ecc351906d0416000c39880d300fe41d403c9085108e229c09394c301b9032603b803680ff01dc80e881d20f2064c082906f20fa126403382550f5e00da03ec07700ce4074001800d20fa03b406986970246059483a830f00fa3f3c0c2803f103a01ec83c87af0932064c082801920de41ec047825480fb003400180d302460594187869720ea407483e80cf00be05aca66856920fe41ec047849700fa0694a0983f707f604ec553407d838e41f452a89df01f21fe483781e7020a3eca01dc5850191004e006872b0e62035403f4003801a41f4282800320ee004c7af908f0f5e1ed43dc88570fba1fec43e885f20f2148c29b907f1fc600ec0e5907520160744093807d203903264b9907a80fb17dc50d83e5034a25c483d4013800641dc282907d01da040c0098fb3203a41e4291853720fe3f8c2fb81c50ba23f3c028807d0f7e1f048f888950ff6072c2a983b3201613a40d291d880fb41f44bb81a5035255c48054013800641dc0818fb3009241f4240850510be216443287bd0359000e282907d0006032424c849720f241ec40e8537210641fc7f18013069201f483a83d920fa041c221906f077e4074b9c83b90e1a0cb48ce8e3480fb01f480e407f84fe0a14522906c80fb3d7c83e85f7006e1ebc3da87dd0ff623b40e58a1b0216278c80540379ebe20ac2668fb3020a4d2a009d07d0006126483c85371fc6207483f849d210a420c28280ed00fe3d7c01d901d0fce47c42fb88990ff2155ca9a801b08b9000e282907d000601f483f85230a4e3f8c0098f5f006e4072009d079001a1cac07680d701aa041c837901d038a004c15682a7210a41b43c3820b04ea1adc5ec407d800601f403fc549001a1cac398907d019e041c02a906f203a17dc03f854307b2110c2b49739235618f43ba87870dbe421203fd01d02063ecc083906f00aa1414006872b0e6241f406781230a6e41e404281671f9e06bc022909520f60f6c2e3880704160e6c1518607187501f60018505001a41f40698f5f203a17dc03e8fe3067a048c29b8a5f20f2017c51687fb109a154c274807f0386402ca6f93fa80ff4b844ef407da0fa40742fb80ed038a147c01dd01d038a1414006907d01da527c47681cb0632001480589fb076e00c2001d01d20ea141407681c700763d7c083906f077e0aac001907f0a46149c83c80131fc5000e01d8f5f020e41bc1dc82ab038e000c7d9907d0bee022453a97cd140100ee0e380031f660224282907d01da019c01e803720fe17dc01890cd0f5e1ed43ee88b90ff60e3434d8a1b02a6402c0d2935d1fc5000e83e80ed020604147af906f203a0ee40e3803720fe294c018800301f100de29181a320f100c62fb8834801b41f400681e91f660c4c83b807d0062127424c8497210a41e483d852f0a6a1234a5d403183d23ecc018907f00763d7c80e907d0bee0414837807f006e4e6a03fc07d0a0a0c4c83b901d00763d7c006907d019e001401f80411f9e40f403f907907763f8c29c853108d901fe03e850503d23ecc80e810500763d7c00680ed0a6e3f8c9a581c5136101f61899077006241fc01d8f5f03d23ecc80e907d0bee04148378067001a03b406980cf07d241e424c807d210a0ab4385810106ce4e6c4398fe3000600fc0208255117256347e7903d20ea070c08c8345201649fc367859700fd01f683e83e920f212640f48fb3006241fc01d8f5f203a0414837800d00fa4334266800301f210e483a40f980ce071c12a80f880fb41f40f48fb3006241fc80e85f7020a41bc00680ed0f6a1fec21c807d20e910e606b87870c0e030a1f4c31320ee00c483f803b1ebe07a47d9901d20fa17dc082906f001a0f6499a863d21064d2c38688c70f6e1ee441488ab10fa242c3428689020241d400d80ad210a1e1cb6d4313806241fc01d8f5f03d23ecc80e907d0bee0414837800d07d602a41d187b50f721fec43e810107ca421483d85df01922a0c1db83b920ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1d680e80b9019200040ba8f5f00ea03b4b0d86bd05c503b683b907d03663eca064c0b902ea3d7c03a9077034a41f406489751f6503260d28001036e402c131808b038610940ba80ff00023d7c0338043211e28843d787b5076e1fec0f584b9117202ee15282d505fa41ba05cd07f017600a405c8e810002099415a40bba0fe00a405c8e85005202e483f837d0d762a8205cc07520ee000489d80b928aa41f452485e30b0a3d7c84787af109225cc83d84ad0a5a17aa05cd08128aa1d8483f807520ee000480e85f30aca4afc83c843b087a1dbc01280e70ea2021c9ef4075817241e403a80bb20fe0324840850709c1032605d802900ea41fc74080b920f21384179823d164502ee0648479005201d480e816b1fc605d47af80f70b0602e483c907d09320eec28990810176104c01183dd07be0f6c2b6907b0b0a1684357886103b621242f58873096a130484295b72b0502ee83e80bb0b0503260ba8f5f005201d480e816b1fc6160c05c9079081a41f41dd8513210202ee359842521065174386870720de421416084b527de1d345ec4075817241e4282807502ea3d7c0b5901d01763f8a03ac505017241e483f80c91ebe01d423c907d203a126433d887723fa1ecc08f841c80eb02e483c802900025e1c1ed907b00ea13d47d9885d26f206dc3fd901d034a402c0e180d393be41f2064c05f0002021a05dc3bb20f902e6014805f25160f64a9740a9a676060a053c07d20fd028684787b910fa1ed4426855307ca1414050407182ce3d7a014c07120fe41f4014901d0bee08cc667407d8bee4072014c07120fe41f42748001124a04fc014931905c63ecc03e84270282029c42687b510563d7c221881e814f14142a985550be208c41f6908080fb41f4000813f26320b8c7d980f528aa1354841907f09d241e422484510932100c0b3901d1fc60b0c2fb8a6d143a1c1444a807c805304fc841807120fe41f42748001005241e4224845109320ff4201937902ce3ecc80e8fe301ea17dc2858a1d1df62edc44a867f00fb21dc262402980e21dcc09f908300521aec38d84fc805304fc841807120fe41f403e8453279640742fb8029014e1abc8aa40a79006124a014d3610a8a1e3476d8ed9003600a203ec13f210601c483e800107fa13dc1fb937908863ecc7af80f510561ee443e807d13b25fac83d908508fa031a03ecf5f10561ed44268925100241fc27486d5164642042f8855900520832038c57700e211e42b0807c80e341f427c907709d215840ba8f5f0086423c3d8883d00e20fcc83c83cd0143451c83d408d86de502203ec4f920ee41f4274808d20f205d48a38f5f20f6010c847847b079a01f2046c4f920ee41f42748001079604fc0ba82e31ebe3ecc021908f090201f6a8687b080eb429c415403784fe028200cc0f5270e027a009c4810f7e219c43b88df01e626a413f8285207a421483681ff0b5e0b1c13b907b0d165f9a006c4810895000e23e84be800300647d981031ebe019c082906f0006420480e81c920fa17d4000849b001a03b4069803720da004c14c8a65099a1ebc3da87b90ff621f49fd81ef121a402c16a8990806f019c0e485f50936023415388c90d4601d43fd87b303de0b742664013801a035400940198006420480e81c920fa17d424d80ed003212fc43c87fb03d600dc7e7901d0002034c0d281a90295006683e8481003241da01bd07d0006420480e85f5093603b402281af008e41dc00c96b5013d0066000907d01ae11e423e94e120f5004e10582748003000c00687310b0a167c00081a5001a034c7a74001a03a004c7d9907d0006420424d800d01da17d40e4800120ea00dc7f1804720ee0064001908101ae141428985090ba641e2023c4812d6a25da000c0032102072483e85f500263ecc07681eb000642040e4907d0bea022424d80ed0fea1ff4452887d0b7a243425f87750eee1c1423e90852efa41ec352888f000222e401dc06d20f1004e83e80032102126c00680ed020604147af906f203a019c2fa8013006e41d41df83b905560ac43fa80b901764a7c503403783921a5c28280198b7622bc3fe81ea802741f40019081203a17d408180ed1fc60ecc3fc87b3006d000e006907d01da000c80e80dd002641dc0238f5f0746010c3d787b10f6a1fa43de87fb0076402c00c8977144207ac7d985ef020a2c8483785850772064483a811500f900660099077008e3d7c1d187b910fa1ed43fd800d0006407406e907d01da029c7d9810520de006459085ef020207bc84283b90cc641d200cc0a71f66407401d900b034e3f3c006811d002641dc02380a91ebe0e8c3d78849003241f42c2897320f60f84a42827d279500ee0099077008e3d7c1d187af10920064006907d01a6049c0ce89710075029e0099077008e3d7c1d187af1092006480e800d20fa034c0d480c9201641ec093819d00a316144b940478032004c80e800d01a6040c7d98047035206bc8058fcf024e0674028814302ea4f2a023c01320ee41f40818fb30902041c8378019001a000c80e80dd12ee1eec3e287e910fa26a484280470d2e22343318fe316aa402a023c1070032021409d40198032011c08181bc808f006480581a5002641dc0068003203a037483e80ed1ebe0e8c02189750f5e1ed45108fb30fd21fec08281eb20de17bc1dc8b2120ea) (ReplayFast.packedGroup 6 0xb4c81e82ff20dd015e83e804720f2126480e80030bde069407f817500ae41fa023c001008e589c7af404780523ecc80e81b72016070c00185ef034a41f407f81eb0ff21ecc0008a5d24ea40f2018c479091a0b9425f4029800606942f7802920ee00c47af901d20fa00f6077882b007a1ed484087fb163d00c680e907d000600a483b8031000205d483f81a50bde181402390790932015e14581c50766142c00287f4808f110c97d80a8805300a4018c0f1203900a6014907f02ea06947af897520f900a60148fe3006201c480580030bde20ac3da87fb0d364072018c0291fc604640d281d7203a00c423f907b02ce3d7c47b90810b32448a018c049002601c2014c003009206942f78029013e1f043fd83b3203900a6240907c802720ac077924680130a940754003a0fa004c83f807d005241dc009907f20fa01d480e80ff0006110c0b3907921063f8c285849906ce071415280050fea21cca9a88e92e2a0edc382957f20dd001642b87dd083a005c0a74003a0fa407407f8031210200a483b801320fe3d7c00280091f6620ac01e81830f72077c43e85b520f6125c001400981fe0004048961b05c611e4246907b011e125c25f887710ea1ecc43290cd01022974004903d08c2480c14c948720de0d0c07c9074800b3d7c83e901d0062420401490770026069401e8fb3000a060a01ec0ff007a20ac3d887b50f7a1fec04f94110d3611e41c44005834a3d7c0189081002641fc83e8075036e402c0e189df0ff21fdc3d987eb219a00140c88585229e1142018c01320fe41f42f8849b006206940238fe302ce3d7c07d901d0392122c52a87f90ffa1ecc43e882b14ba12fc7d9903d08f20bfc9a540478062069483e801320fe074c28480571ebe011c3ee814f203a001419340578062069483e802920ee01d4221907901e64072018c0312039011e284908301f6126c2f887af10e6224404084c50d06155a018d07d002600a483b8075006241fc7f185090be216940c1844320f214fc84183b5176e22442ab88730d062432018c1c920fa03fc24d801320fe17c401490770002059c7af80670082243425f870508f24de47d98089007a20ac01887af076e02ec0164041839203fc43b88790c021ecc3fd882b010229745418fb305a240f4901906e8053004c83f907d005242042f8849b203a01047f181671ebe423c47b87b9034a21f407689108083072407f849b0be2142402081610b761614023900b022a263452d87e7034a21f407684be808f046c02380ed033a12fc0ec887715c641d48f8839502a5011e0d281b7008e3eca020c0ff112e22bc43c87fd097e04141d94029a03a0fac009807500523f8c0b38452805341f4009907f0bee03fc02b80ed0052402c08d81db12e209bc0ce4029a0fa015c0768075002641fc2fb80ff0052010428281cb02061f9c83c887d113210bc263855721061c140ab404180ee41f4009907f0bee1a6c7d980ff2a6a015c076807500823d7c0a28029018621dc33d84bf098e41e424e84970e0a421483d9083133227642738349011a41846c340c38002015c03b907d002641fc2fb869b1f66586c04880ff2a6a00a48fe91f10b56478483c84b1210602341a180c3210a1adc89d89b4811b420c00082e320ea0e1c1dc906f240640f435c862b1bf901de83e805701da01047af801320fe17dc07f80290ff21fdc3fe91fd23e21ef443e85ab097e131c83c849d092e1c14842907b21061c34837846303b612a4805827f03964aec2828fb3137a521202bc1c520fa004c83f85f7005206944ef87f90fee47f48f887eb0f7a16ac4bb90791f6612c40db900b022a14f40e591e1031e291c89d85050b0a17940f0907507860e1c7274041828a004c03b8182802741f403a80010a9215ac0ba816b203a3d7c7f18067008241e422090772106423c49287af0f6e1ecc4248829020e4204028900b01160234837934b0e1a004c4858fb320ea015c0f283432109041e84787b910fa1ed43fd80ff0bea126c1d98911020b06940764051896208840ed907b00a21792046d08f0f6220f43d787dd124a010c83c81c500ce03fc000808b022a072c8f08749011a00b445c9081093a125c842907b068626f41f09075063604143cb81f10072017409e903d01da2a02082c3cf07a24b1a046d08f0f5e1f748f087b50ff6010c0e28001054a023483a84a50bea420425889e0811b00041c6888f147a06940d48fb3052a586a020d01d02d63f8c0e281751ebe019c83e80ff00ea15ac24c83bb0a264204082805f124a041c805808b0192216c03c906f00823ecc01e81a911ea0de45104079800201e41559085068641d2020c1751ebe40740b58fe3038a41f407f80750ad60eec2899081020a017c083900b011603243f6811521060fac2878515083216042a48029000202e426687af10ae1f748f0808d207a010408e907b091a0f6c52085950356531a08ec3d314322bb431f830b28f21e744d38bb0811b071490181a5011a156a064cf5f00021ecc0644107a1063d7c033822103b641ec08387b3105602047d9934b26a606dc9014107924a12640008877090a0a9407584b5210a031c2b182ad08f211f4836906f28663eca082c1750832113403a410392b6217a079c0ff0bea0ed43fa83b281db000423c848105c63eca064c82b01023ecc05cd27526a5)) (q (ReplayFast.packedGroup 6 0x226404f90810a0e17c42a9409f87b6000c7e784a701e5022601e847920f20034002907f000e0f6c27489630112141c84086ad2cc9022683e8005000e00341ed803d08f20154274840f014e420c001809901121c1c386908520de255c231815d080a06fc57e4089a0fa41e424c80f500063f3c02284c510ee4bd443a403da0fa41e4002907f01ea000c7e78045013e1f1443e867b2039001e002907d01ea000c7e7804520f611f404f87bf0fae04dc00680031f9e011483e907f20f611f40098f5f01ea027c3e2887d092e000425f854b212a589c83c4005800a3d7c83e80f500063f3c0228099000e02a447a40058a9200341f5907d01ea000c7e78055088e40740b78fe3007a41e424c808920f60f6c0778005017103be0e28045146a3f2423c954a8173025c013907d01ea17bc2fa9081095a088480580b90976109205cc06900063f3c0228001013e47fc0e682a513c241d2044c49900d203d4022808908fa0f4c04f93050f7e1eec3eb91f10f32212409a9799060e118428785150c2651e201ec00d203a05bc7f181c520fa000c7e7881d01f2420407785f520f611f451a400da0fa41dc4bb87bb10921efc3eb89751ebe12040018fcf008a026401e907f001a13ac05c8135020641e422280f900ea451c270907b092625cc7398ae90b4e06e40289080820725dc3df884f23fa1eec240808900da040c1e5885f06a20fd43c98745042a19c41838d388173000c7e7810d0b9900364bb87bf0fae03d4022800d002e04da01ec9770f7e1f5c07a84ed25c6005c0064027a0fa03d40018fcf008a009c83f803d20ee13b44bb800d0f7e005c0f9403d8e0a41f40018fcf008a00f483d847d092e006201ec10507b2009c83f870520fa000c7e78045007a42042f8849b00324e6c23c8f5f0a8a0154221954e807b0414013907f20fa000c80e85f7007a3d7c22180b902fd0416013907f0e0a41f40018fcf008a41e424c801908fa41ec1ed901d01e312640018fcf008a006423e907b08f203d42fb88e910f21fec0f5869b0392402c2539080804f1c1483e80f500063f3c02280f1004e141407c9079020641dc002901d02de41ec7f1847d2f324db404f41038932040a07cc0f500063f3c02284450a4614ac8408fe301da04343ef87bd237e25dc04f813720ee11e4274805525d9009e078870520fa03d40018fcf008a03e483c8445228e41ec23e8497013e1eec3e2884910fa130c082881d004d04162f78445228e41ec83e907712e616140828027804e4202082d3d9096209842f240f98e0a41f40018fcf008a126407c90770207120400c40f981e20004223933a81e31c1483e80f500063f3c0228f5f12ea41dc41580130f5e1ee423c847d0fd221f483d800501de41e424c84c50bde03c4840822101e72904805858509a24072078c90d203903be220914681db000c7e785050a5644047f140c59ebe40f48378a65255102ee0628003275a000424683db288e016c05d40c5818a15849e140c580b61234000944707b6157405dc6bb0829001628280050882111c83c8f5f017641f2002c3db0a0a000c7e78005206614ac8408fe303a65d1c3ef91490f7a1ed44158f5f00aa40742b0955512d5001683e80c51ebe158400240c5a0f2141405dc0bb1fc6149c061d081203a000c7e781af0bea00f205dc3bb203900169e18fb307b641e424c850500063f3c02a840f08f2001483f901d12d648d433d400580063f3c0b7901d1fc625ac0e280050f7502e629b914681531ec48df9336814303f4953408d8bd259cc971407d8a0e144c2e6907e80eb000403a962700ea0f642f7907d00063f3c7af803f01f601f421b80e7092a420c9c5808080fb41f47af80fb00063f3c01f85ef0002110403d90830ee61ed43dc89250ff621f403e8081092a127496f80eb210a1b9c38d82c1210641bc9a5870d17b502064928001098a5c54383906f018a421203ec5ef0c0a01de0018fcf03be076c7f1901d2016069c1d940758bde41f40018fcf20ee181c03a81c100ee3d7c84780fb0f6a1fec03e849b2102076c80e900b034e07aa03ed07d1ebe423c3dc887d0bde01c483d891108f210142a24077838241dc2f7907d00063f3c222914720f6023c24b847b203a05bc07f8a351fc63ecc0348a29034a0ecc97397850fee1ff4432887d0f42130c34586c90e0a5dec84240758c0e41dc2f7907d203a01d47af807120f615f48a34075888a451c2e6907720fa41ec23d8497011e03fc2f780031f9e000403481c5146a3ecc0488a29034a0ecc97387f70ffa0a94432887d01d61e8426184b30d924212038d08f24d60f9202bc453014100a602190cc800700a43038002808f00042218f5f01f600c443b87b301720202014c02900ae011c83b805f09f20f6494586b92f0d011e83e8057005205d47af80470936125c840903320f500a600181751ebe17bc83c805720fa126407d804720ee13e40148479097e032443b4029808e41dc07d8029000617bc00093792f0e3ecc1ed825e80af15f400140478052000c2f780ed211e49ac4884029800617bc0d280291f6606dc80e900b0386011c83b907d01fe07ac3fc87b3211e3d7c02b817520fd015e5c78002808f00a47d9901d036e402c0e1808b034a000c2f7907d01fe07ac3fc87fd0f6621f4023907900da126497380571ebe133452e8031098a) (q (ReplayFast.packedGroup 6 0x2a7c1a19075038e5ee4836883f03b6077c8058fe3034e4af41b78a3c800b002483b800720f641f423d80ff20f2420c002900b03b60034233887710ea47f4432835112e62a7c2c2967e801b2494000870d0e0e41bc4c39084800b2494003907b20fa11ec07f80031f9e012c1e9849f00da023c000810f034e00147d98013135a031c006906f210a40f416083432fc618ac83a884b1f8e29643c9868b20da07c414a82768027069c0e1810f009621dc43c87d70ff604d41bb91b6801b001c83d847b0002119c4d680c70e0a41bc84282c105360bea004c00720f6023c0018fcf103a148c83b804b079a41f407f849708f600242228f5f210601c4847951b0bde1ebc3dc862b0fd2212443e903d08c201444cb89ad0d16402c33f906f0526043c0e192bd0e4a2bb4136906c8013148c03a93d928fe148c258843707c6000c40e85010b05001e0018fcf203a001c0098fb2800f123c80e800920ee000c7e7800120fa03fc00380e7092a12ac25684af20f242040069085039217d40f581a5034e4d84059900b1ebe00848479365008206743d7890d0b0a229436585bc800f41f480e800920ee001c0018fcf0032009428285230a4e41e47f18499262a009e8a59798804b006480e800700063f3c01290790a8a451ca658585088a402c3368f5e804b006400180251ebe4d847e181bb0d621664b3d4025a0fa12640049077079601b400c85a5203a03fc0018fcf0096115484793650f5e215c3f4885f0e8a00942f782212016022c08781c3034e1f540c892bd0f26445c26783050c2245b2012d07d001241dc84787b50ff612640368019203a03fc04b80031f9e000403b80eb054a00948058599094e17b423980350de22d3a012c08b0386069c2bc4019a03a41f407f80031f9e42040e485f5256e00360049077000e1fe43fa87b3001a423c7af801920f211148a34019801241dc3fc87b3211e3d7c8fe908100fa217a007c47928650036282800920ee001c42b87dd10be41e429180ed210100260018fcf001200647d9400987b6001c246805b001200342bb8414801b00042468fe48013000424694470d7617f2003c003004e3ecc003804f004a002483b848d08860222004c00f004a009c7d98007009e00348408009201641fc0018fcf000202cc246850320fa41dc2f884ed006e154c2ac85050ec201d401682ea806f000c7e7810f112646fc971802d834e4072012c0271f66001c027800d210241fc0018fcf000241e42838025016611e4246907d20ee217c84c81f8804b0034840907f20f2141c17a80031f9e0024805810f004e3ecc0d2808d20ee02ec246907d0be2073c2c2908312ae2a7c33486051df9001e006908108aa001c83e400d801a009c2478fb2801b000c7e784ad0012402c0138fb3001a0094027846f1ebe1614336901c801b003483b80271f660004059800f834a40740018fcf20fe0024805810f03860c9483e400d804e3ecc00094470d62273a004c009210216640ed800d034a067a006d07d20fe009c7d98009210212b42cc94e320ee000c7e784ed009600347f1901d0bee0f9a006c0090b1e4202004d07d004e3ecc83f845500063f3c2f88007008a40740e4803701fe07ac3fc87f50ffa47c444a887d0c963f8c0eb800920ee1234486800f095600ec006400f807a11c2004c0ff0be207240f587fd10fa1fe444a87d70fea025c22a80031f9e0004971890d0016003c00680090059011683e80271f66069422a8a29000f3d7c07d8006807b1ac47e140378be6000c7e783c907b60f8483b907909da141c05f402780063f3c00cc1b50009005e0018fcf002706bc0024007a0fe41ec0018fcf1ebe00fc033907d0be2126c03d939b0f5e1ed442b884d001a001c83b84ed0bd2015c83c400d914a215c24d85f120f612ac2579079210a141c38384230c9a1b2c5ab85570d9a1d942dc83d513221642003d07f20fa17c47af849b00063f3c01f807b0f7221f425f84790f5e1f743258fe30f6a21349cd8705012e019c00094e10b0a4f0400380eb054a26448058121001a10349c4809f0d3a41e40a885070aad00367af907f20fa000c7e7803f00f61ebc3ee864b1fc6001c3dc887d0be2126c22880812105001e0018fcf03ae01fc80e4005800e3d7c00680031f9e0014087900b20fa0114009847908fa41ec1ed84a70185001e006800700c2000c7e78005021a3f8c087900b03ae009c83e80450002420c0438447203a41fc2fb80170e0e1c34842906f08c60b0483d803705f5005e83e800d0002001c03080031f9e021c22190790932111c83f901d008a03c40858018800f009c04c8001207a001c13f8289051e5b9c8374007a0fa03d40018fcf008a02743df91fd210600340038055000a043c8058093002e000404384470886407483f90790bee299c24c841f038e072454f907506864202003c027014e23d47af4005801a009c0018fcf008a001400383db007a3d7c009882b11ea11e43d891bf026e13a405480a700c2114420740a980063f3c022800d000e00f47af882b0f6246fc09b84e911ea09fc0098479004e56fc05386ad0455029e13f809900020314b738288813f11e42128089081a451c25d80610a0a05442ab403d801a0004b13803c81130f6caa78544807b41f4006800520fe001c0018fcf008a41e401e8479011204dc3e987db0fd2) (ReplayFast.packedGroup 6 0x1aec2b58449084e014c01c83ed0bfe185c143800f8e721c6c3e58764801b4244886864f21ed002e849864721f100263e1894c800f2da45e34005974219e47714003806608a2000d01d000200140e4907d002e03fc2fa8fb3001a41dc001847926f206940f587f90016005c7d9800d20ee0004001847900b602d400483d90d761042001c0171f66002400180670311000e002907d0bea03fc003907b0942072404780031f9e003c0d892e6801f005c7d9800d20ee016c0048003001e3f8c009800b002a4214156801920dd002e83c800720f60f4c3d991fd20fa03fc0018fcf16ae002c5b88f5e802b0f64b10852b0fc9004e00b8fb3001a41dc02d8091000a41f42fa80ff03921694003907b00063f3c00087f910ee07ac0f7913d034a069c16a80b1201641bc14a829b0242552428b94f30b39003e152800520fa17d407f81c90002004c83780150e0a0064842800f23e21fe492b81ee801f000c7e7810d001a41dc004800f0009006600b8fb3001a41dc02d82b320da1244a19401580063f3c086800d20ee002400b8fb3000a41f42fa80ff000e41ec25081c9098621dc43d887923e222b43fd9799029a192caa981eb03de141418c907f20f206941db838d26f65b644b7907509662bdc31e9085290e1dd436b401380063f3c086800d20ee0024002907d0bea03fc003907b094207240478a4b210a0524261887723e2003ebcc95530a0a28cc83c400d8012005c7d9800520fa17d4003907b00e20622004c00520fa17d407f800720f612840018fcf001e41e4004907700960f3423d8071097e3d7c43b8445109e062c83f4009801e41e400b8fb3000a41f42fa81c900063f3c00084431ebe0024023800c801f005c7d9800520fa17d407f81c9000e41ec00083d3002641dc007907f0a0e2d5c42e91fd0ff621dc00c89de8027001c83d83d3000a41f42fa80ff094211ec03884bf1ebe21dc00591fd16ad003e00b8fb3000a41f42fa80ff0392000422380c90ff221dc00c81ea801b06949bc400b80fa0012004c03f219a484450d4005800e41ec002849720f900160079085001241d40e3800520fe4204003907b011e000c7e7800100163d7c01f80f7219a00843da888f0ff620fc01380768017003c842800920ea001484080030002004c0058025111e00a441f400b800a41fc840800720f6000c7e78069001601b47f1907920fa003483b84ed08f60052014c1df02fd0096840800f210a12d40049075038e001483f800720f6023c0018fcf000222e43fa80171f66024401281a72016076c07582c120de0ee40f780278bee41f2012c1c7000e41ec04788b90fea034a007c00f002e3eca010c0670041003e00490750572071c003907b011e000c7e7800f1ebe019c01f80f7004346b4866400f801e41dc00490750572001483f90810006003483c806d20fa071c003907b011e000407f85f71e564b9c43e8019834a00c49bc400d88860032007c00520fe001c83d80031f9e13b4007806900163f8c00a847b20f90056003907b079a000c7e7804b07e6212c42888490fb2117c09b8585034a069caa4900a801f001483f800920ea003c009c0ff20f9003e003907b011e071c15c800f1ebe0f340018fcf09da012c42d87c926fe1f5c42792010fea0fcc23c847f1f66013c9b08fc3034a09fc05092e320de0054a19827120d9003e03380f7235a00a2004c00520fe4204003907b00063f3c000907d002e03fc2fb8fb301220d0c84280091ebe00fc03890cd273641dc3d787b90e16016c408887d20de00c405a943305fe09fc836903d03ea09c2004c00520fe41f40009081002e3ecc0488343210a03fc2fb800920f2001c83d83d321061c1c9f991fd10ee23a2004c00101220d0c84281e1000e41ec258800901d60d8415282bf20da41bc080870b10f601ac45690770db20f642219310801b4bec0bf4009800e00044cc81e106c2521a002c0031f9e420400c8f5f007e03dc03d87b910fa1ebc3f487dd0f66004c003907b001241e424f806d011e41f400b8fb300b600147f1810d038a053445c800f03b60784805907507224af2002d0810026005c7d9805b012241f4002800d09c2002483c800720f6127c1e980031f9e00647af803f01ee01ec3d78857083e1d143dc887d0f6601b42a4808f0002077c00781c301ba071c805907502424f841a18345210a49fc324803903e21e4c0888113258a00aa007c091000e41ec24f83d310ae107c036808f000222e4152807901d641bc25a90850ac61b34836800f09810066009800500024cea009c00720f6002483c849f07a6001400690770042004c43a87b10032107c036808f20fa0e8c07f847b132e3d7c2e787050c7a000c7e7804b000e41ec15286cd210a12d437e87010d16008c3148fc6804341dc003907b001241e424f80031f9e17bc83e80ff08f601c425f8f5f10ea21e43de87fb12d63ecc51481a502de0ecc7f14019801a0014003907b001241e41e9849f10b247f443b80130bde41f407f847b097d004e0018fcf0096001c83d907d107a219423d897307ea161431480230bc500360049079000e41ec00180131f9d00160049079000e41ec0018fcf001a15f400280138a0a149c27a80271fc50036003907b001241e41e9849f00da000c7e78001088e41f47af908301fe00fc03d892501921ebc3f68857083e)))) (q (q (ReplayFast.packedGroup 6 0x2fe2041ccb106de3262040c37106ee365a03fc0ad085601f635886e480f701ec421807d003a09fc314822480fb0df435a86af002a0a0c11a407b9656210ca5880ac80c30d54104405b803e45fc02d405f8ac21af43aa802f003e135435d89f711aa13ea02dcae7050225fa017c81f0d6245fc2ae9319005e08c402d9633055d016e8bf912e805f100c26a835925e21d3c8bf801f08060abc215860a803f007c02f805b005e253c40984330eba135410194512b261b741d0402f9026057c00f805f00b61ac43ae84d50586109c56e401f8d6210848bf86bd046204cc26a815f003e0b0c3ae805b00be00bc051835515cd007e35e805f2002007c0fb402f805e1cca02fc05b294e4bcc0af856104ad016e099926f00b60c3c188805f00fa00e202fc6bb0d6e1af400f946101b6036406786b10eba13540af8b9b058651cc49e82fc80b71af402f806100b601fc2af81bf00f501fe26a89f680fb0f64409407b84620aba03cc203072d000e001965a80ef08ec38f824880e3086c1f78317105e20c44608458808b0dc46f64021971e0b9c010854f008100862708021076201c2010c4e1004210ac2a4871b1e06275c682876506fa0dfc47e8c5f15fe22748be813f0f4646242648ef7037658a476a40218a9200841aa807700e201148be4077827e01c68a9854f05c10086010813f225d008637280210d7601c2010c021067601d61b883771b3500862a4854f0e7600641bb8e630a060fac010407194f2153c542406d846a1c6ca36406b80361d92033c2dd12a1014635c805080bb18844c94057802a350202ac679094501468aa8a50809f0d5486d404d8d5623c2025c9151665011e1b880188083006401fc371006d006600c8d230d6e051a00cc147090e051cad98019009a3474306803f1a4a011c1ab80e11a4e010446088d10f4e46e435e8b3719c50106ad98019007e34941ab918d0a92013468e888500aa338c667827329025cacae28d02807f013468e8019028e56cc3b086bd009500660a380190d76347200ccc872b6602b469280511a06010400c85331a4d0066023805519c618340a3827f133e268c3628259199e34448cb804f1a3e006401f4041808e340c0208ce300ab1af40a34041ae561834ad991110ebe22ec2a488c50f3e010459e4051ab6602b446c8d24809b00dc35d974080973494671804d2962349c39b804a809b338c692801b134a1aac11a8055074a537441286c11a3e01441f583ef199e013411882111516116c10e40558d5608d43068d251a4e13cc271404b8096015411a404b9a46006c02586c10d8a537469340558d62051a028ca3f1a49013e1f595fb2795012e306868b0eca061c01240478cfe2cf2020c53b1a3d00f60208ca0806f00dc650803b008237f201dc03d028e1adc018c037194200c48a9803b1b6a0d54496813f008b0d8c0dd403b9c06006c6508db52e5600ec1aa804502622b340708e07008e436c02786c10d961b146ff8e010eb6187402592b302f5012e30e875b0d8236d40258de900360384703923111f622240a281bf133a1064357866f003a49e44fe404f80361cdc1d783850dde2472025c56b172d011e2a48b97065d01161aa801b1fad00ee1aa8e0300760edc00d831913d227b470080e11c0e136c91886c5120623fc1d787a7120d00ee0968e0319421ab46fe803b0e3900de01b8e0480830df435d8c0e807f2b5445e88e711763bac3659351040a52fca9f891f0e2100f665080ad006100ee10d8b64806f00b401acca100630ddc6cf402d86b600ae178876c80530cc418f878e804f13cca36401982fa4f5ca8c401798022cb4588821f16a5005600c801519f6009c685854d1a5a54f447e88812b8a005a013c02724de348a013c0270e36005467d8d2d06d633ac35e8c2c804f005467d8d2d015a006c1b5801799d61af42fc40158e82005400b8d2c802b00544fc8d23004e45fc68580ad003618a400e82250d62084420d8234804f009c8bf8d0a804f009c1f5962f0849009e39d80250d6230b2012c23500431c6ca0f40198d7609aa00bc6bb0bf1005635e826a80271b14aa34009849e1d4ca6b400582be002400180050eba0d3c35d830f044601740bd4009924a002430a800503fa28ec0019713085e0e2a004c005234a512435d83c10dc9001e33994d6800b1ae40a892650d760a1a001c92500061ae40a89265000a05cc35d8fc3037e13f2002c0830d66000c35c81510d5a499435d8fc3000e08dc69b80090c76097439687270c3205641a984710f1a085c00290588013499400186b902a2001c11b8d3700021aec04186b30d5a110c1fc80090df223e40428013101e58fc1e3400780061ae435d8fc3010a020c2b586b302a21ab49328961002e110c1fc8635000e1d64ae083830596535c26e8475002a0f0401040158686077429f86f7078e1bea003c0030106005c31a83f908861acc35d89610d5a1ae47e180850ad605449328d370032081c012858b1fa64eacad3824309920d0c0ee85a50bc20dd4350822f000e436400a84bb0009009635d8151049e0b2407483c107fe008616b904d21663ee485a847d042d00660b1824c802f18ecb2b861b04960932001c6b30c72000a00acf351dc60db4786401385f202f41ae8d3705ae000485b86472161000e00180530d76517a001d265071e08dc35680030d72) (q (ReplayFast.packedGroup 6 0x5cc084402980521abc00b8347005300a40218017231e02b438d804f0e521cd43aa875300421d8c47e88d30b3a1adc22a83710089013e01480430d7a1c6c8c787890d8202b400b949b06e200dc6a98dcb0e7a1d9448187a704b61adc706402980861af48c780ad002e328c64483090e7a08d44d5949b0032010c38d8761009e33d42a88763005234143aa915f09ba4d7c51884af2b7e15ac54c812e805323f467a8ce5099623cc3078d290d6e1d4c0148014809f08d4021918f015a005c35b929500be005422a8021271e34a43a982ef0111010e00b918f015a16da00bc6b329621ae40a8949b009e014c2a483b70d76005c5c1871b12ce069409c812b02ca20844b68769120624143d388b70085005e35c81510d764684028949b0ec2013c02985830c72259c54380590e52005c3c2859d13b2113202cca8703361132029cb9922be1f8c35c8755151212bca80404f809e2e648af80730bae4d7c35c81511cb208045a1404fa9360edc35c86bb0d661ab40a8871b0042013c3b4937d120624143d388b712ce0694095851b02ca07f44b68043828e17e40218b8d06e20df4603405186ca199426b8639103501167068e09291e382a005c00b0c8a190c8454035ab5e0062000c4350d7600041aa86e4803f326459780671929000e01a806b0e76000c00d87690042007c39c8d071fea0cea01ac01f00361da4001802100d61cec01a8ff500e900d6001806b0e721cec022401f8006006c918806b0e76343c1be8c610ed21ac4010400380b2014c01a801f003648c4001893100a1000e02c8035003e006c3b4854900060cca02cc053006a007c26a801b00d61ce439a923114e231cc03d8f291d920d9403c880a80a7014c00d87690a920182029c035003e243a01ac01b0ed2014c02c8035003215449d4403586e24ea42a8803480a7014c00d87690a924d12029c01b00a601661aa926f00361da42a4806b0e7248c43b080611d1a090440b4053a46236aa028c92900f6311a024ccdb0726325a021c29106f5001e14880cc800b0a443e440018c521d6c31e83190d72001400d800700861aec35986ad28fe5d4c02980e100a20004a7c95bf05ae0e74857909f216653241e68805101a20f4466868726963f0c3c68fb900920fd2028c043000a014c07080070d761ab4a3f86b300361ae412291a105ae0e7411190af00b23ee402e90b300a20bbc238405d88fe262c1b98dd280a7001c02186bb0d5a5d4ca3f86b3000a006c35c8053048a0e3c04295bf0cc247a402e83c30682137a042c6150181017616b839d215e427c85990b91f7211fc3478ede80a7185435980050d5a51fc35d800700361d6ca7c8667085a295c37f8e69057a29bc9a58464808718e4003c9250c2a1d6cb2b82390d761ab41fc85690ce6001c22084430116115c122815b045a0d2a003c9252cae0fe430a82390ce61d6c02e8457024a5c1497b40058d7218543ad8005000e0174bb886ad008651fcb2b82391f5e1aec1fc9163124a115c2b486732e0a298c2728fd7016e0b7c04297670671010e30a8043000f1ab435c95bf21aa435c3148007088211148658f77079a11ec07d951a800f014c31e84431eee001c33080010632435c07d80df0c724162029c771000a001c35c95bf21aa435c3308429085a1d6cb2b86bb0d66432c229847b00a628bc5d08c4d1dc615a416c834b216e295ca5882f8800f001430a875b0cce560459882470d5a435c21486150cce1ae4adf80950882110c0034095a1aa1ae435d90cb22c611ecac3947f1dbd001e30a86670ee2114c2038095000e115c045c12503010016002861506ca010ebb886390181001600280970d821ae421684290cc2000486b808b0c520c6486d8441088a1ab48658f7708e2010c07d90d5096e0f3423d876907ea240c42988550f4e46ec3dc80e30e21025e30a83650d7218a43ad90df0cce56041c7842d08523ddc86b849d0116436c22086bb0d5a432c8b184710086561ca7f90d480e30fbc10d80710e421c8c31895a10491023e73386591ca10236ad5823480df2e2c1be8b908053241445b89030f4e01ba008c6b7002259b435d804b084a19fc4944011aa0a51749f3966d0eda1d3ca82963328fe09fc1db8ff3078e40a41e181c5002224d40ba8fc128524c347eb4011a8ba28ac4e28010802f1d2c00b808d011e0abc4928729078a2ce417486b10c5a176c0144093815a182a047c0170d7a007414e83c4802f023400b874b0252015a00bc08f0e6a1c6c3b289030f4e005c034c711059e0f1200bc08f078602340498021012e007435c87290e6a1d4c38d809b078a1b043c785a5293628e43ab80170ea61cd43b289030f4e23f444080ad076e1ca416781e30e26127425e85c912a611ac8ad8069013a027c40a816d2005027e148817102f2089c17b8ff6813b3fac0b8909680d30a4424e8069028a045c0e2809d210e425c15c8f6102f247bc3d9831d0746456204ec291038a01a424e82b7019a47bc3fd84f1036246da04dc2910eca240c3d3905d20ce05c40bb8179078a40647f08fcd1eb60b3c0f181c7021a03dc3e78713208a0ae424e9168812f024c11286b929361d4c007861681271abc00e86ad0449023e3a58286811b24941e287150bb61774176408b8d5a0082044ca8908e1021e13c827b01aa58f2042c23519da2ad468c8cab0136) (ReplayFast.packedGroup 6 0x4200ec01d002e135402586b100fe000c47e889d117a006c26b8047099251b4319806d07d609441bb8011025a27fc030832b1cc6169c024401d80fe013c01d8231002e04fc02f8027002e007400188fd117a006c28083eb237210fc11a403b803a000c47e88bd0036005c108863307d6206c89740278036000c47e88bd0c660fac0138016803b000c47e88bd0036005c027801d042218cc1f5805f004f1404036812d04a100969dd8046802f01fc02786290036000c47e88bd1102005c013802500c601dc0c68bb9062a00ec64e4063804a013c02c4025802e000c47e8881117a006c02f806300ee0fbc11d8bb90e320c540124063809e0074027801b000623f445e805f004e08442d44061809e007202fc6b10095009e02586b1002e11a400188fb1dd623f4469804f004e017c39b806100c60dbc72193cf06be0cd2031c36f1c81018600188fd00360fbc1f8802480bf009c0148e6b004e013c014801b000623f445e862923720dbc047402786d2000c47e88bd0036013c013401780be013c00b405f88d2000c48187a7003600a40258a3700865cac02f8b1719fd017e00189030f4e006c2348a370096010cb95802906e23794b2886b11bbd016ea368ad2809f1af4025c4690dca02b400188fb1dd623f446988bd00360c6400783b7009e016c025860d28da2fec39b86c52c6e0cd49e796d70b4a07540fd84550f3a13242c3805280971b9405683550dca017c025830c80bf18a437280ad044a006c82c405b809e305c1b8801480a71674023404f8dca02b400188fd06fa22f431482a901a21abc036403b8ec21b94937805b0075010e8f58010806713742b595dd0efa0b0a003c03310fd0016282868b0e3600340088043009e36445348edd0e7a014c3b188fd12062414440889d0f4e22dc12d89510d324c0c4e886c70d9216940e480fd0f8e00140038eed0fd6225c2e09179257a594a029c5490aa23bb401784d522fa0e02027c0431b961c6c512404380861a2c00680628087014c362871b28e10086021804e80271b1438d894b00423b5425d801280a70dc46444049acbe1632023c01100924994024966d00a6011c35d8c24808f0124b36806100be014c65b80531ac201240238581285e4afc5bc87291cbe5a8c41c83aa80c308fc024405f80a60124b368e5c80bb1b1411a404980a60124506405386de0ddc64f40499bf60124029805d011a02b400188fd117a006ca3686bd09e501766fd80490d62014e056862905521abc00188fd117a006c065946d18c601b2025c6290a21012602486bb00dd01266fb83711a25011e02383712b45011e565837f193d008e7118e210d8a3872008ccaf008e58cc2bf804700461adc21286bb1252004435886bd009608d410d8e791d6212ec1ad9057053a0f1a011c04b0022008c02489290d5a5a82024c0230022012435796a0809318a411280230436004402396330092310461986ab084a19fc0298c3b2ce2418a029c57f008d01261be80238602325a008c06100221364212401180c2004401186bb0601004603080110d8a5c5a008c70500c21a2c02e80110096014c1b9867f06e2336c5f28c7d00921d0c35e830920a60c8402f8253077a0b348624011808e00441808061809601842e184250cfe014a030c04700c2109435989290d6e0f5c112834c80c3018435d82c480c301840118dc080c3014c02e8d4900961834362874300ca01841c2877b20a616cc489821b117a234c66386932371019636286bd043251b445e88e72cf23012030c04b00be0c0c64b405f8e86011c02f8cc700ca01842d296e908f60cda032c60d0d8a58cc9e28883067e15c45894061998e115422d8ccd0b3a4a54264833f0ffd017e3628ae5117a239c034405daa0a011e02386b10665011e02e970700a610ac00188fd117a18a4011871b0ae63b3c023946c80bb017c02997070856000c47e871b00ba1cdc48187a711a60ccc35e8cc7127e1adc212405f80a65c1c02e860d0e6e4ad4025405d846a0dc46dd405386661aec49440478436012a014c00f005201f40064029808e1aec01440478052003c02986bd0077065402e8047007501760ca801b27520dac02cc0810105014e8f580290d76008a028c6b700510116007912e8053003c372400d801e02f2005cd371552002c00640179b860dc466e400f80521aec01486b912ce005c014815126fa003c31c82db0a32146c09f839f11ae06f47e18ad1078e05dc2298332801f259c014804502a2003c3598753002e1ab428c80e5296a2b4430187850789011635c8028801f00a435680290d661d4c30b80290d72003a014d4b1015a00a4021c6bd0b6d00a601483a9078a0aa414e801c805352c405685b7008600a400b945b078a0f0c31681690d7a014c00e804506460144b16948880a3448c0dc81730f99010e13394b1015a00a400b945b0086014404c80af0d6e1ac438d805d034201944c186c10eca23f4481886d0f4e01641b8821280bb275c010876711fa21b444e805906e200dc49d8e0a80b300646898015046a17ec672405385360072028c029002e0a5a027cdcb06e23392022d5930039010e014862d0c4a0294084802915260f1a014d4b10125005ea588017015a182c01485dd0bb6005ca5880ad008616dca2d862c808700a400b94b1015a176c1e283c7124a18942db9591014a))) (q (ReplayFast.packedGroup 6 0x1362268010805b1bd4258802c80471af401b401380262424011401f86e2007a002c00515d5012e0028058809300142044001a69a0002023d64b0001011600283988087001415d403d94fa000201dc005032900e60028a7e806f00143724035800a222a019c0050a5100c60028daa805f5a8c000402dabb60002015d50b000100a61788000804f1d2c00040258aea0002011c005198900860028c7a803f00146a3401d800a5bca00dd6850001005e8bb8000802b00141d64013800a59dcb77400f80560002006c28d0001002e002912e8013465c0004007a75200160168001801e010c006800900da01cc030808100c60014033867f000201f41b8803700420194028800b005d001600280508003014400080050d7a001a000c04f0002003e00380098d7a0142000c06b000204b400a870500a2010c1b88017155e007c004800d00ce020402483ef010a1222006c6bb00a10006000806a80171ac4011400180a20dc400086bb00ce01c435e801e801300dc25d801e800f014403b801d00121414003806f003600cc01390ff0d76019c4758aac8013005402880130012004c1b8807700b6002c8c7802925a61b04003802700de00742f7804d0066003402f860f00aa003a006c68b00b64b4c3608025001a1aec033400d87de0032012d18f009601fa006c45b09064e9cb6b400b800e009c037801d0bde013401985a500ea1ac40068841114221bc35d8057090500261b88034800f01f402d801d0bde01bc01894b1027e58b4a2d81bb000e000c012804700d224b427f8ad1078a0e9c004803b288e035c0aa803d0c725d8c35686350072021c1078ab10dfa002a01ec05b006258b4003813f004a06ec0238003125a13fc56883c5074e00ec00e85ef00de011402e403b80061aec04185fd00f2014a003c031027e016c0dd945b2c5a00ec35d80ab053e0f1444d96fd00f624b4003403b827e113c2bb8010806300f4009401d8036010c00c401b86e2004e028805b00861ac400f806f003a003401b803100be183c361806f003a52c400d8055002500c600f804f006e00ec03e801700de007425d86bb002600c4037806700920fbc10d8071091204b4042c099037d00ee3a986b1001a007c027806f003a00dc018803b0d76019c04280170026012457288bd11ce096c00886c10f1224b449c9182810b019c037804915f501f68bf9251009d017603786be80af0fbc033404d803201f402b4045808a013402e822520c5020e0488a0a8103019c10d800500b901fe3a9878900a61bd4044407b8b0a448a023c197008d01e62ed804680971374023401580da018a002c00500da015a002c015000a011c021807b003100be25d825b22c209a4473400580f21c1423c802f009e012c35880048097010c00c84bb08f2005438286bb00ce00443d18027009601fc01a84dd0102020c2d2935f08aa237443888ef11d61c3a041c699116622c44408778810310bc38286bb002a1524aee8fd30b4a00a43a188eb22c101fe2a5856e805f00cc35d8067002a017c0088043003212ec39f82050b5a012c017803480fb12ec019407b80ee58d403cc6bd006501de358800c80df01b43a5942f00da592c036874b0eda1dac35986b5081a01bc8bb8a7d02f21f3203ac5d7008d01ce00f8371006501be008806d0ea650ba036c6b700a101ae1b8801280d306640234001800256c2033c0012ad5008e0008022801700040054065800253ea031c0010861018600084d280bf000469b405d8002143202dc001198501460008286809f0004157404b800243ea024c00116b501160008aa8807b00044db403b800237ca01ac0011a1900ce0008cec80630004655402980023242013c00119f900860008e22803f00046e9401d8002388200dc0011ab5005e0008de2802b00046a2401380022dba007c001168d003600083691c3900160008d4500ba015a001c4d7008d000600180170b6e1ac400040038d5a000600286bb15be000c3d4800d0086001438d801b2462494c48187a7000200f4b2886b9180d000638d86c50036494c000837128e22f7a000c003001e001400d80010d7617e43d486170ca259f490c400f8d660012006c0050d6604a400a4005802e001411a83711c150016006801d000a010c38d923112061e9c00b801306e238340078030802748c448187a7002e1d8402b8019001f59440104005802247ac00b85b7002e001400d8011003a3c3c0078e0a800b005c008871b003a48c447d8eeb0006003400d801f00261af4002401f8e6e005c7888945279d004e0098e0c803b005c00189ca8027005c788923111f63bac6c7839306121a343d5943713663c940198046800b005c0028012801f1c6c91888fb1dd6005c6c6839306121eacbc086911e46011c0198f02801b1adc00b85b6800701140018029001e202401a4003801a000c48187a7001e1c6c00e80510d72009c1b78377003e29fa013c00f001a007400086b914fe003400189030f4e003c38d8da5004e0dc465889371979009e6d189371b2d007600780170329006e00b801b080211da00dc01708022cfa00bc04b0d6201fc00d800311fa22f402780170462084402d401780fe000c47e88bd0036012c358801700da0944096801d054206fa00bc21100c2005c02586b1046a012c3589238802f01fc00188fd117a006c00b91b92d76) (q (ReplayFast.packedGroup 2 0x24026800b09fe172a004c017001a009c01e802d0815000e023800d0032002403e85ef0a42000a004c0090007000c017800a8013004400487030032005403e8025008600d401984cf002601141d5801e804b00944ee401993f200644fc803e80431adc01b401f803e159c010401f86ee007a007c179001d) (ReplayFast.packedGroup 1 0x4200e401b86bd0006002c003801d00121ac40258029000a000420b84bb0081002e024803a801300c400d8023000600ac007800d004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39326 : (runProg 6 (evenMask 217) (s39326,get4 s39326 0) p39326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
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
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h76 h80 h84 h90 h93 h104 h116 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have good : Claims4 f s39326 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,Z7287,(R u1 Z3 1)⟩,⟨(R u65 Z845 65),(R Z4421 u36 36),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1751,Z5216,Z1751,Z1751⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z5568 u93 93),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),Z3708,(R Z7594 u28 28),(R (R Z166 u12 12) u36 36)⟩,⟨Z1077,(R Z4915 u84 84),Z1077,Z1077⟩,⟨Z1937,(R Z5317 u90 90),Z1937,Z1937⟩,⟨Z2681,(R Z5663 u36 36),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z344 7),Z3861,Z7837,(R u7 Z344 7)⟩,⟨Z1235,Z5025,Z1235,Z1235⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5382 u90 90),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z2876,Z5800,Z2876,Z2876⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4259 u90 90) u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5126 u84 84),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u76 Z2288 76),Z5488,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3254,(R (R Z6876 u104 104) u116 116),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3534,(R (R Z7418 u80 80) u104 104),(R u65 Z21 65)⟩,⟨Z887,(R Z4502 u36 36),Z887,Z887⟩,⟨(R Z1789 u36 36),Z5237,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2548 121),(R Z5584 u93 93),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z270,Z3738,(R (R Z7650 u28 28) u116 116),Z270⟩,⟨(R u118 Z1121 118),(R (R Z4940 u36 36) u90 90),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u7 Z1992 7),(R (R Z5333 u90 90) u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2757,(R Z5681 u36 36),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z424 65),(R Z4057 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R Z5067 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2219,(R Z5399 u90 90),Z2219,Z2219⟩,⟨(R u57 Z2946 57),Z5852,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4286 u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1584,(R Z5146 u84 84),Z1584,Z1584⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5515 u93 93),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3326,Z6895,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3609,Z7497,(R u1 Z38 1)⟩,⟨Z943,Z4590,Z943,Z943⟩,⟨Z1846,(R Z5254 u36 36),Z1846,Z1846⟩,⟨Z2618,Z5604,Z2618,Z2618⟩⟩,⟨⟨(R u7 Z308 7),Z3780,(R Z7728 u116 116),(R u7 Z308 7)⟩,⟨(R u71 Z1165 71),(R Z4966 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2053 u36 36),(R Z5349 u90 90),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2825,(R Z5697 u36 36),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z481 76),(R Z4145 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1384,(R (R Z5083 u84 84) u90 90),Z1384,Z1384⟩,⟨Z2238,(R Z5415 u90 90),Z2238,Z2238⟩,⟨(R u57 Z3030 57),(R Z6762 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z705,(R Z4310 u90 90),Z705,Z705⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5172 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2427,(R (R Z5531 u36 36) u93 93),Z2427,Z2427⟩,⟨Z3376,(R (R Z6999 u28 28) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R Z7547 u104 104),(R u65 Z71 65)⟩,⟨Z983,Z4666,Z983,Z983⟩,⟨Z1894,Z5284,Z1894,Z1894⟩,⟨Z2658,Z5632,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z328 71),Z3824,(R Z7774 u116 116),(R u71 Z328 71)⟩,⟨Z1203,Z4984,Z1203,Z1203⟩,⟨(R u121 Z2125 121),(R Z5365 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2853,Z5749,Z2853,Z2853⟩⟩,⟨⟨Z531,(R Z4199 u93 93),Z531,Z531⟩,⟨(R u30 Z1450 30),(R (R Z5106 u84 84) u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u76 Z2272 76),Z5435,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3071,Z6809,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z751 71),(R Z4378 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R (R Z5194 u90 90) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2446,(R Z5548 u93 93),Z2446,Z2446⟩,⟨Z3425,(R Z7213 u116 116),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3503,Z7316,(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z4466,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,(R Z5225 u93 93),Z1755,Z1755⟩,⟨Z2507,(R Z5572 u93 93),Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3716,(R Z7610 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z4924,Z1082,Z1082⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5321 u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2691 u36 36),(R Z5669 u36 36),(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z3866,(R Z7845 u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u57 Z1248 57),Z5037,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,(R Z5386 u90 90),Z2196,Z2196⟩,⟨Z2885,Z5810,Z2885,Z2885⟩⟩,⟨⟨Z606,(R Z4263 u90 90),Z606,Z606⟩,⟨Z1556,(R (R Z5130 u36 36) u84 84),Z1556,Z1556⟩,⟨Z2310,Z5493,Z2310,Z2310⟩,⟨(R (R Z3258 u125 125) u128 128),Z6882,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3550,(R (R (R Z7451 u28 28) u80 80) u116 116),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4531,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1794,Z5241,Z1794,Z1794⟩,⟨Z2560,(R Z5589 u36 36),Z2560,Z2560⟩⟩,⟨⟨Z289,Z3753,(R Z7683 u116 116),Z289⟩,⟨(R u7 Z1135 7),(R Z4944 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R (R Z5337 u90 90) u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2771 u125 125),(R Z5685 u36 36),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4066 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1368,(R Z5071 u84 84),Z1368,Z1368⟩,⟨Z2223,(R Z5403 u90 90),Z2223,Z2223⟩,⟨(R u121 Z2956 121),Z5856,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z654,(R Z4291 u90 90),Z654,Z654⟩,⟨Z1589,(R Z5151 u84 84),Z1589,Z1589⟩,⟨Z2404,(R Z5519 u93 93),Z2404,Z2404⟩,⟨Z3337,(R Z6899 u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R Z7502 u28 28),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),Z4607,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5262,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2625,Z5609,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z315 7),Z3787,(R (R Z7743 u28 28) u104 104),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R Z4970 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R (R Z5353 u36 36) u90 90),Z2083,Z2083⟩,⟨Z2829,(R Z5701 u36 36),Z2829,Z2829⟩⟩,⟨⟨Z509,(R Z4158 u84 84),Z509,Z509⟩,⟨Z1388,(R (R Z5087 u84 84) u90 90),Z1388,Z1388⟩,⟨Z2242,(R (R Z5419 u36 36) u93 93),Z2242,Z2242⟩,⟨(R u57 Z3034 57),(R Z6782 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4328,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z5177 u84 84),Z1659,Z1659⟩,⟨Z2431,(R Z5535 u93 93),Z2431,Z2431⟩,⟨Z3384,(R Z7078 u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3670,Z7563,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z4689,Z1023,Z1023⟩,⟨Z1908,Z5296,Z1908,Z1908⟩,⟨(R Z2662 u116 116),Z5646,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3828,(R Z7792 u116 116),(R u71 Z332 71)⟩,⟨Z1210,(R Z4991 u36 36),Z1210,Z1210⟩,⟨Z2136,(R Z5369 u90 90),Z2136,Z2136⟩,⟨Z2859,Z5768,Z2859,Z2859⟩⟩,⟨⟨(R u76 Z575 76),Z4211,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1461,(R (R Z5110 u84 84) u93 93),Z1461,Z1461⟩,⟨Z2276,(R Z5447 u36 36),Z2276,Z2276⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6815,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z779 u12 12),(R Z4393 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1704 65),(R Z5198 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2451,(R Z5552 u93 93),Z2451,Z2451⟩,⟨Z3441,Z7224,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3517,Z7392,(R u1 Z13 1)⟩,⟨Z864,(R Z4478 u36 36),Z864,Z864⟩,⟨Z1761,(R Z5229 u93 93),Z1761,Z1761⟩,⟨(R u57 Z2522 57),(R Z5576 u93 93),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3725,(R (R Z7625 u104 104) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1099 u54 54),Z4930,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u118 Z1969 118),(R Z5325 u90 90),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2738,(R Z5673 u36 36),Z2738,Z2738⟩⟩,⟨⟨(R u1 Z395 1),Z3881,Z7850,(R u1 Z395 1)⟩,⟨(R u121 Z1277 121),(R Z5058 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2206,(R Z5390 u90 90),Z2206,Z2206⟩,⟨(R (R Z2900 u54 54) u64 64),Z5840,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z621,(R Z4271 u90 90),Z621,Z621⟩,⟨Z1564,(R (R Z5134 u36 36) u84 84),Z1564,Z1564⟩,⟨(R (R Z2320 u46 46) u61 61),Z5498,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R Z3263 u125 125),Z6887,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3569,(R (R Z7466 u80 80) u116 116),(R u65 Z30 65)⟩,⟨Z922,Z4554,Z922,Z922⟩,⟨Z1803,Z5246,Z1803,Z1803⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5593 u36 36),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z294,Z3758,(R Z7690 u28 28),Z294⟩,⟨(R u7 Z1143 7),(R Z4948 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R Z5341 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u118 Z2807 118) 126),(R Z5689 u36 36),(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩⟩,⟨⟨Z459,Z4114,Z459,Z459⟩,⟨Z1373,(R (R Z5075 u84 84) u90 90),Z1373,Z1373⟩,⟨Z2228,(R Z5407 u90 90),Z2228,Z2228⟩,⟨(R u121 Z2963 121),Z5866,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4297 u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1603 u93 93),(R Z5155 u84 84),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2409,(R (R Z5523 u36 36) u93 93),Z2409,Z2409⟩,⟨Z3352,(R Z6942 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,Z7518,(R u65 Z63 65)⟩,⟨Z969,Z4618,Z969,Z969⟩,⟨(R (R Z1869 u104 104) u116 116),Z5268,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2634,Z5616,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z319 71),Z3801,(R Z7753 u28 28),(R u71 Z319 71)⟩,⟨Z1187,(R Z4974 u93 93),Z1187,Z1187⟩,⟨(R u57 Z2099 57),(R (R Z5357 u36 36) u90 90),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2834,(R Z5705 u36 36),Z2834,Z2834⟩⟩,⟨⟨(R Z517 u12 12),(R Z4177 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1392,(R Z5095 u84 84),Z1392,Z1392⟩,⟨Z2254,(R Z5424 u93 93),Z2254,Z2254⟩,⟨(R u121 Z3048 121),(R Z6796 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4338,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1669 1),(R Z5181 u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2435,(R Z5539 u93 93),Z2435,Z2435⟩,⟨Z3390,Z7100,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3677,Z7584,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,Z4708,Z1046,Z1046⟩,⟨Z1920,Z5302,Z1920,Z1920⟩,⟨Z2667,(R Z5655 u36 36),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z336 7),Z3833,(R (R Z7810 u104 104) u116 116),(R u7 Z336 7)⟩,⟨Z1223,(R Z4997 u36 36),Z1223,Z1223⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5373 u90 90),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2865,Z5782,Z2865,Z2865⟩⟩,⟨⟨(R u76 Z582 76),Z4239,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5114 u84 84) u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2280,Z5460,Z2280,Z2280⟩,⟨(R (R Z3121 u116 116) u122 122),Z6833,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z811,(R Z4399 u93 93),Z811,Z811⟩,⟨Z1731,(R Z5202 u90 90),Z1731,Z1731⟩,⟨Z2459,(R Z5556 u93 93),Z2459,Z2459⟩,⟨Z3447,(R Z7254 u28 28),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3524,(R (R Z7409 u80 80) u116 116),(R u1 Z17 1)⟩,⟨Z877,(R Z4490 u36 36),Z877,Z877⟩,⟨Z1765,(R Z5233 u93 93),Z1765,Z1765⟩,⟨(R u121 Z2541 121),(R Z5580 u93 93),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z247,Z3732,Z7629,Z247⟩,⟨Z1108,Z4936,Z1108,Z1108⟩,⟨(R u7 Z1984 7),(R (R Z5329 u90 90) u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5677 u36 36),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z3885,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,(R Z5063 u84 84),Z1341,Z1341⟩,⟨Z2212,(R Z5395 u90 90),Z2212,Z2212⟩,⟨(R u57 Z2939 57),Z5845,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z632,(R Z4279 u90 90),Z632,Z632⟩,⟨Z1574,(R Z5140 u84 84),Z1574,Z1574⟩,⟨Z2336,(R Z5511 u93 93),Z2336,Z2336⟩,⟨Z3321,(R Z6891 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,(R (R Z7488 u80 80) u116 116),(R u65 Z34 65)⟩,⟨Z938,Z4570,Z938,Z938⟩,⟨Z1814,(R Z5250 u36 36),Z1814,Z1814⟩,⟨(R u118 Z2605 118),(R Z5597 u36 36),(R u118 Z2605 118),(R u118 Z2605 118)⟩⟩,⟨⟨(R u7 Z302 7),Z3763,(R Z7696 u28 28),(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),(R Z4952 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2038,(R Z5345 u90 90),Z2038,Z2038⟩,⟨(R u126 (R u118 Z2815 118) 126),(R Z5693 u36 36),(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4127 u84 84) u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1377,(R (R Z5079 u84 84) u90 90),Z1377,Z1377⟩,⟨Z2234,(R Z5411 u90 90),Z2234,Z2234⟩,⟨(R u57 Z3020 57),Z5872,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4303 u90 90),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1614,(R Z5161 u84 84),Z1614,Z1614⟩,⟨Z2422,(R (R Z5527 u36 36) u93 93),Z2422,Z2422⟩,⟨Z3359,(R Z6982 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R (R Z7529 u28 28) u116 116),(R u65 Z67 65)⟩,⟨Z976,Z4635,Z976,Z976⟩,⟨Z1876,Z5276,Z1876,Z1876⟩,⟨Z2652,Z5622,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z324 71),Z3808,(R (R Z7762 u28 28) u104 104),(R u71 Z324 71)⟩,⟨Z1195,(R Z4978 u93 93),Z1195,Z1195⟩,⟨(R u121 Z2117 121),(R (R Z5361 u36 36) u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2848,Z5732,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z523 76),(R Z4187 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u76 Z1430 76),(R (R Z5102 u84 84) u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z5428 u93 93),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u121 Z3058 121),Z6803,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4362,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),(R Z5185 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2440,(R Z5543 u93 93),Z2440,Z2440⟩,⟨Z3417,Z7155,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3692,(R Z7590 u28 28),(R Z162 u12 12)⟩,⟨(R Z1073 u93 93),(R (R Z4905 u84 84) u90 90),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1924,(R (R Z5313 u90 90) u93 93),Z1924,Z1924⟩,⟨Z2673,(R Z5659 u36 36),Z2673,Z2673⟩⟩,⟨⟨(R u7 Z340 7),Z3854,(R Z7826 u104 104),(R u7 Z340 7)⟩,⟨(R Z1230 u84 84),Z5017,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2177,(R Z5378 u90 90),Z2177,Z2177⟩,⟨Z2872,Z5794,Z2872,Z2872⟩⟩,⟨⟨(R u76 Z592 76),(R Z4254 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5119 u84 84),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u76 Z2284 76),Z5475,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6852,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z827 1),(R Z4410 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1741,(R Z5206 u90 90),Z1741,Z1741⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5562 u93 93),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3471,Z7265,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R Z7288 u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z4422 u36 36),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1752,(R Z5222 u93 93),Z1752,Z1752⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R Z5569 u93 93),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩⟩,⟨⟨(R u76 Z182 76),Z3710,(R (R Z7595 u28 28) u116 116),(R u76 Z182 76)⟩,⟨(R u30 Z1078 30),(R Z4921 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5318 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2684,(R Z5664 u36 36),Z2684,Z2684⟩⟩,⟨⟨(R u71 Z361 71),Z3862,(R Z7838 u116 116),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),Z5027,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5383 u90 90),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z2877,Z5803,Z2877,Z2877⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z4260 u90 90) u93 93),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u30 Z1521 30),(R (R Z5127 u36 36) u84 84),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2289,Z5489,Z2289,Z2289⟩,⟨Z3255,(R Z6877 u104 104),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3545,(R Z7419 u80 80),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4506 u36 36),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1790 u36 36),Z5238,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2550 121),(R Z5586 u93 93),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z284,Z3739,Z7661,Z284⟩,⟨(R Z1123 u94 94),(R Z4941 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),(R (R Z5334 u90 90) u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2758,(R Z5682 u36 36),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z427 65),(R Z4058 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),(R Z5068 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2220,(R Z5400 u90 90),Z2220,Z2220⟩,⟨(R u57 Z2947 57),Z5853,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4287 u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1585,(R Z5148 u84 84),Z1585,Z1585⟩,⟨(R Z2347 u125 125),(R Z5516 u93 93),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3328,(R Z6896 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3610,Z7498,(R u1 Z39 1)⟩,⟨Z954,Z4594,Z954,Z954⟩,⟨Z1848,(R Z5255 u36 36),Z1848,Z1848⟩,⟨Z2619,Z5605,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z309 7),Z3782,Z7729,(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),(R (R Z4967 u36 36) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2054,(R Z5350 u90 90),Z2054,Z2054⟩,⟨Z2826,(R Z5698 u36 36),Z2826,Z2826⟩⟩,⟨⟨(R Z491 u90 90),(R Z4147 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1385,(R (R Z5084 u84 84) u90 90),Z1385,Z1385⟩,⟨Z2239,(R Z5416 u90 90),Z2239,Z2239⟩,⟨(R u57 Z3031 57),Z6763,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4311 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5173 u84 84),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2428,(R Z5532 u93 93),Z2428,Z2428⟩,⟨Z3378,Z7031,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z87,Z3661,(R (R Z7559 u104 104) u116 116),Z87⟩,⟨Z986,Z4667,Z986,Z986⟩,⟨Z1895,Z5288,Z1895,Z1895⟩,⟨Z2659,Z5634,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z329 71),Z3825,(R Z7787 u104 104),(R u71 Z329 71)⟩,⟨Z1205,Z4985,Z1205,Z1205⟩,⟨(R u121 Z2126 121),(R Z5366 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2856,Z5750,Z2856,Z2856⟩⟩,⟨⟨Z535,(R Z4200 u93 93),Z535,Z535⟩,⟨(R u30 Z1453 30),(R (R Z5107 u84 84) u93 93),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2273,Z5437,Z2273,Z2273⟩,⟨(R (R Z3092 u58 58) u64 64),Z6811,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z754 u80 80),(R Z4382 u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1700 65),(R Z5195 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2448,(R Z5549 u93 93),Z2448,Z2448⟩,⟨Z3427,(R Z7217 u28 28),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3505,(R Z7322 u28 28),(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R Z4470 u36 36),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,(R Z5226 u93 93),Z1758,Z1758⟩,⟨(R u57 Z2509 57),(R Z5573 u93 93),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3718,(R Z7613 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1084 30),(R Z4925 u36 36),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u118 Z1956 118),(R Z5322 u90 90),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2719,(R Z5670 u36 36),Z2719,Z2719⟩⟩,⟨⟨Z387,Z3868,(R Z7847 u104 104),Z387⟩,⟨(R u57 Z1250 57),Z5038,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2198,(R Z5387 u90 90),Z2198,Z2198⟩,⟨Z2888,Z5814,Z2888,Z2888⟩⟩,⟨⟨Z609,(R (R Z4266 u36 36) u90 90),Z609,Z609⟩,⟨Z1557,(R (R Z5131 u36 36) u84 84),Z1557,Z1557⟩,⟨(R (R Z2316 u46 46) u61 61),Z5494,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6884,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3551,(R (R Z7456 u80 80) u104 104),(R u65 Z27 65)⟩,⟨(R Z915 u90 90),Z4539,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1796,Z5243,Z1796,Z1796⟩,⟨Z2576,(R Z5590 u36 36),Z2576,Z2576⟩⟩,⟨⟨Z290,Z3754,(R Z7685 u116 116),Z290⟩,⟨(R u7 Z1137 7),(R Z4945 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R (R Z5338 u90 90) u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u118 Z2800 118) 126),(R Z5686 u36 36),(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩⟩,⟨⟨Z436,(R Z4067 u93 93),Z436,Z436⟩,⟨Z1369,(R Z5072 u84 84),Z1369,Z1369⟩,⟨Z2224,(R Z5404 u90 90),Z2224,Z2224⟩,⟨(R u121 Z2957 121),Z5860,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4292 u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1600 u93 93),(R Z5152 u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2406,(R Z5520 u93 93),Z2406,Z2406⟩,⟨Z3339,Z6900,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,Z7508,(R u1 Z44 1)⟩,⟨(R Z966 u84 84),Z4610,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1866 u104 104),Z5265,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2629,Z5610,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z316 7),Z3789,(R (R Z7746 u28 28) u116 116),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R Z4971 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),(R (R Z5354 u36 36) u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2830,(R Z5702 u36 36),Z2830,Z2830⟩⟩,⟨⟨Z512,(R Z4159 u84 84),Z512,Z512⟩,⟨Z1389,(R (R Z5088 u84 84) u93 93),Z1389,Z1389⟩,⟨Z2243,(R Z5420 u93 93),Z2243,Z2243⟩,⟨(R u121 Z3045 121),(R (R Z6791 u80 80) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4330,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5178 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2432,(R Z5536 u93 93),Z2432,Z2432⟩,⟨Z3385,Z7091,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3671,(R Z7564 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,Z4691,Z1032,Z1032⟩,⟨Z1911,Z5297,Z1911,Z1911⟩,⟨(R Z2663 u116 116),Z5649,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z333 71),Z3829,(R Z7801 u116 116),(R u71 Z333 71)⟩,⟨Z1212,(R Z4992 u36 36),Z1212,Z1212⟩,⟨Z2145,(R Z5370 u90 90),Z2145,Z2145⟩,⟨Z2860,Z5771,Z2860,Z2860⟩⟩,⟨⟨(R u76 Z576 76),Z4227,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1464,(R (R Z5111 u84 84) u93 93),Z1464,Z1464⟩,⟨(R u76 Z2277 76),(R Z5450 u36 36),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z6816 u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z780 u12 12),(R Z4394 u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1712,(R Z5199 u90 90),Z1712,Z1712⟩,⟨Z2452,(R Z5553 u93 93),Z2452,Z2452⟩,⟨Z3443,(R Z7225 u116 116),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3519,(R Z7398 u80 80),(R u1 Z14 1)⟩,⟨Z868,(R Z4482 u36 36),Z868,Z868⟩,⟨Z1762,(R Z5230 u93 93),Z1762,Z1762⟩,⟨(R u57 Z2525 57),(R Z5577 u93 93),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3726,(R Z7626 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,Z4931,Z1103,Z1103⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5326 u90 90),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5674 u36 36),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z396 1),Z3882,(R Z7851 u116 116),(R u1 Z396 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5059 u84 84) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2207,(R Z5391 u90 90),Z2207,Z2207⟩,⟨(R (R Z2904 u54 54) u64 64),Z5841,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z623,(R Z4274 u90 90),Z623,Z623⟩,⟨Z1566,(R (R Z5135 u36 36) u84 84),Z1566,Z1566⟩,⟨(R Z2321 u61 61),Z5502,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3317,Z6888,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R Z7471 u80 80),(R u65 Z31 65)⟩,⟨Z924,Z4562,Z924,Z924⟩,⟨Z1805,(R Z5247 u36 36),Z1805,Z1805⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5594 u36 36),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z295,Z3759,(R Z7691 u28 28),Z295⟩,⟨(R u7 Z1145 7),(R Z4949 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R Z5342 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u118 Z2809 118) 126),(R Z5690 u36 36),(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩⟩,⟨⟨Z460,Z4118,Z460,Z460⟩,⟨Z1374,(R (R (R Z5076 u36 36) u84 84) u90 90),Z1374,Z1374⟩,⟨Z2230,(R Z5408 u90 90),Z2230,Z2230⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z5868,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u30 Z666 30),(R Z4298 u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1604,(R Z5156 u84 84),Z1604,Z1604⟩,⟨Z2411,(R (R Z5524 u36 36) u93 93),Z2411,Z2411⟩,⟨Z3353,(R Z6961 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,(R Z7520 u116 116),(R u65 Z64 65)⟩,⟨Z971,Z4623,Z971,Z971⟩,⟨(R (R Z1870 u104 104) u116 116),Z5270,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2635,Z5617,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z320 71),Z3803,(R (R Z7754 u28 28) u104 104),(R u71 Z320 71)⟩,⟨Z1189,(R Z4975 u93 93),Z1189,Z1189⟩,⟨(R u57 Z2102 57),(R (R Z5358 u36 36) u90 90),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2836,(R Z5707 u36 36),Z2836,Z2836⟩⟩,⟨⟨(R Z518 u12 12),(R Z4179 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1393,(R Z5096 u84 84),Z1393,Z1393⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5425 u93 93),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u121 Z3055 121),Z6800,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4340,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R Z5182 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2437,(R Z5540 u93 93),Z2437,Z2437⟩,⟨Z3412,Z7104,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3689,(R Z7586 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,Z4716,Z1049,Z1049⟩,⟨Z1921,Z5306,Z1921,Z1921⟩,⟨Z2668,(R Z5656 u36 36),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z337 7),Z3835,(R Z7815 u116 116),(R u7 Z337 7)⟩,⟨Z1224,(R Z4998 u36 36),Z1224,Z1224⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5375 u90 90),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2866,Z5785,Z2866,Z2866⟩⟩,⟨⟨(R u76 Z586 76),Z4243,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5115 u36 36) u84 84),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u76 Z2281 76),Z5462,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z6835,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4402 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u36 36),(R Z5203 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2461,(R Z5557 u93 93),Z2461,Z2461⟩,⟨Z3449,(R (R Z7255 u28 28) u116 116),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3527,(R Z7412 u80 80),(R u1 Z18 1)⟩,⟨Z879,(R Z4491 u36 36),Z879,Z879⟩,⟨Z1779,(R Z5234 u93 93),Z1779,Z1779⟩,⟨(R u121 Z2542 121),(R Z5581 u93 93),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z267,Z3733,(R Z7630 u116 116),Z267⟩,⟨Z1114,(R Z4937 u90 90),Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R (R Z5330 u90 90) u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u118 Z2748 118),(R Z5678 u36 36),(R u118 Z2748 118),(R u118 Z2748 118)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3911 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1353,(R Z5064 u84 84),Z1353,Z1353⟩,⟨Z2213,(R Z5396 u90 90),Z2213,Z2213⟩,⟨(R u57 Z2940 57),Z5846,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4282 u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1577,(R Z5142 u84 84),Z1577,Z1577⟩,⟨Z2339,(R Z5512 u93 93),Z2339,Z2339⟩,⟨Z3322,Z6892,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z35,Z3591,Z7490,Z35⟩,⟨Z940,Z4582,Z940,Z940⟩,⟨Z1815,(R Z5251 u36 36),Z1815,Z1815⟩,⟨(R (R Z2610 u116 116) u122 122),Z5599,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z304 7),Z3775,(R Z7723 u104 104),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),Z4957,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2044,(R Z5346 u90 90),Z2044,Z2044⟩,⟨(R u126 (R u118 Z2816 118) 126),(R Z5694 u36 36),(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4131 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1378,(R (R Z5080 u84 84) u90 90),Z1378,Z1378⟩,⟨Z2235,(R Z5412 u90 90),Z2235,Z2235⟩,⟨(R u57 Z3021 57),Z6713,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z4306 u90 90),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u30 Z1620 30),(R Z5164 u84 84),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2423,(R (R Z5528 u36 36) u93 93),Z2423,Z2423⟩,⟨Z3372,(R Z6993 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,Z7535,(R u65 Z68 65)⟩,⟨Z977,Z4643,Z977,Z977⟩,⟨Z1879,Z5277,Z1879,Z1879⟩,⟨Z2655,Z5624,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z325 71),Z3809,(R (R Z7764 u28 28) u116 116),(R u71 Z325 71)⟩,⟨Z1197,(R Z4979 u36 36),Z1197,Z1197⟩,⟨(R u121 Z2119 121),(R (R Z5362 u36 36) u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2850,Z5736,Z2850,Z2850⟩⟩,⟨⟨(R u76 Z525 76),(R Z4191 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1439 76),(R (R (R Z5103 u36 36) u84 84) u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2269,(R Z5429 u93 93),Z2269,Z2269⟩,⟨(R u121 Z3059 121),(R Z6804 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4366,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R Z5190 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2441,(R Z5544 u93 93),Z2441,Z2441⟩,⟨Z3420,(R Z7158 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3694,(R Z7591 u28 28),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1074 u93 93),(R (R Z4907 u84 84) u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1925,(R Z5314 u90 90),Z1925,Z1925⟩,⟨Z2675,(R Z5660 u36 36),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z341 7),Z3858,Z7827,(R u7 Z341 7)⟩,⟨(R Z1231 u84 84),Z5019,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5379 u90 90),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z2873,Z5796,Z2873,Z2873⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4255 u90 90),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5123 u84 84),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2285,Z5476,Z2285,Z2285⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6854 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z828 1),(R Z4411 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1746,(R Z5207 u90 90),Z1746,Z1746⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5564 u93 93),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3472,(R Z7270 u116 116),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R Z7292 u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z4423 u36 36),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1753,(R (R Z5223 u36 36) u93 93),Z1753,Z1753⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z5570 u93 93),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u76 Z185 76),Z3712,(R Z7596 u28 28),(R u76 Z185 76)⟩,⟨Z1079,Z4922,Z1079,Z1079⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5319 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2689 u36 36),(R Z5665 u36 36),(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u71 Z363 71),Z3863,(R Z7840 u116 116),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),Z5032,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,(R Z5384 u90 90),Z2189,Z2189⟩,⟨Z2878,Z5804,Z2878,Z2878⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4261 u90 90),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1553,(R (R Z5128 u36 36) u84 84),Z1553,Z1553⟩,⟨Z2295,Z5490,Z2295,Z2295⟩,⟨Z3256,Z6878,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3546,(R Z7420 u80 80),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4510 u36 36),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1791,Z5239,Z1791,Z1791⟩,⟨(R u121 Z2551 121),(R Z5587 u36 36),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z287,Z3750,(R Z7665 u116 116),Z287⟩,⟨Z1129,(R Z4942 u90 90),Z1129,Z1129⟩,⟨(R u7 Z1995 7),(R (R Z5335 u90 90) u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2761,(R Z5683 u36 36),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z428 65),(R Z4060 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),(R Z5069 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2221,(R Z5401 u90 90),Z2221,Z2221⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5854,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z652,(R Z4288 u90 90),Z652,Z652⟩,⟨Z1586,(R Z5149 u84 84),Z1586,Z1586⟩,⟨Z2401,(R Z5517 u93 93),Z2401,Z2401⟩,⟨Z3333,Z6897,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3611,(R Z7499 u116 116),(R u1 Z40 1)⟩,⟨Z958,Z4598,Z958,Z958⟩,⟨Z1853,(R Z5256 u36 36),Z1853,Z1853⟩,⟨Z2620,Z5607,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z310 7),Z3784,(R Z7732 u116 116),(R u7 Z310 7)⟩,⟨(R u71 Z1169 71),(R Z4968 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2055 u36 36),(R Z5351 u90 90),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2827,(R Z5699 u36 36),Z2827,Z2827⟩⟩,⟨⟨Z493,(R Z4150 u84 84),Z493,Z493⟩,⟨Z1386,(R (R Z5085 u84 84) u90 90),Z1386,Z1386⟩,⟨Z2240,(R Z5417 u90 90),Z2240,Z2240⟩,⟨(R u57 Z3032 57),(R Z6779 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4314 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5175 u84 84),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2429,(R Z5533 u93 93),Z2429,Z2429⟩,⟨Z3380,(R Z7032 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3663,Z7561,Z88⟩,⟨Z989,Z4670,Z989,Z989⟩,⟨Z1897,Z5292,Z1897,Z1897⟩,⟨(R Z2660 u116 116),Z5636,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3826,(R Z7788 u104 104),(R u71 Z330 71)⟩,⟨Z1206,Z4987,Z1206,Z1206⟩,⟨(R u121 Z2128 121),(R Z5367 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2857,Z5755,Z2857,Z2857⟩⟩,⟨⟨Z545,(R Z4206 u36 36),Z545,Z545⟩,⟨(R u30 Z1455 30),(R (R Z5108 u84 84) u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2274,Z5438,Z2274,Z2274⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6813 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z768,(R Z4386 u93 93),Z768,Z768⟩,⟨(R u65 Z1701 65),(R (R Z5196 u36 36) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2449,(R Z5550 u93 93),Z2449,Z2449⟩,⟨Z3428,Z7220,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3506,Z7329,(R u1 Z11 1)⟩,⟨(R u65 Z856 65),(R Z4475 u36 36),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1759,(R Z5227 u93 93),Z1759,Z1759⟩,⟨(R u57 Z2512 57),(R Z5574 u93 93),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3719,Z7614,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1087 30),Z4928,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1957,(R Z5323 u90 90),Z1957,Z1957⟩,⟨Z2731,(R Z5671 u36 36),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z389 1),Z3875,(R (R Z7848 u104 104) u116 116),(R u1 Z389 1)⟩,⟨(R u57 Z1251 57),Z5040,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2200,(R Z5388 u90 90),Z2200,Z2200⟩,⟨Z2897,Z5835,Z2897,Z2897⟩⟩,⟨⟨Z615,(R (R Z4267 u36 36) u90 90),Z615,Z615⟩,⟨Z1558,(R (R Z5132 u36 36) u84 84),Z1558,Z1558⟩,⟨(R (R Z2318 u46 46) u61 61),Z5495,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6885,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3564,(R Z7457 u80 80),(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4543,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1797,Z5244,Z1797,Z1797⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5591 u36 36),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z291,Z3756,Z7686,Z291⟩,⟨(R u7 Z1139 7),(R Z4946 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R (R Z5339 u90 90) u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u118 Z2803 118) 126),(R Z5687 u36 36),(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩⟩,⟨⟨Z440,(R Z4068 u93 93),Z440,Z440⟩,⟨Z1370,(R (R Z5073 u84 84) u90 90),Z1370,Z1370⟩,⟨Z2225,(R Z5405 u90 90),Z2225,Z2225⟩,⟨(R u121 Z2961 121),Z5861,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z657,(R Z4294 u90 90),Z657,Z657⟩,⟨(R Z1601 u93 93),(R Z5153 u84 84),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2407,(R (R Z5521 u36 36) u93 93),Z2407,Z2407⟩,⟨Z3341,Z6910,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R Z7512 u28 28),(R u1 Z45 1)⟩,⟨(R Z967 u84 84),Z4614,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5266,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2630,Z5611,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z317 7),Z3799,(R Z7751 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R Z4972 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),(R (R Z5355 u36 36) u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2832,(R Z5703 u36 36),Z2832,Z2832⟩⟩,⟨⟨(R Z514 u12 12),(R Z4163 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1390,(R Z5089 u84 84),Z1390,Z1390⟩,⟨Z2245,(R Z5421 u93 93),Z2245,Z2245⟩,⟨(R u121 Z3046 121),Z6793,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4332,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z5179 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2433,(R Z5537 u93 93),Z2433,Z2433⟩,⟨Z3386,(R Z7093 u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3672,(R Z7568 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1034,Z4702,Z1034,Z1034⟩,⟨Z1914,Z5298,Z1914,Z1914⟩,⟨(R Z2664 u116 116),Z5650,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z334,Z3830,(R Z7806 u116 116),Z334⟩,⟨Z1217,(R Z4994 u36 36),Z1217,Z1217⟩,⟨Z2151,(R Z5371 u90 90),Z2151,Z2151⟩,⟨Z2862,Z5778,Z2862,Z2862⟩⟩,⟨⟨(R u76 Z580 76),Z4230,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1473 u61 61),(R (R Z5112 u84 84) u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u76 Z2278 76),(R Z5452 u36 36),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6817,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z782,(R Z4395 u93 93),Z782,Z782⟩,⟨Z1718,(R Z5200 u90 90),Z1718,Z1718⟩,⟨Z2453,(R Z5554 u93 93),Z2453,Z2453⟩,⟨Z3445,Z7231,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3521,(R Z7400 u80 80),(R u1 Z15 1)⟩,⟨Z873,(R Z4485 u36 36),Z873,Z873⟩,⟨Z1763,(R Z5231 u93 93),Z1763,Z1763⟩,⟨(R u121 Z2535 121),(R Z5578 u93 93),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3727,Z7627,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,Z4934,Z1105,Z1105⟩,⟨Z1977,(R (R Z5327 u90 90) u93 93),Z1977,Z1977⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5675 u36 36),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z3883,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1305 30),(R (R Z5061 u36 36) u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2209,(R Z5393 u90 90),Z2209,Z2209⟩,⟨(R u118 Z2908 118),Z5842,(R u118 Z2908 118),(R u118 Z2908 118)⟩⟩,⟨⟨Z625,(R Z4275 u90 90),Z625,Z625⟩,⟨Z1571,(R (R Z5136 u36 36) u84 84),Z1571,Z1571⟩,⟨Z2332,(R (R Z5509 u36 36) u93 93),Z2332,Z2332⟩,⟨Z3318,Z6889,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,(R Z7483 u80 80),(R u65 Z32 65)⟩,⟨Z926,Z4563,Z926,Z926⟩,⟨Z1808,(R Z5248 u36 36),Z1808,Z1808⟩,⟨(R u118 Z2592 118),(R Z5595 u36 36),(R u118 Z2592 118),(R u118 Z2592 118)⟩⟩,⟨⟨Z296,Z3760,(R (R Z7692 u28 28) u104 104),Z296⟩,⟨(R u7 Z1146 7),(R Z4950 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z5343 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u118 Z2812 118) 126),(R Z5691 u36 36),(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4123 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1375,(R (R Z5077 u84 84) u90 90),Z1375,Z1375⟩,⟨Z2232,(R Z5409 u90 90),Z2232,Z2232⟩,⟨Z3018,Z5869,Z3018,Z3018⟩⟩,⟨⟨(R u30 Z669 30),(R Z4299 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1605 u93 93),(R Z5157 u84 84),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2413,(R (R Z5525 u36 36) u93 93),Z2413,Z2413⟩,⟨Z3355,(R Z6972 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R Z7524 u28 28),(R u65 Z65 65)⟩,⟨Z973,Z4627,Z973,Z973⟩,⟨Z1871,Z5271,Z1871,Z1871⟩,⟨Z2638,Z5618,Z2638,Z2638⟩⟩,⟨⟨(R u71 Z321 71),Z3805,(R (R Z7757 u28 28) u116 116),(R u71 Z321 71)⟩,⟨Z1191,(R Z4976 u93 93),Z1191,Z1191⟩,⟨(R u121 Z2112 121),(R (R Z5359 u36 36) u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2839,Z5719,Z2839,Z2839⟩⟩,⟨⟨Z519,(R Z4182 u84 84),Z519,Z519⟩,⟨(R u76 Z1426 76),(R Z5097 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5426 u93 93),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u121 Z3056 121),(R Z6801 u104 104),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4348,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1674 1),(R Z5183 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2438,(R Z5541 u93 93),Z2438,Z2438⟩,⟨Z3413,Z7106,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3690,(R Z7588 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1070 u93 93),Z4730,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1922,Z5310,Z1922,Z1922⟩,⟨Z2670,(R Z5657 u36 36),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z338 7),Z3837,(R Z7817 u116 116),(R u7 Z338 7)⟩,⟨Z1228,Z5012,Z1228,Z1228⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5376 u90 90),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2868,Z5786,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z587 76),Z4247,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5117 u84 84),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2282,Z5469,Z2282,Z2282⟩,⟨Z3211,(R Z6837 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z817 1),(R Z4403 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1735 u36 36),(R Z5204 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2463,(R Z5558 u93 93),Z2463,Z2463⟩,⟨Z3469,Z7262,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R (R Z7413 u28 28) u80 80),(R u65 Z19 65)⟩,⟨Z880,(R Z4494 u36 36),Z880,Z880⟩,⟨(R Z1787 u36 36),(R Z5235 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2544 121),(R Z5582 u93 93),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z268,Z3735,Z7631,Z268⟩,⟨(R u118 Z1115 118),(R (R Z4938 u90 90) u93 93),(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨(R u7 Z1987 7),(R (R Z5331 u90 90) u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u118 Z2749 118),(R Z5679 u36 36),(R u118 Z2749 118),(R u118 Z2749 118)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3927 u36 36),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5065 u84 84),Z1358,Z1358⟩,⟨Z2216,(R Z5397 u90 90),Z2216,Z2216⟩,⟨(R u57 Z2941 57),Z5849,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z647,(R Z4283 u90 90),Z647,Z647⟩,⟨Z1578,(R Z5144 u84 84),Z1578,Z1578⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5513 u93 93),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3323,Z6893,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3598,(R Z7491 u28 28),(R u1 Z36 1)⟩,⟨Z941,Z4586,Z941,Z941⟩,⟨Z1816,(R Z5252 u36 36),Z1816,Z1816⟩,⟨Z2613,Z5601,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z305 7),Z3776,(R (R Z7725 u104 104) u116 116),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),Z4962,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2050,(R Z5347 u90 90),Z2050,Z2050⟩,⟨(R u126 (R u118 Z2818 118) 126),(R Z5695 u36 36),(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4134 u84 84) u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1379,(R (R Z5081 u84 84) u90 90),Z1379,Z1379⟩,⟨Z2236,(R Z5413 u90 90),Z2236,Z2236⟩,⟨(R u57 Z3022 57),Z6757,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z4307 u90 90),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1637,(R Z5166 u84 84),Z1637,Z1637⟩,⟨Z2425,(R (R Z5529 u36 36) u93 93),Z2425,Z2425⟩,⟨Z3373,(R Z6995 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3647,(R Z7537 u116 116),(R u65 Z69 65)⟩,⟨Z980,Z4646,Z980,Z980⟩,⟨Z1885,Z5278,Z1885,Z1885⟩,⟨Z2656,Z5626,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z326 71),Z3818,(R (R Z7766 u28 28) u116 116),(R u71 Z326 71)⟩,⟨Z1200,Z4980,Z1200,Z1200⟩,⟨(R u121 Z2121 121),(R Z5363 u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2851,Z5742,Z2851,Z2851⟩⟩,⟨⟨(R u76 Z526 76),(R Z4192 u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5104 u84 84) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2270,(R Z5431 u36 36),Z2270,Z2270⟩,⟨(R u121 Z3060 121),Z6807,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4370 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),(R Z5191 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2443,(R Z5546 u93 93),Z2443,Z2443⟩,⟨Z3422,Z7208,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3696,(R (R Z7592 u28 28) u104 104),(R Z164 u36 36)⟩,⟨(R Z1075 u93 93),(R Z4908 u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1928,(R (R Z5315 u36 36) u90 90),Z1928,Z1928⟩,⟨Z2677,(R Z5661 u36 36),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z342 7),Z3859,(R Z7832 u116 116),(R u7 Z342 7)⟩,⟨(R Z1233 u84 84),Z5022,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5380 u90 90),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z2874,Z5797,Z2874,Z2874⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z4257 u90 90) u93 93),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5124 u84 84),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u76 Z2286 76),Z5478,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6861 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4414 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1749,(R Z5208 u93 93),Z1749,Z1749⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5566 u93 93),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3475,(R Z7273 u104 104),Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,(R Z7303 u80 80),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z4443,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1754,(R Z5224 u93 93),Z1754,Z1754⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R Z5571 u93 93),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩⟩,⟨⟨(R Z190 u84 84),Z3713,(R Z7603 u116 116),(R Z190 u84 84)⟩,⟨(R u30 Z1081 30),(R Z4923 u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5320 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2690 u36 36),(R Z5668 u36 36),(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u71 Z366 71),Z3864,(R (R Z7844 u104 104) u116 116),(R u71 Z366 71)⟩,⟨(R u57 Z1244 57),Z5036,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2194,(R Z5385 u90 90),Z2194,Z2194⟩,⟨Z2884,Z5806,Z2884,Z2884⟩⟩,⟨⟨Z599,(R Z4262 u90 90),Z599,Z599⟩,⟨Z1554,(R (R Z5129 u36 36) u84 84),Z1554,Z1554⟩,⟨Z2306,Z5492,Z2306,Z2306⟩,⟨Z3257,(R Z6881 u116 116),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3547,(R (R Z7421 u80 80) u116 116),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R Z4511 u36 36),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1793,Z5240,Z1793,Z1793⟩,⟨Z2556,(R Z5588 u36 36),Z2556,Z2556⟩⟩,⟨⟨Z288,Z3752,Z7672,Z288⟩,⟨(R u7 Z1132 7),(R Z4943 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R (R Z5336 u90 90) u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2764,(R Z5684 u36 36),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z430 65),(R Z4065 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1366 u28 28),(R Z5070 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2222,(R Z5402 u90 90),Z2222,Z2222⟩,⟨(R u121 Z2955 121),Z5855,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z653,(R Z4290 u90 90),Z653,Z653⟩,⟨Z1588,(R Z5150 u84 84),Z1588,Z1588⟩,⟨Z2402,(R Z5518 u93 93),Z2402,Z2402⟩,⟨Z3335,Z6898,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,Z7501,(R u1 Z41 1)⟩,⟨Z961,Z4602,Z961,Z961⟩,⟨Z1859,(R Z5257 u36 36),Z1859,Z1859⟩,⟨Z2623,Z5608,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z314 7),Z3786,(R Z7742 u28 28),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R Z4969 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2056 u36 36),(R (R Z5352 u36 36) u90 90),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2828,(R Z5700 u36 36),Z2828,Z2828⟩⟩,⟨⟨Z506,(R Z4154 u84 84),Z506,Z506⟩,⟨Z1387,(R (R Z5086 u84 84) u90 90),Z1387,Z1387⟩,⟨Z2241,(R Z5418 u93 93),Z2241,Z2241⟩,⟨(R u57 Z3033 57),(R Z6780 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4322 u36 36),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5176 u84 84),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2430,(R Z5534 u93 93),Z2430,Z2430⟩,⟨Z3382,Z7064,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3665,(R Z7562 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z992 u28 28),Z4671,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1905,Z5293,Z1905,Z1905⟩,⟨(R Z2661 u116 116),Z5642,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3827,Z7791,(R u71 Z331 71)⟩,⟨Z1207,Z4989,Z1207,Z1207⟩,⟨Z2131,(R Z5368 u90 90),Z2131,Z2131⟩,⟨Z2858,Z5758,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z574 76),(R Z4207 u36 36),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1458,(R (R Z5109 u84 84) u93 93),Z1458,Z1458⟩,⟨(R u76 Z2275 76),(R Z5445 u36 36),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6814,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z774,(R Z4390 u93 93),Z774,Z774⟩,⟨(R u65 Z1703 65),(R Z5197 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2450,(R Z5551 u93 93),Z2450,Z2450⟩,⟨Z3430,Z7223,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3512,(R Z7375 u116 116),(R u1 Z12 1)⟩,⟨Z859,(R Z4477 u36 36),Z859,Z859⟩,⟨Z1760,(R Z5228 u93 93),Z1760,Z1760⟩,⟨(R u57 Z2518 57),(R Z5575 u93 93),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3722,Z7615,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z4929,Z1088,Z1088⟩,⟨(R u118 Z1960 118),(R Z5324 u90 90),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2735,(R Z5672 u36 36),Z2735,Z2735⟩⟩,⟨⟨(R u1 Z392 1),Z3880,(R Z7849 u116 116),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R (R Z5057 u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2204,(R Z5389 u90 90),Z2204,Z2204⟩,⟨(R (R Z2899 u54 54) u64 64),Z5839,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z620,(R Z4269 u90 90),Z620,Z620⟩,⟨Z1560,(R (R Z5133 u36 36) u84 84),Z1560,Z1560⟩,⟨(R (R Z2319 u46 46) u61 61),Z5496,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6886 u80 80),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3568,(R Z7458 u80 80),(R u65 Z29 65)⟩,⟨Z917,Z4548,Z917,Z917⟩,⟨Z1799,Z5245,Z1799,Z1799⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5592 u36 36),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z293,Z3757,(R Z7689 u28 28),Z293⟩,⟨(R u7 Z1141 7),(R Z4947 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R (R Z5340 u36 36) u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u118 Z2806 118) 126),(R Z5688 u36 36),(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩⟩,⟨⟨Z450,Z4086,Z450,Z450⟩,⟨Z1372,(R (R (R Z5074 u84 84) u90 90) u93 93),Z1372,Z1372⟩,⟨Z2226,(R Z5406 u90 90),Z2226,Z2226⟩,⟨(R u121 Z2962 121),Z5864,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z663,(R Z4295 u90 90),Z663,Z663⟩,⟨(R Z1602 u93 93),(R Z5154 u84 84),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2408,(R (R Z5522 u36 36) u93 93),Z2408,Z2408⟩,⟨Z3351,Z6928,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,Z7516,(R u65 Z62 65)⟩,⟨(R Z968 u84 84),Z4615,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1868 u116 116),Z5267,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2632,Z5615,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z318 71),Z3800,(R (R Z7752 u28 28) u116 116),(R u71 Z318 71)⟩,⟨Z1182,(R Z4973 u93 93),Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R (R Z5356 u36 36) u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2833,(R Z5704 u36 36),Z2833,Z2833⟩⟩,⟨⟨(R Z515 u12 12),(R Z4170 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1391,(R Z5093 u84 84),Z1391,Z1391⟩,⟨Z2248,(R Z5422 u93 93),Z2248,Z2248⟩,⟨(R u121 Z3047 121),Z6795,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4334,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1668 1),(R Z5180 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2434,(R Z5538 u93 93),Z2434,Z2434⟩,⟨Z3388,(R Z7097 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3675,(R Z7578 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,Z4706,Z1044,Z1044⟩,⟨Z1919,Z5301,Z1919,Z1919⟩,⟨Z2665,(R Z5654 u36 36),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z335 7),Z3831,(R Z7808 u104 104),(R u7 Z335 7)⟩,⟨Z1222,(R Z4996 u36 36),Z1222,Z1222⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5372 u90 90),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2863,Z5780,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z581 76),Z4231,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5113 u84 84) u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2279,(R Z5453 u36 36),Z2279,Z2279⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z6829 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R Z783 u12 12),(R Z4398 u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1729,(R Z5201 u90 90),Z1729,Z1729⟩,⟨Z2454,(R Z5555 u93 93),Z2454,Z2454⟩,⟨Z3446,(R Z7250 u28 28),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3522,(R (R Z7401 u28 28) u80 80),(R u1 Z16 1)⟩,⟨Z875,(R Z4487 u36 36),Z875,Z875⟩,⟨Z1764,(R Z5232 u93 93),Z1764,Z1764⟩,⟨(R u121 Z2538 121),(R Z5579 u93 93),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3729,(R Z7628 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u118 Z1106 118),Z4935,(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨(R u7 Z1981 7),(R (R (R Z5328 u36 36) u90 90) u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5676 u36 36),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z402 1),Z3884,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5062 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2210,(R Z5394 u90 90),Z2210,Z2210⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z5844,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z629,(R Z4278 u90 90),Z629,Z629⟩,⟨Z1572,(R Z5138 u84 84),Z1572,Z1572⟩,⟨Z2334,(R Z5510 u93 93),Z2334,Z2334⟩,⟨Z3319,Z6890,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3575,(R (R Z7484 u80 80) u116 116),(R u65 Z33 65)⟩,⟨Z935,Z4566,Z935,Z935⟩,⟨Z1813,(R Z5249 u36 36),Z1813,Z1813⟩,⟨Z2596,(R Z5596 u36 36),Z2596,Z2596⟩⟩,⟨⟨Z298,Z3762,(R (R Z7695 u28 28) u116 116),Z298⟩,⟨(R u7 Z1148 7),(R Z4951 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2024 u104 104),(R Z5344 u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R u118 Z2813 118) 126),(R Z5692 u36 36),(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4126 u84 84) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1376,(R (R Z5078 u84 84) u90 90),Z1376,Z1376⟩,⟨Z2233,(R Z5410 u90 90),Z2233,Z2233⟩,⟨(R u57 Z3019 57),Z5871,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z683,(R Z4300 u90 90),Z683,Z683⟩,⟨Z1606,(R Z5158 u84 84),Z1606,Z1606⟩,⟨Z2418,(R (R Z5526 u36 36) u93 93),Z2418,Z2418⟩,⟨Z3357,Z6976,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R (R Z7526 u28 28) u104 104),(R u65 Z66 65)⟩,⟨Z974,Z4630,Z974,Z974⟩,⟨Z1873,Z5275,Z1873,Z1873⟩,⟨Z2651,Z5619,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z322 71),Z3806,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u71 Z322 71)⟩,⟨Z1193,(R Z4977 u93 93),Z1193,Z1193⟩,⟨(R u121 Z2115 121),(R (R Z5360 u36 36) u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2846,Z5723,Z2846,Z2846⟩⟩,⟨⟨(R u76 Z522 76),(R Z4186 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1427,(R Z5101 u84 84),Z1427,Z1427⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5427 u93 93),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u121 Z3057 121),Z6802,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4350,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1675 1),(R Z5184 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2439,(R Z5542 u93 93),Z2439,Z2439⟩,⟨Z3415,(R (R Z7135 u28 28) u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3691,(R Z7589 u28 28),Z141⟩,⟨Z1072,(R Z4904 u84 84),Z1072,Z1072⟩,⟨Z1923,Z5312,Z1923,Z1923⟩,⟨Z2671,(R Z5658 u36 36),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z339 7),Z3840,(R (R Z7825 u104 104) u116 116),(R u7 Z339 7)⟩,⟨(R Z1229 u84 84),Z5014,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2171,(R Z5377 u90 90),Z2171,Z2171⟩,⟨Z2869,Z5790,Z2869,Z2869⟩⟩,⟨⟨(R u76 Z588 76),Z4251,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5118 u84 84),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u76 Z2283 76),Z5472,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3231,(R (R Z6846 u28 28) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z823 1),(R Z4407 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1740,(R Z5205 u90 90),Z1740,Z1740⟩,⟨Z2472,(R Z5560 u93 93),Z2472,Z2472⟩,⟨Z3470,(R Z7263 u116 116),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3530,(R Z7416 u80 80),(R u65 Z20 65)⟩,⟨Z882,(R Z4497 u36 36),Z882,Z882⟩,⟨(R Z1788 u36 36),Z5236,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2547 121),(R Z5583 u93 93),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z269,Z3737,(R Z7633 u28 28),Z269⟩,⟨(R u118 Z1118 118),(R Z4939 u90 90),(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R u7 Z1990 7),(R (R Z5332 u90 90) u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u118 Z2755 118),(R Z5680 u36 36),(R u118 Z2755 118),(R u118 Z2755 118)⟩⟩,⟨⟨(R u65 Z422 65),Z3967,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1362 u28 28),(R Z5066 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2217,(R Z5398 u90 90),Z2217,Z2217⟩,⟨(R u57 Z2945 57),Z5850,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4285 u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1579,(R Z5145 u84 84),Z1579,Z1579⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5514 u93 93),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3324,Z6894,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3606,(R Z7496 u104 104),(R u1 Z37 1)⟩,⟨Z942,Z4587,Z942,Z942⟩,⟨Z1817,(R Z5253 u36 36),Z1817,Z1817⟩,⟨Z2616,Z5602,Z2616,Z2616⟩⟩,⟨⟨(R u7 Z306 7),Z3778,Z7727,(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),Z4965,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2052 u36 36),(R Z5348 u90 90),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u118 Z2821 118),(R Z5696 u36 36),(R u118 Z2821 118),(R u118 Z2821 118)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4142 u36 36) u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1381,(R (R Z5082 u84 84) u90 90),Z1381,Z1381⟩,⟨Z2237,(R Z5414 u90 90),Z2237,Z2237⟩,⟨(R u57 Z3029 57),Z6761,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z4309 u90 90),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5168 u84 84),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2426,(R (R Z5530 u36 36) u93 93),Z2426,Z2426⟩,⟨Z3375,(R (R Z6996 u28 28) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R Z7544 u116 116),(R u65 Z70 65)⟩,⟨Z982,Z4651,Z982,Z982⟩,⟨Z1893,Z5279,Z1893,Z1893⟩,⟨Z2657,Z5627,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z327 71),Z3823,(R (R Z7768 u28 28) u116 116),(R u71 Z327 71)⟩,⟨Z1201,Z4981,Z1201,Z1201⟩,⟨(R u121 Z2123 121),(R Z5364 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2852,Z5748,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z529 76),(R Z4198 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u30 Z1449 30),(R (R Z5105 u84 84) u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2271,Z5434,Z2271,Z2271⟩,⟨Z3069,(R Z6808 u28 28),Z3069,Z3069⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4374 u36 36) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),(R Z5193 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2444,(R Z5547 u93 93),Z2444,Z2444⟩,⟨Z3424,(R Z7210 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3707,(R Z7593 u28 28),(R (R Z165 u12 12) u36 36)⟩,⟨Z1076,(R (R Z4909 u36 36) u84 84),Z1076,Z1076⟩,⟨Z1931,(R Z5316 u90 90),Z1931,Z1931⟩,⟨Z2679,(R Z5662 u36 36),Z2679,Z2679⟩⟩,⟨⟨(R u7 Z343 7),Z3860,(R (R Z7835 u104 104) u116 116),(R u7 Z343 7)⟩,⟨(R Z1234 u84 84),Z5023,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2186 u122 122),(R Z5381 u90 90),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2875,Z5799,Z2875,Z2875⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z4258 u90 90) u93 93),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5125 u84 84),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u76 Z2287 76),Z5480,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6866,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4418 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,(R Z5210 u36 36),Z1750,Z1750⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z5567 u93 93),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3489,Z7275,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39326 ok39326)
