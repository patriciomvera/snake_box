import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s40293 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 81369766297620) (lf 57349)) (node (lf 6375612447) (lf 1117019160485757030) (lf 6375612447) (lf 6375612447)) (node (lf 8523309111) (lf 1116998268757737530) (lf 8523309111) (lf 8523309111)) (node (lf 53332690018385) (lf 134700106776596) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9740205143287027277830) (lf 3277145) (lf 828755801064947750) (lf 9740205143287027277830)) (node (lf 10847144907794593103878) (lf 8633895967397272535068) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466157489772093574) (lf 126456722931776) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2040049) (lf 16845832224) (lf 2040049) (lf 2040049))) (node (node (lf 5436088337) (lf 864776894657298439) (lf 5436088337) (lf 5436088337)) (node (lf 8707709974640019669132) (lf 8043645201829859950636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 1026940568519524428) (lf 6375989319) (lf 6375989319)) (node (lf 132507191877809) (lf 134703463465030) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7896026205551489900678) (lf 105561572507655) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 169328347856932) (lf 1080962875072053300) (lf 169328347856932) (lf 169328347856932)) (node (lf 1108003719927611542) (lf 9150666047623862812768) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1941693) (lf 882780298318970888) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1204357) (lf 3211569) (lf 101165136347158) (lf 1204357)) (node (lf 35736342700049) (lf 819738703521300504) (lf 35736342700049) (lf 35736342700049)) (node (lf 5033730115) (lf 14362001466) (lf 5033730115) (lf 5033730115)) (node (lf 6778806307) (lf 1130488178931875862) (lf 6778806307) (lf 6778806307))) (node (node (lf 1155085) (lf 3457383) (lf 999890383050309670) (lf 1155085)) (node (lf 1515687) (lf 8265042150715703230492) (lf 1515687) (lf 1515687)) (node (lf 13490512069) (lf 8855473088855513284672) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023324234498218) (lf 1130500274499485732) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10134659219) (lf 12080021515) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 136350985551916) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 131955757547606) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007219) (lf 138001863344196) (lf 2007219) (lf 2007219))) (node (node (lf 84122774184073) (lf 1105996) (lf 84122774184073) (lf 84122774184073)) (node (lf 3691307031) (lf 105565330604086) (lf 3691307031) (lf 3691307031)) (node (lf 1794139) (lf 1130484879457419272) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 882806691161735176) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 936831191771381782) (lf 2483101701)) (node (lf 15235063971) (lf 1080947480969445400) (lf 15235063971) (lf 15235063971)) (node (lf 55530505150531) (lf 1053962166686400570) (lf 55530505150531) (lf 55530505150531)) (node (lf 195719848542276) (lf 137998776336406) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 385041) (lf 3252619) (lf 107764488273988) (lf 385041)) (node (lf 90067113590792198824411146) (lf 126454307012636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979607107) (lf 123158724870216) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826572574823) (lf 138001058676774) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 86321931657363) (lf 1053942377691824182) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702701) (lf 8633895980591412068404) (lf 11879702701) (lf 11879702701)) (node (lf 1080978823360086160) (lf 128658162139236) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8523817079) (lf 1130525565817438282) (lf 8523817079) (lf 8523817079))) (node (node (lf 85232590957989897477251082) (lf 15301927012) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115288719513) (lf 117659958689846) (lf 106115288719513) (lf 106115288719513)) (node (lf 794715) (lf 1103489669972656136) (lf 794715) (lf 794715)) (node (lf 3195149) (lf 8191291192222633558024) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221666949) (lf 3162443) (lf 108863999754272) (lf 13221666949)) (node (lf 12148056227) (lf 8855446045267516456984) (lf 12148056227) (lf 12148056227)) (node (lf 56630687948871) (lf 131949851967546) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 1103492969715548186) (lf 15503777959) (lf 15503777959))) (node (node (lf 1302663) (lf 83571943604235) (lf 1071965570348023878) (lf 1302663)) (node (lf 26941055082509) (lf 98967589650476) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996997) (lf 8855491107652069310536) (lf 5167996997) (lf 5167996997)) (node (lf 132507192090799) (lf 1130517867088445482) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47832447000599) (lf 131950724382778) (lf 47832447000599) (lf 47832447000599)) (node (lf 8855301943827497320592) (lf 12080218164) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232775721031) (lf 9150593984532266614870) (lf 52232775721031) (lf 52232775721031)) (node (lf 2039929) (lf 630578720528236552) (lf 2039929) (lf 2039929))) (node (node (lf 18143888187405) (lf 1008923973335646294) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559221) (lf 1026920779055136822) (lf 12953559221) (lf 12953559221)) (node (lf 105785658223678075989245982) (lf 134699569905676) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211543) (lf 828753600296828940) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548869) (lf 3227943) (lf 7305649324896429572116) (lf 548869)) (node (lf 253975) (lf 1117021359777448042) (lf 253975) (lf 253975)) (node (lf 11732696719620319854622) (lf 981894675969933370) (lf 11732696719620319854622) (lf 11732696719620319854622)) (node (lf 53332287299617) (lf 1130494775867523092) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 110511187435657) (lf 3244383) (lf 909828290939273254) (lf 110511187435657)) (node (lf 12282290339) (lf 981870486714007580) (lf 12282290339) (lf 12282290339)) (node (lf 48933166964805) (lf 12885934144) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 138001997414432) (lf 1925227) (lf 1925227))) (node (node (lf 14026940557) (lf 1116978478555529244) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 109962706092076) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 119855223881804) (lf 14027448519) (lf 14027448519)) (node (lf 16174948529) (lf 134704134553680) (lf 16174948529) (lf 16174948529))) (node (node (lf 13745439023113) (lf 13422362631) (lf 13745439023113) (lf 13745439023113)) (node (lf 99517816152213) (lf 12214288438) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769431) (lf 1080989263351119972) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884563640414) (lf 7305649318299359805448) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1335431) (lf 3375413) (lf 828753600967917590) (lf 1335431)) (node (lf 87046201075363972919820312) (lf 981868287690752024) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 13356277955) (lf 15435874362) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 1130494776001740822) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000833945388945089052676) (lf 3457387) (lf 909820589123387434) (lf 81000833945388945089052676)) (node (lf 12416491657) (lf 900805695837372444) (lf 12416491657) (lf 12416491657)) (node (lf 13490512009) (lf 9150639008433912496192) (lf 13490512009) (lf 13490512009)) (node (lf 16175177963) (lf 1130511269615927332) (lf 16175177963) (lf 16175177963))) (node (node (lf 10403111059) (lf 98964502642695) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 8855419034664868462636) (lf 1450033) (lf 1450033)) (node (lf 62127843385361) (lf 125358956118106) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023603) (lf 1130534361507938372) (lf 2023603) (lf 2023603))) (node (node (lf 828746454143238280) (lf 131950455947340) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 100617327796375) (lf 8486367065097252634678) (lf 100617327796375) (lf 100617327796375)) (node (lf 6107586587) (lf 1130488177992351752) (lf 6107586587) (lf 6107586587)) (node (lf 3326211) (lf 101164197281800) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 828753601236353050) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 125354526933016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907571876035) (lf 1035951066443415610) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074083391570215076) (lf 137999044313114) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 385055) (lf 3449251) (lf 999907981276201030) (lf 385055)) (node (lf 129204361732267) (lf 10470015004) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291233317385788735498) (lf 131954818023496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324327) (lf 1130514568285077542) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 99516339658901) (lf 109960223064122) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686383) (lf 1080962874132086836) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 128658296356966) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 1103503968455868496) (lf 8523800679) (lf 8523800679))) (node (node (lf 711654513434574986) (lf 15436144742) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 136901614297241) (lf 126456051843126) (lf 136901614297241) (lf 136901614297241)) (node (lf 794653) (lf 1130514566271811592) (lf 794653) (lf 794653)) (node (lf 3326221) (lf 6051198665889813790732) (lf 3326221) (lf 3326221)))) (node (node (node (lf 188423) (lf 3178833) (lf 130854232637472) (lf 188423)) (node (lf 12148121765) (lf 774704902915325980) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768226848774) (lf 8486403099391829803072) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 137999044771866) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695903) (lf 702645113813434392) (lf 1695903) (lf 1695903)) (node (lf 97318390292645) (lf 7084369473998944649260) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 14362001484) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080995317913796782) (lf 134702523875376) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84023517546404981246148614) (lf 105558217064459) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3557187619) (lf 123157382692916) (lf 3557187619) (lf 3557187619)) (node (lf 52232641372183) (lf 8486511200076538052698) (lf 52232641372183) (lf 52232641372183)) (node (lf 25233924184) (lf 7231790284410349322248) (lf 25233924184) (lf 25233924184))) (node (node (lf 86322065875085) (lf 1008926172627337306) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685058205) (lf 1053942376819408950) (lf 12685058205) (lf 12685058205)) (node (lf 123710025162959) (lf 1130496974353940492) (lf 123710025162959) (lf 123710025162959)) (node (lf 3490073) (lf 101164465717260) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 286731) (lf 3162411) (lf 828755799856988180) (lf 286731)) (node (lf 14966579355) (lf 136348502573176) (lf 14966579355) (lf 14966579355)) (node (lf 106115490054320) (lf 622650) (lf 106115490054320) (lf 106115490054320)) (node (lf 15101313232) (lf 134702523645972) (lf 15101313232) (lf 15101313232))) (node (node (lf 106507) (lf 3514795) (lf 1071957877524906022) (lf 106507)) (node (lf 11879637157) (lf 7896071240443822080028) (lf 11879637157) (lf 11879637157)) (node (lf 48933166964745) (lf 8634058116775067467840) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545429098538) (lf 16442392608) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 936845489248239752) (lf 1035922481355735084) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 385067) (lf 94566456328236) (lf 385067) (lf 385067)) (node (lf 14966972619) (lf 123153758814284) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 138003608961118) (lf 811091) (lf 811091))) (node (node (lf 48929945346057) (lf 1008916276754251848) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002857885867424759972) (lf 1026920777309962294) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882073) (lf 1117019159881777254) (lf 66526426882073) (lf 66526426882073)) (node (lf 17248952545) (lf 7305658325498614562824) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597579) (lf 3522869) (lf 101165136805910) (lf 1597579)) (node (lf 1335331) (lf 8043645190834743672856) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 1032250) (lf 13624729795) (lf 13624729795)) (node (lf 15772475619) (lf 134702523662358) (lf 15772475619) (lf 15772475619))) (node (node (lf 95118293049477) (lf 3342703) (lf 7674737344151785357360) (lf 95118293049477)) (node (lf 1515697) (lf 1035913683047907356) (lf 1515697) (lf 1515697)) (node (lf 14027399305) (lf 13422395464) (lf 14027399305) (lf 14027399305)) (node (lf 16175177901) (lf 1130517866685792292) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161240211) (lf 864791188308672523) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605713) (lf 8634112148975479734316) (lf 35737416605713) (lf 35737416605713)) (node (lf 101553901350691461298454544) (lf 14630764634) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859795) (lf 134703462678598) (lf 1859795) (lf 1859795))) (node (node (lf 101165338640520) (lf 14362402902) (lf 101165338640520) (lf 101165338640520)) (node (lf 9076626847213796245654) (lf 864791192469504054) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 1130493675550572552) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 7674728314962298044424) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 882790195266093082) (lf 9463472261)) (node (lf 29140078338053) (lf 136349643374616) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026930679425286276) (lf 125352782102586) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13208400242012121219142) (lf 1130494776270176282) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1187979) (lf 3187075) (lf 122058139484248) (lf 1187979)) (node (lf 8633859947400709554314) (lf 8486484144393913319452) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 981897982089117834) (lf 9150548940839411433544) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438291535) (lf 1130525563401519142) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 702645114753925252) (lf 1138746) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16174686381) (lf 105565196386356) (lf 16174686381) (lf 16174686381)) (node (lf 12470404365078690807826) (lf 131957099724906) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986798647) (lf 138003608223832) (lf 7986798647) (lf 7986798647))) (node (node (lf 981871590588432522) (lf 16107233392) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12416622745) (lf 12214845494) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701915) (lf 137997836812296) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260687) (lf 7305586270103599759372) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1237127) (lf 3342673) (lf 114355115524128) (lf 1237127)) (node (lf 15369281669) (lf 7379508363183486566428) (lf 15369281669) (lf 15369281669)) (node (lf 118211393167559) (lf 963875879145537600) (lf 118211393167559) (lf 118211393167559)) (node (lf 1974503) (lf 134701180551200) (lf 1974503) (lf 1974503))) (node (node (lf 1140957193) (lf 10201653272) (lf 1140957193) (lf 1140957193)) (node (lf 130303739125901) (lf 864785690750566444) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 15435874380) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 1130512369932877872) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 100615985504407) (lf 981890277923356679) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282405043) (lf 131953475846196) (lf 12282405043) (lf 12282405043)) (node (lf 122609976631495) (lf 8634112174264247173210) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105595) (lf 6493929528659879837704) (lf 2105595) (lf 2105595))) (node (node (lf 103364630364308) (lf 1117015861950873696) (lf 103364630364308) (lf 103364630364308)) (node (lf 4362559519) (lf 105558217064506) (lf 4362559519) (lf 4362559519)) (node (lf 1008928926708973774) (lf 1130512367516958732) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277083) (lf 6124994653782087483412) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548899) (lf 3309867) (lf 101165002588180) (lf 548899)) (node (lf 35736342749209) (lf 819738698957897752) (lf 35736342749209) (lf 35736342749209)) (node (lf 140750441873584) (lf 126450682921018) (lf 140750441873584) (lf 140750441873584)) (node (lf 1859683) (lf 1130517865612050452) (lf 1859683) (lf 1859683))) (node (node (lf 1155211) (lf 3457381) (lf 7674737338654227218470) (lf 1155211)) (node (lf 12416589991) (lf 864776898818342940) (lf 12416589991) (lf 12416589991)) (node (lf 48933703852041) (lf 8634103152771341254720) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411962059) (lf 138004682096672) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5570207763) (lf 1116987274916986924) (lf 5570207763) (lf 5570207763)) (node (lf 909359) (lf 125355869110316) (lf 909359) (lf 909359)) (node (lf 16040845519) (lf 123159664394326) (lf 16040845519) (lf 16040845519)) (node (lf 2023669) (lf 1130512371275055172) (lf 2023669) (lf 2023669))) (node (node (lf 48930482233353) (lf 1080973870792310856) (lf 48930482233353) (lf 48930482233353)) (node (lf 9002857885867424645268) (lf 1116992771199549494) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426767385) (lf 1117024657439916144) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162371) (lf 7231916385199915925512) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3244351) (lf 882787996242837526) (lf 7158066364012550996100)) (node (lf 6644129827) (lf 8265042148516679974936) (lf 6644129827) (lf 6644129827)) (node (lf 15235375299) (lf 117656200593466) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 1130512368188047382) (lf 15772442787) (lf 15772442787))) (node (node (lf 774704907479523466) (lf 3457393) (lf 999895880608448560) (lf 774704907479523466)) (node (lf 1400875) (lf 117658213859356) (lf 1400875) (lf 1400875)) (node (lf 58829174317131) (lf 1117002666804346952) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856929895) (lf 1130496976098770982) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 29139004497941) (lf 12214919222) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 7379517383576880857140) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085524113) (lf 131956428636256) (lf 123709085524113) (lf 123709085524113)) (node (lf 2040053) (lf 1103496271471706186) (lf 2040053) (lf 2040053))) (node (node (lf 50031738740763) (lf 15033171975) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639157) (lf 963870381587398710) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967331868826) (lf 1103478674856214536) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260681) (lf 891787498916200456) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 91265370996768) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 9150548914451132366872) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630279) (lf 126452293746746) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 138001058578458) (lf 16577847527) (lf 16577847527))) (node (node (lf 1695889) (lf 3383707) (lf 936856480538820676) (lf 1695889)) (node (lf 1417261) (lf 1008892086894460956) (lf 1417261) (lf 1417261)) (node (lf 8634058124478159274122) (lf 1026930674659786824) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110621361578709332299202606) (lf 138001058709546) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 810733705035423876) (lf 126452897726522) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12953460881) (lf 109963242962996) (lf 12953460881) (lf 12953460881)) (node (lf 14698569923) (lf 16107159664) (lf 14698569923) (lf 14698569923)) (node (lf 16577781975) (lf 5460866824533992112136) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214830107) (lf 16643981323) (lf 2214830107) (lf 2214830107)) (node (lf 16711622809) (lf 8412697182392592056374) (lf 16711622809) (lf 16711622809)) (node (lf 69825364418591) (lf 1130484879725854732) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195157) (lf 101164465258508) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9739988966106397196292) (lf 3359063) (lf 101166076330020) (lf 9739988966106397196292)) (node (lf 1368103) (lf 8486313007608072929308) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 117660629778496) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974501) (lf 138000118136864) (lf 1974501) (lf 1974501))) (node (node (lf 2214731785) (lf 1080947482513244184) (lf 2214731785) (lf 2214731785)) (node (lf 6936768500368374268044) (lf 1026915279751823404) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747535) (lf 1032268) (lf 7449747535) (lf 7449747535)) (node (lf 202317723713584) (lf 138000521166896) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 118209782210711) (lf 1053947873035026439) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388627) (lf 963869284760207412) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068439) (lf 1053962168028708954) (lf 135804653068439) (lf 135804653068439)) (node (lf 2105581) (lf 7674521149379438624776) (lf 2105581) (lf 2105581))) (node (node (lf 1302559) (lf 1117018061242564708) (lf 1302559) (lf 1302559)) (node (lf 8523358263) (lf 1026926274868150330) (lf 8523358263) (lf 8523358263)) (node (lf 1008928926440472734) (lf 1130525561656688652) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244321) (lf 828747003763834900) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 6125057704176870785044) (lf 90117)) (node (lf 2080595991) (lf 126452897923174) (lf 2080595991) (lf 2080595991)) (node (lf 8523309103) (lf 105561572507706) (lf 8523309103) (lf 8523309103)) (node (lf 53332690018337) (lf 137998641659924) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 10268778629) (lf 3342681) (lf 828759099599880230) (lf 10268778629)) (node (lf 10847144912192639614982) (lf 819740902544556060) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486466157489704943750) (lf 128655746220096) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974473) (lf 134703328296992) (lf 1974473) (lf 1974473))) (node (node (lf 5436219409) (lf 864776894657298443) (lf 5436219409) (lf 5436219409)) (node (lf 8707709976289488437388) (lf 8412580083304722071596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 1035947767908483148) (lf 7449731143) (lf 7449731143)) (node (lf 16175177937) (lf 138001998348358) (lf 16175177937) (lf 16175177937))) (node (node (lf 7896026205551422750854) (lf 105562176995392) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 169328347856916) (lf 864791188308705334) (lf 169328347856916) (lf 169328347856916)) (node (lf 1108007568553853078) (lf 1035953267077333092) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058959936815292) (lf 891787497707929608) (lf 1153058959936815292) (lf 1153058959936815292)))) (node (node (node (lf 1335429) (lf 3244337) (lf 891795194289324054) (lf 1335429)) (node (lf 53330676293657) (lf 864774695634288664) (lf 53330676293657) (lf 53330676293657)) (node (lf 5570601027) (lf 14630469690) (lf 5570601027) (lf 5570601027)) (node (lf 7181492323) (lf 134700240994326) (lf 7181492323) (lf 7181492323))) (node (node (lf 24740152582149) (lf 3359083) (lf 1071947978161979430) (lf 24740152582149)) (node (lf 1368201) (lf 8412616103305648078876) (lf 1368201) (lf 1368201)) (node (lf 110514274869385) (lf 9150620994035402981440) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 134702523777060) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403094675) (lf 12080734260) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 11543756844) (lf 16040452267) (lf 16040452267)) (node (lf 62127843418185) (lf 136353804124246) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056439) (lf 1103503967650562116) (lf 2056439) (lf 2056439))) (node (node (lf 101715094462613) (lf 1138764) (lf 101715094462613) (lf 101715094462613)) (node (lf 7986405399) (lf 7896071254737473241142) (lf 7986405399) (lf 7986405399)) (node (lf 6376087627) (lf 1103464381204840456) (lf 6376087627) (lf 6376087627)) (node (lf 3260675) (lf 891813890416492552) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 1071939182068957206) (lf 4630585349)) (node (lf 11476983971) (lf 117657945423896) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 1080983764853276730) (lf 55530505183301) (lf 55530505183301)) (node (lf 195719848542244) (lf 1130525562327777302) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 647185) (lf 3375481) (lf 1071964475802632260) (lf 647185)) (node (lf 90068884478223274941366282) (lf 128653330300956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99739700883462732043010058) (lf 125357748158536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856897071) (lf 1103489671985922086) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516071190675) (lf 1116992772206690358) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 819754096684089396) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080987069898670224) (lf 131956697071716) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147495) (lf 1130534361910591562) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590957989897410068490) (lf 15301640203) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184567) (lf 119858981978166) (lf 136902151184567) (lf 136902151184567)) (node (lf 745549) (lf 1103490769484300296) (lf 745549) (lf 745549)) (node (lf 3244301) (lf 999873890375893000) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3195211) (lf 111063023042592) (lf 13221798021)) (node (lf 15369281699) (lf 9150593950447406153752) (lf 15369281699) (lf 15369281699)) (node (lf 98530627489893313900199942) (lf 136347898544186) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 1130514567479771162) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433735) (lf 105562176487435) (lf 999913472794493008) (lf 1433735)) (node (lf 1351106279510458404) (lf 8486313016404165951532) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 42336231399437) (lf 1053952272424058952) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411994831) (lf 138000118513706) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 47832446984211) (lf 136348770959418) (lf 47832446984211) (lf 47832446984211)) (node (lf 1466419) (lf 963869282075770932) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 1008923972731666518) (lf 52232775720983) (lf 52232775720983)) (node (lf 206716307161176) (lf 6051198663690790535176) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214830101) (lf 1008923970718318603) (lf 2214830101) (lf 2214830101)) (node (lf 12953559213) (lf 8855473083357955145782) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195735) (lf 137998104789004) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227927) (lf 7305658327697637818380) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 155655) (lf 3260711) (lf 738671708655091732) (lf 155655)) (node (lf 6375596055) (lf 128651921178730) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 1008916274136809530) (lf 1581121) (lf 1581121)) (node (lf 12986944728738332016672) (lf 1130496974890811412) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 13490069641) (lf 3277151) (lf 936849888703545382) (lf 13490069641)) (node (lf 12282355879) (lf 7379562406379015110684) (lf 12282355879) (lf 12282355879)) (node (lf 40136939708425) (lf 963875881829974080) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 138002265882656) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456905) (lf 85770362912779) (lf 11879456905) (lf 11879456905)) (node (lf 401455) (lf 11543347244) (lf 401455) (lf 401455)) (node (lf 14966989007) (lf 1026943867054456908) (lf 14966989007) (lf 14966989007)) (node (lf 9445818464107209818288) (lf 138002669437008) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 48929945346069) (lf 13422878792) (lf 48929945346069) (lf 48929945346069)) (node (lf 103916265447573) (lf 963870381587251254) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348761) (lf 9150639029324633423974) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249018097) (lf 738665111585325064) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597575) (lf 3391797) (lf 747680007421476886) (lf 1597575)) (node (lf 87046201075363972919820304) (lf 1035911484024504344) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624713411) (lf 15704342586) (lf 13624713411) (lf 13624713411)) (node (lf 15772459235) (lf 1130496975025029142) (lf 15772459235) (lf 15772459235))) (node (node (lf 81000834017446539126980612) (lf 3162479) (lf 101166881636400) (lf 81000834017446539126980612)) (node (lf 1515685) (lf 10469605404) (lf 1515685) (lf 1515685)) (node (lf 14027399365) (lf 1053947874377547840) (lf 14027399365) (lf 14027399365)) (node (lf 15906726117) (lf 1103490771363348516) (lf 15906726117) (lf 15906726117))) (node (node (lf 12013723795) (lf 100059450884103) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622125) (lf 1008900882987483180) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553310987325458780586000) (lf 126458467762266) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056419) (lf 1130514570432561222) (lf 2056419) (lf 2056419))) (node (node (lf 84122707067016) (lf 131950724382796) (lf 84122707067016) (lf 84122707067016)) (node (lf 828762948696850582) (lf 8633941017687197483062) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6107521051) (lf 134699301470216) (lf 6107521051) (lf 6107521051)) (node (lf 3350935) (lf 999900281473581064) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 7453250302382673575962) (lf 2483200005)) (node (lf 1351717) (lf 126454038577176) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 123153758814266) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 1103472078994309146) (lf 1892455) (lf 1892455))) (node (node (lf 647199) (lf 3473785) (lf 1071965575314260038) (lf 647199)) (node (lf 129204227498147) (lf 8043744272225569259548) (lf 129204227498147) (lf 129204227498147)) (node (lf 120410416439491) (lf 136352864600136) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076833871) (lf 1130517866820010022) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 99516071190661) (lf 5100748811) (lf 99516071190661) (lf 99516071190661)) (node (lf 132504104607919) (lf 98964502691892) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107619411) (lf 131956831289446) (lf 6107619411) (lf 6107619411)) (node (lf 8523800663) (lf 1130525566220091472) (lf 8523800663) (lf 8523800663))) (node (node (lf 8043492070650799079562) (lf 15435874315) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 128655075131446) (lf 12953526453) (lf 12953526453)) (node (lf 630813) (lf 1103496267042521096) (lf 630813) (lf 630813)) (node (lf 3162383) (lf 6493920523659648335884) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3211601) (lf 891820483057057824) (lf 319495)) (node (lf 15369347237) (lf 94568469331996) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821735768159698950) (lf 8633977051981774651456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175128805) (lf 1130525562596212762) (lf 16175128805) (lf 16175128805))) (node (node (lf 1695919) (lf 864774695634010119) (lf 1695919) (lf 1695919)) (node (lf 97318390292621) (lf 100067101294636) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448781) (lf 14630469708) (lf 5436448781) (lf 5436448781)) (node (lf 8855513644349823500462) (lf 138001058758704) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84023517546408279848181766) (lf 12885426183) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3557187603) (lf 125356405981236) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038939215151174) (lf 8634085152666482901082) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315284664) (lf 7305577260705321746440) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914386186389) (lf 1035947770123173978) (lf 103914386186389) (lf 103914386186389)) (node (lf 12684992669) (lf 1080963974583681078) (lf 12684992669) (lf 12684992669)) (node (lf 123710025162911) (lf 1130500272888872972) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162395) (lf 891789697939456012) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548875) (lf 3195179) (lf 7453250299084138692628) (lf 548875)) (node (lf 14966579351) (lf 85772107743256) (lf 14966579351) (lf 14966579351)) (node (lf 1153027620096901296) (lf 117653516156986) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 17181712606) (lf 138001058529300) (lf 17181712606) (lf 17181712606))) (node (node (lf 221195) (lf 3375461) (lf 7305793449980110340134) (lf 221195)) (node (lf 12416508069) (lf 8043645193033766928412) (lf 12416508069) (lf 12416508069)) (node (lf 48933703852101) (lf 8855419045659984740416) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630361895557480490) (lf 16845045792) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1204243) (lf 1035922481624170540) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 117659287601196) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 125352782102604) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 134706147819630) (lf 811059) (lf 811059))) (node (node (lf 18143619751945) (lf 1026930675263766600) (lf 18143619751945) (lf 18143619751945)) (node (lf 9002857885867424759956) (lf 1035927976698921014) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769417) (lf 9150666053121420951658) (lf 66526963769417) (lf 66526963769417)) (node (lf 17248952513) (lf 7674593206973476683784) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1335443) (lf 3359031) (lf 999900282413105174) (lf 1335443)) (node (lf 2617548835) (lf 864774699795087384) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 981902372551442490) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 138001058545686) (lf 15504007363) (lf 15504007363))) (node (node (lf 6346382602072256233604) (lf 3375473) (lf 891809489148756016) (lf 6346382602072256233604)) (node (lf 1450121) (lf 1080949679992700956) (lf 1450121) (lf 1450121)) (node (lf 936859236700815496) (lf 981894675969966152) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906676909) (lf 134701180977188) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 900819990092513334) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 8855491092258906521644) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573321) (lf 125359358771296) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859763) (lf 138001997561926) (lf 1859763) (lf 1859763))) (node (node (lf 101165338624136) (lf 14362001419) (lf 101165338624136) (lf 101165338624136)) (node (lf 1107986675685179542) (lf 109963377180726) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122610245001371) (lf 1103473177297993736) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 882780299661443080) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3227975) (lf 101166210138144) (lf 10000343173)) (node (lf 55528894341157) (lf 10201579544) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026930679425286276) (lf 1053968763756265530) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13208400242012121219110) (lf 1130496975293464602) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1187975) (lf 3219847) (lf 130854232637528) (lf 1187975)) (node (lf 1053937981860438154) (lf 8855419025868775440412) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1053955576127045770) (lf 981894678385999944) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 69826438291503) (lf 1130534359494672422) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 810733705035423890) (lf 117657073008698) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 106114751766673) (lf 8633941016587685855284) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698602707) (lf 136355146301546) (lf 14698602707) (lf 14698602707)) (node (lf 16712130791) (lf 134706147213400) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 16107044875) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 8043744286519220420662) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 1130525561388253192) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293455) (lf 6272586616372495335436) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1368199) (lf 3195219) (lf 130849266401312) (lf 1368199)) (node (lf 125906229502117) (lf 98966515908636) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007486189767) (lf 981890277923455040) (lf 127007486189767) (lf 127007486189767)) (node (lf 16711999689) (lf 137999715434528) (lf 16711999689) (lf 16711999689))) (node (node (lf 2214731789) (lf 10201686040) (lf 2214731789) (lf 2214731789)) (node (lf 97318390243469) (lf 94563100737580) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 15704342604) (lf 5436465227) (lf 5436465227)) (node (lf 1974385) (lf 1130514568956166192) (lf 1974385) (lf 1974385))) (node (node (lf 118208171548823) (lf 1008911876090232839) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170915) (lf 136351522422836) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631447) (lf 8855473103149164445786) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056429) (lf 828744803935240200) (lf 2056429) (lf 2056429))) (node (node (lf 103364630364300) (lf 1035953267681312868) (lf 103364630364300) (lf 103364630364300)) (node (lf 8523358267) (lf 12885426234) (lf 8523358267) (lf 8523358267)) (node (lf 8265145767599913156766) (lf 1130514566540247052) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326235) (lf 828744804740546580) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 7305793440084505690132) (lf 77978150488493595035746308)) (node (lf 35736342732825) (lf 7084369463003828371480) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027620096901296) (lf 128649974612026) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6913040483) (lf 134700107235348) (lf 6913040483) (lf 6913040483))) (node (node (lf 1269899) (lf 3539301) (lf 891803991590617126) (lf 1269899)) (node (lf 11879637129) (lf 900805692481929244) (lf 11879637129) (lf 11879637129)) (node (lf 12101460473106039095364) (lf 8855464081656258527296) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 131407411962027) (lf 1130494776941264932) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1812127763) (lf 900818886352863239) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 126455380754476) (lf 11879702699) (lf 11879702699)) (node (lf 8781650092566125297862) (lf 125358687682646) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056437) (lf 1103492972534120516) (lf 2056437) (lf 2056437))) (node (node (lf 10330573015638421454868) (lf 1117002667811340360) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1499191) (lf 100064014319670) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987498056) (lf 1103458883646619656) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3187075) (lf 7305703361494888349704) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3277119) (lf 7674737329858134196246) (lf 1089541)) (node (lf 11208532131) (lf 9150485864056349065240) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 1008926169741606970) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8634112179769926238370) (lf 1130514567211335702) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 774704907278172292) (lf 3482023) (lf 1071953475720118320) (lf 774704907278172292)) (node (lf 58827026571307) (lf 119857237147676) (lf 58827026571307) (lf 58827026571307)) (node (lf 50032947060803) (lf 109959619117128) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826572574827) (lf 1103478676869480486) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 29138736029701) (lf 12214951990) (lf 29138736029701) (lf 29138736029701)) (node (lf 11216124826914795126800) (lf 100067638165556) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353681) (lf 136354475212896) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007269) (lf 1130517869235929162) (lf 2007269) (lf 2007269))) (node (node (lf 50031738707987) (lf 15033491552) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107974297) (lf 981884780365316150) (lf 101717107974297) (lf 101717107974297)) (node (lf 1126021967331803290) (lf 1130500272620437512) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293449) (lf 8191246156226359771144) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3408201) (lf 909820588183601184) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 963853891597418520) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630151028807) (lf 1080992560946430010) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911047) (lf 1103489671180615706) (lf 16040911047) (lf 16040911047))) (node (node (lf 1302667) (lf 3441023) (lf 1071964470836396100) (lf 1302667)) (node (lf 26941055131685) (lf 1026906485403975708) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 8634112164368642523208) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361574202983892762670) (lf 1130511270018580522) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1237015) (lf 128649974464519) (lf 1237015) (lf 1237015)) (node (lf 16174817457) (lf 8265042163909842763828) (lf 16174817457) (lf 16174817457)) (node (lf 14698569875) (lf 16644030584) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 630578716770140168) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 1106046) (lf 15944730714125) (lf 15944730714125)) (node (lf 9150449853405433594008) (lf 8486484158687564480566) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 105784551419033653416149022) (lf 1130485979237498892) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227925) (lf 891789696731185164) (lf 3227925) (lf 3227925)))) (node (node (node (lf 79791760533807327459983364) (lf 3178841) (lf 7674737337554715590692) (lf 79791760533807327459983364)) (node (lf 56628540137507) (lf 7084369465202851627036) (lf 56628540137507) (lf 56628540137507)) (node (lf 7896134315035445444742) (lf 119859653066816) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2040037) (lf 134701985955872) (lf 2040037) (lf 2040037))) (node (node (lf 3288473609) (lf 1116976279532273688) (lf 3288473609) (lf 3288473609)) (node (lf 8707709976289488486564) (lf 1053936877918699564) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302214727) (lf 981902372551442508) (lf 5302214727) (lf 5302214727)) (node (lf 202317723467824) (lf 1130525564072607792) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 6715326495144419672198) (lf 1053947873035026443) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 819754100241744018) (lf 8412697181293080428596) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1108007568553951430) (lf 1080983765792981082) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105533) (lf 675614716802023432) (lf 2105533) (lf 2105533))) (node (node (lf 2214846491) (lf 1053968765702455398) (lf 2214846491) (lf 2214846491)) (node (lf 8523358255) (lf 1035933474257109050) (lf 8523358255) (lf 8523358255)) (node (lf 1004422578034032798) (lf 1130534357749841932) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277089) (lf 693635712381304852) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 6493992585651732906004) (lf 155653)) (node (lf 253979) (lf 126452293746699) (lf 253979) (lf 253979)) (node (lf 11732417493144888000542) (lf 109956263641146) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 53332689952801) (lf 1103472078591655956) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 13490004101) (lf 3162463) (lf 882806693175001126) (lf 13490004101)) (node (lf 10847144912193109417990) (lf 85767007715356) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1646665) (lf 131954281152576) (lf 1646665) (lf 1646665)) (node (lf 2040009) (lf 138001863180320) (lf 2040009) (lf 2040009))) (node (node (lf 9731940489) (lf 10470088732) (lf 9731940489) (lf 9731940489)) (node (lf 1433647) (lf 8633941012189639344172) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 1053962166686400588) (lf 7449862223) (lf 7449862223)) (node (lf 16175177905) (lf 134703731900490) (lf 16175177905) (lf 16175177905))) (node (node (lf 1253401) (lf 105561572507659) (lf 1253401) (lf 1253401)) (node (lf 169328347742228) (lf 900819985864540214) (lf 169328347742228) (lf 169328347742228)) (node (lf 9076798001593970114710) (lf 8855491123045232099428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800687) (lf 936823494652723208) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1597573) (lf 3260721) (lf 82469277925398) (lf 1597573)) (node (lf 87045020344130017658339344) (lf 10201022488) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033746499) (lf 15033172026) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 137998775877654) (lf 6913024035) (lf 6913024035))) (node (node (lf 42334217805837) (lf 3391851) (lf 101166478983210) (lf 42334217805837)) (node (lf 11879620745) (lf 8633977032190565351452) (lf 11879620745) (lf 11879620745)) (node (lf 14027399367) (lf 1035933475868033088) (lf 14027399367) (lf 14027399367)) (node (lf 9224435015574619766954) (lf 138001058660388) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 12013707411) (lf 1116991672695062580) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 8265123224305089069100) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192781) (lf 14362329174) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023651) (lf 1130525565414785092) (lf 2023651) (lf 2023651))) (node (node (lf 101715094462601) (lf 119856096297036) (lf 101715094462601) (lf 101715094462601)) (node (lf 11437512780695877238806) (lf 8043645207327418089526) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376087579) (lf 1130485978969063432) (lf 6376087579) (lf 6376087579)) (node (lf 3293443) (lf 909828288926007304) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 891797393312579610) (lf 1409392645)) (node (lf 12013887651) (lf 119856968712216) (lf 12013887651) (lf 12013887651)) (node (lf 11953832472922519257092) (lf 119855223881786) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 195719848296484) (lf 1130534358420930582) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 253963) (lf 3408249) (lf 936857586492899398) (lf 253963)) (node (lf 90068884532267570048622602) (lf 131951865233436) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291179273090748661770) (lf 126457259802696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574799) (lf 1103490771497566246) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 99516339626131) (lf 100064014286859) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 864790088797077556) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609906933904) (lf 136354743648356) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121147479) (lf 134704133767248) (lf 8121147479) (lf 8121147479))) (node (node (lf 120407194837147) (lf 15301959780) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639129) (lf 123157516910646) (lf 12416639129) (lf 12416639129)) (node (lf 745501) (lf 1130512367248523272) (lf 745501) (lf 745501)) (node (lf 3260685) (lf 1071931485487562760) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1105927) (lf 3244363) (lf 114361557975072) (lf 1105927)) (node (lf 99517413499043) (lf 1008889887871205400) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 900825483691229248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941383) (lf 1130517866014703642) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695879) (lf 117656804573195) (lf 1695879) (lf 1695879)) (node (lf 1351106279510458380) (lf 810742499382820908) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5167996941) (lf 9150666034429723279432) (lf 5167996941) (lf 5167996941)) (node (lf 131407411994799) (lf 1130525563669954602) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84022336846697872777953286) (lf 900825483422728199) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 98964502839348) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 1035945570495938646) (lf 48934106488855) (lf 48934106488855)) (node (lf 25233924214) (lf 6124985639985762959368) (lf 25233924214) (lf 25233924214))) (node (node (lf 2214830093) (lf 1035945568885194763) (lf 2214830093) (lf 2214830093)) (node (lf 12953559197) (lf 1035927978309894198) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195727) (lf 1130493675819008012) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277079) (lf 7453250294686092181516) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548871) (lf 3309863) (lf 828753600833699860) (lf 548871)) (node (lf 778271) (lf 128652189614186) (lf 778271) (lf 778271)) (node (lf 4362477601) (lf 1080973869248479290) (lf 4362477601) (lf 4362477601)) (node (lf 141302345490641) (lf 1103478675661520916) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 13490135177) (lf 3318163) (lf 101166210547750) (lf 13490135177)) (node (lf 15503646887) (lf 864776895462899740) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852103) (lf 8265123235300205346880) (lf 48933703852103) (lf 48933703852103)) (node (lf 58830516477995) (lf 134704133701664) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14026940553) (lf 11543085063) (lf 14026940553) (lf 14026940553)) (node (lf 7449485359) (lf 981879282807177260) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 1053965465221333068) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 16443179096) (lf 974947) (lf 974947))) (node (node (lf 18143619768329) (lf 963880280480464968) (lf 18143619768329) (lf 18143619768329)) (node (lf 101716973625493) (lf 981884780365168694) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882121) (lf 1053968765098475622) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249018081) (lf 828753600028393480) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1204363) (lf 3424565) (lf 792716003695263766) (lf 1204363)) (node (lf 87046201075363972919787536) (lf 83571339903000) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161584323) (lf 16107044922) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 1103478675795738646) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000834017453136398098442) (lf 3285391) (lf 7305793455477668479024) (lf 81000834017453136398098442)) (node (lf 1351817) (lf 963856087936237596) (lf 1351817) (lf 1351817)) (node (lf 114912455598217) (lf 1080969472141819968) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726061) (lf 1130512369127571492) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161207443) (lf 100064886734902) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688749) (lf 8634103141776224976940) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901283135817486237712) (lf 131956025983066) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056403) (lf 1103496271203270726) (lf 2056403) (lf 2056403))) (node (node (lf 101165338640532) (lf 8456339467) (lf 101165338640532) (lf 101165338640532)) (node (lf 1107986675685277862) (lf 8855301946572114755638) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 52232909840411) (lf 137997836353544) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 1071957875511640072) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 8781415875692177211418) (lf 4630683653)) (node (lf 55528357404707) (lf 128653061865496) (lf 55528357404707) (lf 55528357404707)) (node (lf 125357748953282) (lf 1035953265466703930) (lf 125357748953282) (lf 125357748953282)) (node (lf 56631493189671) (lf 1130493676758532122) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647215) (lf 3506553) (lf 114361558040656) (lf 647215)) (node (lf 129204361715875) (lf 8634040082585348653084) (lf 129204361715875) (lf 129204361715875)) (node (lf 129207314800843) (lf 13422805064) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076833839) (lf 134701315194918) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 99516339626117) (lf 475143) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953460909) (lf 7379562419573154644020) (lf 12953460909) (lf 12953460909)) (node (lf 5839151171) (lf 136354877866086) (lf 5839151171) (lf 5839151171)) (node (lf 8523800631) (lf 1130534362313244752) (lf 8523800631) (lf 8523800631))) (node (node (lf 981871590655615114) (lf 15436177510) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115288703129) (lf 131953610063926) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826911) (lf 1130517864806744072) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 828743704692031500) (lf 3211535) (lf 3211535)))) (node (node (node (lf 581639) (lf 3244369) (lf 107758045659168) (lf 581639)) (node (lf 12148056197) (lf 8043555121041219354652) (lf 12148056197) (lf 12148056197)) (node (lf 113812943986883) (lf 900825487046672448) (lf 113812943986883) (lf 113812943986883)) (node (lf 1892581) (lf 1103512760925143066) (lf 1892581) (lf 1892581))) (node (node (lf 7600842271574581133446) (lf 900803497418096664) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130304007577771) (lf 8633895976193365557292) (lf 130304007577771) (lf 130304007577771)) (node (lf 5167947789) (lf 15033172044) (lf 5167947789) (lf 5167947789)) (node (lf 1080995317913600174) (lf 1103489672657010736) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 84023517546408279781031942) (lf 12886007872) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959873587) (lf 126455917625396) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 1008926171754922074) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056427) (lf 666607517547266056) (lf 2056427) (lf 2056427))) (node (node (lf 103914386137229) (lf 119855828156506) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362559543) (lf 1116992771602710582) (lf 4362559543) (lf 4362559543)) (node (lf 122610245099727) (lf 134702523580428) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195163) (lf 936825694213242892) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286739) (lf 3244331) (lf 882806691967041556) (lf 286739)) (node (lf 122056462254230) (lf 94568200896536) (lf 122056462254230) (lf 122056462254230)) (node (lf 140750441906360) (lf 119852807847994) (lf 140750441906360) (lf 140750441906360)) (node (lf 140752589668560) (lf 1130512368053829652) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 352267) (lf 3391845) (lf 7674728331454972461094) (lf 352267)) (node (lf 11208532105) (lf 8412580074508629049372) (lf 11208532105) (lf 11208532105)) (node (lf 44535120437257) (lf 981890280339488832) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407546245347) (lf 134705073340448) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1543675923) (lf 1053936880133685292) (lf 1543675923) (lf 1543675923)) (node (lf 385063) (lf 119858310889516) (lf 385063) (lf 385063)) (node (lf 14966972615) (lf 1117024657037197388) (lf 14966972615) (lf 14966972615)) (node (lf 679987) (lf 138004682702958) (lf 679987) (lf 679987))) (node (node (lf 48930482233365) (lf 1035937874518523976) (lf 48930482233365) (lf 48930482233365)) (node (lf 9002839869819446395028) (lf 1053942375476838454) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287234073) (lf 1080992561886003306) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248821441) (lf 747672310840082440) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597587) (lf 3359035) (lf 1071957876451164182) (lf 1597587)) (node (lf 2885984291) (lf 109961363914776) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 1008923970718318650) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 1103489670912180246) (lf 15504007331) (lf 15504007331))) (node (node (lf 702640716170477700) (lf 3408241) (lf 8191246178216592326704) (lf 702640716170477700)) (node (lf 1515657) (lf 1116978477548535836) (lf 1515657) (lf 1515657)) (node (lf 1663051) (lf 1008916274136842312) (lf 1663051) (lf 1663051)) (node (lf 1080994218402152620) (lf 1130525563267301412) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 29138736029715) (lf 100064618446902) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695672337) (lf 1053936879261270060) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353743) (lf 126458870415456) (lf 132506252353743) (lf 132506252353743)) (node (lf 1728691) (lf 1130525565549002822) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 14362435670) (lf 1269787) (lf 1269787)) (node (lf 1107986125593821334) (lf 900819989488533558) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 120410684874907) (lf 1130494775062216712) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 8781532959386884407304) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3260743) (lf 891803990382395424) (lf 11074084997)) (node (lf 55528357404677) (lf 8043744270026546003992) (lf 55528357404677) (lf 55528357404677)) (node (lf 125357547602052) (lf 1080990361923141690) (lf 125357547602052) (lf 125357547602052)) (node (lf 13208400242012120989734) (lf 1103478676064174106) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1302673) (lf 3416479) (lf 7674737355146901635140) (lf 1302673)) (node (lf 1053936882281627786) (lf 981870489130188828) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1053962173398212746) (lf 9150593976835685220424) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 110620845065368920025317422) (lf 1130500274902138922) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 810731505810817156) (lf 119855827861562) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 132504104607917) (lf 864790092957876276) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134467) (lf 15704506474) (lf 14430134467) (lf 14430134467)) (node (lf 16712130775) (lf 138004682096728) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888236565) (lf 16643981319) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526425) (lf 8486466144289054965814) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701903) (lf 1103512759717183496) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326223) (lf 7305604284502109274124) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1630343) (lf 3277139) (lf 828753601907441700) (lf 1630343)) (node (lf 125906229436549) (lf 7896017197248293535772) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023060679) (lf 1008911876090331200) (lf 127008023060679) (lf 127008023060679)) (node (lf 2040039) (lf 134701314785312) (lf 2040039) (lf 2040039))) (node (node (lf 3288473613) (lf 963853892201398296) (lf 3288473613) (lf 3288473613)) (node (lf 130304007577741) (lf 11543199788) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 16107044940) (lf 5436465223) (lf 5436465223)) (node (lf 62129856716849) (lf 1130517867491098672) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782161559) (lf 1008911876090232843) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148170899) (lf 12080627764) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 1035947769519194202) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056381) (lf 7231799291609604079624) (lf 2056381) (lf 2056381))) (node (node (lf 846763051944411276) (lf 1080989264223535204) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362526767) (lf 981890277923356730) (lf 4362526767) (lf 4362526767)) (node (lf 1008928926708973726) (lf 1130517865075179532) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178785) (lf 7305586274501646270484) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1106053) (lf 3440941) (lf 882786896731209748) (lf 1106053)) (node (lf 53328528777241) (lf 100065759117336) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 131948912148538) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 1130525562193559572) (lf 7181475939) (lf 7181475939))) (node (node (lf 1400971) (lf 3359079) (lf 8191246172719034187814) (lf 1400971)) (node (lf 1450151) (lf 109961632350236) (lf 1450151) (lf 1450151)) (node (lf 12101460469257547055112) (lf 1026926276613275712) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 131407411765419) (lf 1130496975964553252) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3422773267) (lf 98965106819124) (lf 3422773267) (lf 3422773267)) (node (lf 11879702695) (lf 128654404042796) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 126458199326806) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 1103496271069052996) (lf 2007267) (lf 2007267))) (node (node (lf 10330573011789929414664) (lf 109960223506504) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3691405335) (lf 7379562420672666271798) (lf 3691405335) (lf 3691405335)) (node (lf 12691792317210438467608) (lf 1130480481410842632) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3195139) (lf 7674638242969750470664) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3350935) (lf 891795195497594902) (lf 872488965)) (node (lf 11476967587) (lf 10201169944) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 1026940568519524410) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1130517865746268182) (lf 1876069) (lf 1876069))) (node (node (lf 139275) (lf 3359091) (lf 891820490707484740) (lf 139275)) (node (lf 58827831877675) (lf 123155772080156) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979623499) (lf 117661166649416) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929871) (lf 1130500274633703462) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10182728842672787832836) (lf 981884783653765174) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 91882494649641645491191824) (lf 7896026217641687826484) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1080987069898670280) (lf 15033417824) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2007221) (lf 134703731114058) (lf 2007221) (lf 2007221))) (node (node (lf 85231410240267290920763402) (lf 15033171979) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136901614297269) (lf 1053942375476985910) (lf 136901614297269) (lf 136901614297269)) (node (lf 1126020317460381850) (lf 134702523547656) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326217) (lf 909801897425715208) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3457353) (lf 891809487940616224) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 8265123213309972791320) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56630687899719) (lf 1117021358502264890) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911015) (lf 1130511268944838682) (lf 16040911015) (lf 16040911015))) (node (node (lf 1433739) (lf 3473791) (lf 936857580050448454) (lf 1433739)) (node (lf 26941055131661) (lf 810742494819418156) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448843) (lf 8855473093253559795784) (lf 5436448843) (lf 5436448843)) (node (lf 132507192090855) (lf 1130512369530224682) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 47830433718291) (lf 128649974464523) (lf 47830433718291) (lf 47830433718291)) (node (lf 16174686353) (lf 8486403092794760036404) (lf 16174686353) (lf 16174686353)) (node (lf 981902380672499858) (lf 981902374967394390) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 7231754255613330292744) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946378261) (lf 1032203) (lf 1946378261) (lf 1946378261)) (node (lf 3959775259) (lf 8634058111277509328950) (lf 3959775259) (lf 3959775259)) (node (lf 105785658228184424664121374) (lf 1103466580496564236) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277077) (lf 909804095509102604) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205138888510980100) (lf 3211609) (lf 891802892078989348) (lf 9740205138888510980100)) (node (lf 56628540203047) (lf 100066027552796) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486430125394151096454) (lf 123158187999296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876169) (lf 138000520839200) (lf 1876169) (lf 1876169))) (node (node (lf 5435957257) (lf 810733703893778460) (lf 5435957257) (lf 5435957257)) (node (lf 8707655931444491223180) (lf 94566456180780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989323) (lf 1053959967663112268) (lf 6375989323) (lf 6375989323)) (node (lf 16175194321) (lf 1130534360165761072) (lf 16175194321) (lf 16175194321))) (node (node (lf 7895918115861830975622) (lf 1080969472745799744) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482805) (lf 8855419039062914973748) (lf 1482805) (lf 1482805)) (node (lf 999917328870719638) (lf 1117012562812010586) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007277) (lf 8191029983444245594120) (lf 2007277) (lf 2007277))) (node (node (lf 2214846487) (lf 1053968765970890854) (lf 2214846487) (lf 2214846487)) (node (lf 8523358239) (lf 1053947873035026490) (lf 8523358239) (lf 8523358239)) (node (lf 1843297) (lf 1130485979774369812) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 101165002129428) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 286725) (lf 3211559) (lf 828752501322055700) (lf 286725)) (node (lf 6375596059) (lf 1080992562758418538) (lf 6375596059) (lf 6375596059)) (node (lf 11732696719620588290078) (lf 13422362682) (lf 11732696719620588290078) (lf 11732696719620588290078)) (node (lf 6510288929) (lf 1130493676355878932) (lf 6510288929) (lf 6510288929))) (node (node (lf 10268844169) (lf 3211615) (lf 891813892429758502) (lf 10268844169)) (node (lf 88859811120685952352403462) (lf 10469457948) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 136352327729216) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664420122824) (lf 134703462531104) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 11879456909) (lf 10470121500) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 864785694911365164) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 1080983764853276748) (lf 14027448523) (lf 14027448523)) (node (lf 17248952529) (lf 138002266783818) (lf 17248952529) (lf 17248952529))) (node (node (lf 18143619768341) (lf 109960223096904) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973740181) (lf 100060658876470) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348809) (lf 1053967665586847844) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523735135) (lf 74772696530952) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 1204359) (lf 3309873) (lf 738672808166719510) (lf 1204359)) (node (lf 87046200935750735069642768) (lf 963853888912834584) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5570617411) (lf 15301640250) (lf 5570617411) (lf 5570617411)) (node (lf 7181459523) (lf 1130493676490096662) (lf 7181459523) (lf 7181459523))) (node (node (lf 80999653353768227677749252) (lf 3441003) (lf 7453367404769078444074) (lf 80999653353768227677749252)) (node (lf 1450149) (lf 9150485866255372320796) (lf 1450149) (lf 1450149)) (node (lf 114912455614601) (lf 8855491103254022799424) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224444022773874507946) (lf 1103489671851704356) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14161191059) (lf 1116991672963498036) (lf 14161191059) (lf 14161191059)) (node (lf 1071953480082866342) (lf 8412697176895033917484) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 62128917192777) (lf 123159932829786) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023635) (lf 1103512763743715396) (lf 2023635) (lf 2023635))) (node (node (lf 101715094446217) (lf 123151745384455) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107859607) (lf 8412580088802280210486) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107586635) (lf 1103466580228128776) (lf 6107586635) (lf 6107586635)) (node (lf 3318163) (lf 936849886690279432) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 84668301180954) (lf 2483134469)) (node (lf 15235113123) (lf 123155503644696) (lf 15235113123) (lf 15235113123)) (node (lf 97926681079912863791333380) (lf 1026943867054456890) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 134700509429786) (lf 15369543845) (lf 15369543845))) (node (node (lf 385031) (lf 3424633) (lf 108863999901766) (lf 385031)) (node (lf 90068884532267569981440010) (lf 136349911810076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385855918090) (lf 128656283091016) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826572574767) (lf 1130512369261789222) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 86321931657349) (lf 105557411708939) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953460911) (lf 12080070708) (lf 12953460911) (lf 12953460911)) (node (lf 1080987069898621072) (lf 15301853284) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8121147447) (lf 138002668650576) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407060603027) (lf 15435874311) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622839) (lf 125356540198966) (lf 16711622839) (lf 16711622839)) (node (lf 794701) (lf 1103492968507588616) (lf 794701) (lf 794701)) (node (lf 3293453) (lf 666609712812425228) (lf 3293453) (lf 3293453)))) (node (node (node (lf 73735) (lf 3391821) (lf 12348751904) (lf 73735)) (node (lf 125906229436579) (lf 774704901707366428) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821732469624815622) (lf 109964048269376) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 134700509888538) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433759) (lf 123154362793995) (lf 1433759) (lf 1433759)) (node (lf 1351104630041640972) (lf 819749694074175532) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436448837) (lf 1080973870188331080) (lf 5436448837) (lf 5436448837)) (node (lf 1080995317913796814) (lf 1130534359763107882) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 84023517438318590189256710) (lf 900825487650652224) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959857203) (lf 117659824472116) (lf 3959857203) (lf 3959857203)) (node (lf 65427317907527) (lf 8412724223781565628506) (lf 65427317907527) (lf 65427317907527)) (node (lf 206716307161176) (lf 828743704423596040) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1946329101) (lf 1117010364392734806) (lf 1946329101) (lf 1946329101)) (node (lf 12685058221) (lf 9150639002936354357302) (lf 12685058221) (lf 12685058221)) (node (lf 123710025195679) (lf 1130494775330652172) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293463) (lf 7453277316283856453644) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 155659) (lf 3326247) (lf 747678907909849108) (lf 155659)) (node (lf 10671579287) (lf 1117024658043895920) (lf 10671579287) (lf 10671579287)) (node (lf 175926222913568) (lf 109959619084346) (lf 175926222913568) (lf 175926222913568)) (node (lf 140752589668560) (lf 1130500273425743892) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 7379382255801213173892) (lf 3490145) (lf 999900283486847014) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 105563585773596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 8486484164185122619456) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098570) (lf 138002668584992) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14027202705) (lf 11543085067) (lf 14027202705) (lf 14027202705)) (node (lf 3154468903) (lf 1008900880974053420) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1117015860944044108) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 134705074077790) (lf 974899) (lf 974899))) (node (node (lf 48930482233367) (lf 1008916274136809479) (lf 48930482233367) (lf 48930482233367)) (node (lf 103915996881045) (lf 1008906378532044854) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106505241) (lf 9150666050922397696102) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249018049) (lf 7231871349203642138632) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335435) (lf 3473717) (lf 891813891356016662) (lf 1335435)) (node (lf 87046201075363972785569808) (lf 105563317338136) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 15235326147) (lf 16643981370) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 1130500273559961622) (lf 15369789603) (lf 15369789603))) (node (node (lf 95118293082253) (lf 3309935) (lf 882802289893998640) (lf 95118293082253)) (node (lf 12416589961) (lf 1026906483658948636) (lf 12416589961) (lf 12416589961)) (node (lf 13490495625) (lf 1116998269160849472) (lf 13490495625) (lf 13490495625)) (node (lf 16175177957) (lf 1130514568150859812) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013756563) (lf 864791188308672519) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446959) (lf 1026915281496997932) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901350691461298487312) (lf 136354072559706) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056371) (lf 1130517868967493702) (lf 2056371) (lf 2056371))) (node (node (lf 828746454143238280) (lf 14362001415) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1107986675685277846) (lf 9150449851752004452406) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 122610245066955) (lf 1103472077786349576) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 7305793433487435923464) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 101165405241370) (lf 4630814725)) (node (lf 55528894275619) (lf 131951596797976) (lf 55528894275619) (lf 55528894275619)) (node (lf 109964384813188) (lf 1053967664244621370) (lf 109964384813188) (lf 109964384813188)) (node (lf 61029808136231) (lf 1103473178505953306) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81605370723245044590002182) (lf 3539321) (lf 1071971072872398928) (lf 81605370723245044590002182)) (node (lf 783720904639398026) (lf 8412697168098940895260) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 129207314768067) (lf 8265105225299742343240) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438324303) (lf 137999850078246) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 6641530511650192507012) (lf 475147) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879686289) (lf 864790089602433076) (lf 11879686289) (lf 11879686289)) (node (lf 5839151123) (lf 15436071014) (lf 5839151123) (lf 5839151123)) (node (lf 7986798679) (lf 134705073340504) (lf 7986798679) (lf 7986798679))) (node (node (lf 981870491076804746) (lf 16107044871) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 136902151184565) (lf 136351656640566) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690034775) (lf 134699301928968) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 666609716570521612) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122439) (lf 3260753) (lf 108857557303328) (lf 1122439)) (node (lf 15369412773) (lf 8264916049926136627228) (lf 15369412773) (lf 15369412773)) (node (lf 118210990497987) (lf 12885524544) (lf 118210990497987) (lf 118210990497987)) (node (lf 16175128777) (lf 1130534358689366042) (lf 16175128777) (lf 16175128777))) (node (node (lf 1187857) (lf 83571944030232) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 819749698637578284) (lf 95119232770189) (lf 95119232770189)) (node (lf 12248998395249496195084) (lf 15301640268) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1080995317645164718) (lf 1103490772168654896) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 100615582834835) (lf 12886040640) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959840787) (lf 128654940913716) (lf 3959840787) (lf 3959840787)) (node (lf 103367511405016791359471638) (lf 8634103167064992415834) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056411) (lf 6124994647185017716744) (lf 2056411) (lf 2056411))) (node (node (lf 86321998758028) (lf 119856096591962) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362559535) (lf 900825483422728250) (lf 4362559535) (lf 4362559535)) (node (lf 122610245099679) (lf 1103489670241091596) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244315) (lf 6051207677487115059220) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548883) (lf 3260715) (lf 936849887495585812) (lf 548883)) (node (lf 35736342749213) (lf 98966247473176) (lf 35736342749213) (lf 35736342749213)) (node (lf 140750441906352) (lf 123151745384506) (lf 140750441906352) (lf 140750441906352)) (node (lf 17181712592) (lf 1130514567077117972) (lf 17181712592) (lf 17181712592))) (node (node (lf 614411) (lf 3424613) (lf 882796792335859750) (lf 614411)) (node (lf 1368229) (lf 8633941003393546321948) (lf 1368229) (lf 1368229)) (node (lf 48933166948361) (lf 8486529200181396406336) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307900334283) (lf 138003608223776) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1812111379) (lf 1080958477897957420) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 123156845821996) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 119861129461846) (lf 16040714439) (lf 16040714439)) (node (lf 1666396739890462770) (lf 1103490773510832196) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 48929945329673) (lf 1053952273028038728) (lf 48929945329673) (lf 48929945329673)) (node (lf 9002857884217955877012) (lf 1080963973643714614) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769369) (lf 1117021358905032810) (lf 66526963769369) (lf 66526963769369)) (node (lf 1157561459784024256) (lf 7453250292487068925960) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1597603) (lf 3391803) (lf 7305793441184017317910) (lf 1597603)) (node (lf 2886000675) (lf 7896107267041817853976) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 1035945568885194810) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 1130511268676403222) (lf 15772442819) (lf 15772442819))) (node (node (lf 774698310208405636) (lf 3441009) (lf 936845485422542896) (lf 774698310208405636)) (node (lf 828759099600830600) (lf 85770363306012) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 50033081294923) (lf 1053952271081635912) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 1130534359360454692) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465171) (lf 100064886882358) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446929) (lf 1080958477025542188) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353737) (lf 128657893703776) (lf 132506252353737) (lf 132506252353737)) (node (lf 9224480056518695862450) (lf 1130534361642156102) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738724379) (lf 14630871130) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288719541) (lf 12214435894) (lf 106115288719541) (lf 106115288719541)) (node (lf 1126021967331868874) (lf 1130496974085505032) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227913) (lf 7674737322161552801800) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 936839987327189024) (lf 13221568645)) (node (lf 55528894275589) (lf 8265105198911463276568) (lf 55528894275589) (lf 55528894275589)) (node (lf 125357748953220) (lf 1117019159478976570) (lf 125357748953220) (lf 125357748953220)) (node (lf 15504007367) (lf 1130500273828397082) (lf 15504007367) (lf 15504007367))) (node (node (lf 1433745) (lf 3359103) (lf 891820484265033796) (lf 1433745)) (node (lf 1053937981793255562) (lf 9150593952646429409308) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1053962173196812426) (lf 1008916276150272072) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 110621361578709332567638062) (lf 134702523826218) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 810733704834072708) (lf 119856096297018) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132503030833297) (lf 900818886621462580) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134419) (lf 136355548954736) (lf 14430134419) (lf 14430134419)) (node (lf 16712130743) (lf 1130534363252768862) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236557) (lf 16644104312) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 963870384271835190) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451415) (lf 1130534357481406472) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178773) (lf 693631314334793740) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3342675) (lf 936849888569327652) (lf 1122313)) (node (lf 8412526040113556504708) (lf 8043591149838238384156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 1035933474257207360) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892553) (lf 137999849668640) (lf 1892553) (lf 1892553))) (node (node (lf 5435957261) (lf 1035911486239457304) (lf 5435957261) (lf 5435957261)) (node (lf 130303739076749) (lf 981879282807029804) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 16643981388) (lf 6376005711) (lf 6376005711)) (node (lf 202317723713616) (lf 134701986283568) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 118209782145171) (lf 1035933474257108999) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388643) (lf 8412679166894570913844) (lf 12282388643) (lf 12282388643)) (node (lf 122609976533143) (lf 8855491117547673960538) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105589) (lf 7305586267904576503816) (lf 2105589) (lf 2105589))) (node (node (lf 103364630315148) (lf 1117018060974129252) (lf 103364630315148) (lf 103364630315148)) (node (lf 4362526751) (lf 1008911876090232890) (lf 4362526751) (lf 4362526751)) (node (lf 1008928926708908190) (lf 134699570364428) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211553) (lf 675621313871790100) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 891794095985967124) (lf 1138821)) (node (lf 53330676293661) (lf 7896026202248525037592) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 8456339514) (lf 4765294659) (lf 4765294659)) (node (lf 6778806339) (lf 1130534358286712852) (lf 6778806339) (lf 6778806339))) (node (node (lf 1663115) (lf 3408231) (lf 936839987864404006) (lf 1663115)) (node (lf 12416508041) (lf 8043681221830785957916) (lf 12416508041) (lf 12416508041)) (node (lf 114912455614661) (lf 8634112159970596012096) (lf 114912455614661) (lf 114912455614661)) (node (lf 9224444023324234498250) (lf 1103478676735262756) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 5570256915) (lf 12080701492) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 131952938975276) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434569) (lf 128657222615126) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007251) (lf 134703328460868) (lf 2007251) (lf 2007251))) (node (node (lf 10330573015638421454856) (lf 622599) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 30239992635415) (lf 864791189114060854) (lf 30239992635415) (lf 30239992635415)) (node (lf 103972048137830297584074776) (lf 1103463281693196296) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3227907) (lf 792708307113869320) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 8191246163922941165590) (lf 1409359877)) (node (lf 12013838499) (lf 1008889885857775640) (lf 12013838499) (lf 12013838499)) (node (lf 55530236715075) (lf 1035947767908483130) (lf 55530236715075) (lf 55530236715075)) (node (lf 55531981545509) (lf 134700241453078) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 253969) (lf 3391859) (lf 936856486981271620) (lf 253969)) (node (lf 58827831894059) (lf 125354795368476) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979639883) (lf 119860189937736) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929839) (lf 134702523793446) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10182836931262867980292) (lf 1035927978913873974) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11216124835161333678096) (lf 8412535051706494795828) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1008921229322158224) (lf 126459138850916) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023543) (lf 138002265997386) (lf 2023543) (lf 2023543))) (node (node (lf 85232590831888008332066826) (lf 15033524320) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526455) (lf 100064014467126) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956382669815962) (lf 138001058430984) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178765) (lf 936823495189987336) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074183301) (lf 3490121) (lf 96762929217568) (lf 11074183301)) (node (lf 11611185315) (lf 981868290106933272) (lf 11611185315) (lf 11611185315)) (node (lf 56630687883331) (lf 128651317035066) (lf 56630687883331) (lf 56630687883331)) (node (lf 16577781959) (lf 1130512368456482842) (lf 16577781959) (lf 16577781959))) (node (node (lf 1695883) (lf 3539327) (lf 999907975236354118) (lf 1695883)) (node (lf 24741897609229) (lf 7379508371979579588652) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 1035937873914544200) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090831) (lf 1130514568553513002) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 47830836387863) (lf 128652189450298) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607889) (lf 900818889976905780) (lf 132504104607889) (lf 132504104607889)) (node (lf 1761367) (lf 8486511197877514797142) (lf 1761367) (lf 1761367)) (node (lf 1117028512710705334) (lf 7305541231908302716936) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1946378253) (lf 1138814) (lf 1946378253) (lf 1946378253)) (node (lf 1414162721943142426) (lf 981884782781349942) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105785658228184424395685918) (lf 1130488178260787212) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162391) (lf 76971719786508) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9740205143286557491204) (lf 3227993) (lf 936838888352776228) (lf 9740205143286557491204)) (node (lf 10846928735012479320070) (lf 8043600157037493141532) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486466154191170060422) (lf 125357211287616) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712081609) (lf 16443179040) (lf 16712081609) (lf 16712081609))) (node (node (lf 3288604689) (lf 85765799510027) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488486540) (lf 105564659515436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731147) (lf 117656200593484) (lf 7449731147) (lf 7449731147)) (node (lf 16175194289) (lf 134703329247300) (lf 16175194289) (lf 16175194289))) (node (node (lf 7896026202252887867526) (lf 1116998269764829248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 29140480991253) (lf 1035926878798266420) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951382) (lf 1026943868799320160) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007229) (lf 101164196823048) (lf 2007229) (lf 2007229))) (node (node (lf 270367) (lf 1080990363466727526) (lf 270367) (lf 270367)) (node (lf 3959873583) (lf 1080969471201902650) (lf 3959873583) (lf 3959873583)) (node (lf 6510338129) (lf 1130488178797658132) (lf 6510338129) (lf 6510338129)) (node (lf 3178789) (lf 891794094777696276) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p40293 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49de15083b4a2c3083c8b0527581361dbc09181e9039d49ce1df83cb168149c60c681891c0549be37e86ec8fb31f6446987b4a4db394c3458e62a21b44346d4526b8a2e49a632d86f0a4cf1db492c52658a1a03b2931c30706123ae2930d1ed1d7209fc11982ad1d39497e91a8f2aa483140427e9240a2a3035406d9150a4bb497492f8dd903aa377a92fc1e103ae37fa92ece031c92076c6f1525b81d2496637886710dd946c68d8806b0fa2202c06786d1050d495e0679187102520464688810a4ab063403c52538ede1db476f91331db949460359163050a193c76e524f91822022926ce2b1c1636dc925c18902c949263fc924791821eda915c06b245549163458ec8a4871dbc3b684ff0a06490676491331d8d48fe03480cf236e05b291ec76f0abe15a42fd8ed0a477040c0675239831a3a2a91bc4911e7d48d63b792338eda482a918c76d193e32843608caaa45f44fc3b2522d856a36b2915c03f00f148a6764864f1e55489e46987c0a2bb457419d522585b63abc1558f06a4471dbc3b68e511cc6193c8998e5ea41f026490752219e5e473c7a5521f9be2473c6fc521d8d821ae46bc521b8212486602d80b2a42f0b0c90ac8072427234c40951b5a36a2022908c09900b6483e08480b6a39f14548e7520d8d7635d2905c09f09a948260fd81d7019e02a4903c7cb11a21efa902c4911dc5480e07a82e10675480604c8051016547fe3b68c590d76314a8fec0710eea47f404781a103e147f63ba805100a607d23cdc03d0f4e01f414087b300321e6c4278464a3f7141c26a51dd8a0e47728fcc0ff01f636b28fbc4ff0a063caa8d6c8590f57033c3d587d48f4f2014406879b0f4e1ecc42b91aca34f1f3c06741b9a34e0c343b791a91ca63b747708db70a061bd46b98c5503721e8606787cb0f9e1e6c3d087b310a646b68d6807ca3eb033c23287cf23e7230442951f185de0b4a8f7c80d111a215a8f6c06b00da3b1a8f5c28123d308c416b51e7846e0a028f2c1011cf9478e28591cd00d61dbc8ee8ef30bf6473c2af91e19de2477e327842508d5477604c91db8ede1db426a51d981f239f28ebc2a905f602da8eac4250ad211aa8e9c68308f9473e3b791cea3a300cc16b51cf8aee17ea8e6c76f0eda13fc28191cb9de644cc7785161813645828e4d1331e69471e3f18164a38b397c8998e62a38701e40028164867b0cf406751afa35e13e46e651c1814e0ce43e091bf91a620828dec09f0a0e03b28ddd1b7019d46ce8d980cea37323043f14ca18eda32b465386c9194146de3f191b591821f3a8d9c7d12363449c0b251af861a469c6e680cf0dea0cf63e9833d104f1e9c41351ad801211928d5c68b1c7546a604980951ca5469e08180fb1b99469604c80b69d4b3a9416d8ed8a34723443ef51a18132074c0ea80b300b2381a8cfc069008203e40c6919d80f2456606791590f65466e1508ed88fe322b43f84ea99d5236c42458eaca3331db412182d6a32f127c2285195a25e0ce28c9c099016945de8bb8804a3232344402518f91a61fb28c6c303231708f416b518991a2213a8c3c8d30f9946163fa8226a307033c8c0d1590fe907363b7809b0399454e8a981d7013237ea8bfc79b0f6601e28bec27f22f71f94456880aa2f3059403c87df22ef23443d951758fee45ce46987d8a2e30efc20d516f8fce08dc13f916d8f4e20328b5c5070c2945a62d684d51e85229646a88a4a2cf203406787a70fa545863b79160a2cb026c8b05163846e09fa8b0c12903a1457e19c915d819e456e40f915991a21f2a8abc76f0eda040c19c881f0f361f2c06784f309ea45328aac2a70835454e0e981d503ae387c6fd915180b202ca8a7c76f0eda140427e914d9e6e44cc7a148b991ba1be43d6c7ad1171452e1379130a2931dbc46bc09b03a120a641488348f631ec446b5147810e06c28a2c1750761450e3a18762a2830d9c3b38383227f2314415c8d5105544f639e913c8f631ec44618766a27b0dc41c943c38eae1ce43c783c30ed544ee3a087668483090401c483391b220ca414c8d910511fa61b283828f5f1ebc3f448798a76185a416c8d910f10d7e464882c86970d7c1a580eca27300cc01a863aa26f0cdc110840e8a8f1e2437b88d711b222ca29ec53d01b2151a89ac021006a113a888c431222144ce04f850f08621362898c73d07960f841c8512f900a234440f512d8a2a084c2bb85f2a2570f8c3c1512980ea11f43ac847aa24f22b43f2465788fa195c32f8736a24b037c0728038848308fc12087368afb1d642be80750a1e11f2891c0750a1e11ea2aec1270ab9448639287310afd447e279852e910b2344442511d8242054288dc76d18bd44662959117909e4456468886884cb050c1328038a2270c7c3775111813e143c26845838b061c9c2be510f8c1a1e0a886cdc90b5a374a884c09f085644222fac50900ea127c214847c8be317d407485f0a21701bc08684ad011d442628384d0a20f1424253847a84cf09d41338038a20b0f943c1510384860b3a880c7650c8643fe462889591aa225287ec7350e4e0f1414683b0a1f71cd4393820f075d14ce299853901d943e646190f791b2235a87ac131039543ce69c85891a4143c63a38766a1df1af435f80cea1db0ccc37d50eb84860c8414750e986660b8a873c5230a4e343a872c45d0935) (ReplayFast.packedGroup 6 0x1db45ef92cd0f0e2e9495d835b0dda3a62967c6ff1d314b363b78bdf07e62e32965ce8b22663a22964c7fb0fca07e406d80670ede06340b2816b0226173c0e781d3044d4b16456883aa58739e494c8e72a57707e406d80670ede06340b2822502264aea4a3c3a1128d460606791810459251e0da86d122c2019c3ba87711c4a03e418a92c3082e4adc2069217128e10044c25217a2c2389420682111c864af40fc80e7019e457c3e582d911a2282c40f8e2b067e0af4379921718054b0e8b082111c864af418a8e2501f206d436881f901d2039c06d80670ede1db496080cf0f9623443df92c31bb600f496292831bfa048c0e781d30152029c16c84d5141638ec71584df0d164b1e71e8ca91c894b168b092c31bb600f41088e43257a0c5471280f903f2019c07392c1233945fe8bf87caa58745841088e43257a0c5471280f903f2019c07392c1019e1f2c46887b324ea37f401f819300f14b0604a80911c564afe9568ddaa57b1dbc3b684fd0a0238ec8998e38a577074c0e752b989fa033a95bc3a11c5d4ad68dc87eea30f006c06791870f3920664468818a3171db47508ed5013a462a959d2b31cdd4a6611e9298a5670f74773484991822122958c31b1d714abe41e8858a55b02643b682eb05a54aae3b684f124863b4c954c31f254f1bfc37652a5a40e033a951c7cd019d44560678531222a1f2a950c0f91ced4a7e08b81151ca24584714529d87ba3b5294dc09d24f520fe41f840ea5331db404e82e905a94a0e0c49282a52f49241124e419d263902703c06701e24a5a6ecc03d007e381c6ec92191c1d4a5e053807b252b491c3e1529382360592948c09505814a3e8b880cea51b0c6c16b527b8eda49ea945c7d3019e13f48ed8e8a906f235441b528980ce03e40fe822502ca4a168dc87f8a507064c712528190e249fe41e87c8a433026408382f3243120fe463883e8f571eac438527b84860c8416b52799032006c93bc88d0f49485e8b0876d01d2084437691999c861e1c7225183a30608aa8b8c8ad0fa13a4e7498e2503323692749c191031e36b2720ce411d2606346e84ca98e021bb2576c4a50a81231e46488c690431f4c067471b86ce0e0a368c71b10421b448b087750ee22bb465492770eea1cbc3918773076a0ebc145919905260efc17d8b0495db49dc3ba872f0e461dcc2058b05106a0ed41d7828b23322bb241ac40b0eda20d2368c76d0da245c4205883592ba20d488d51718ee21dd441086d11953105c4bdc76d24f11b4636880e71042395c185871b0e5e1c8c3b6839b051639441d683b500d60efc65483231cde39240ff840d01fe25ec655915f0f0e140c73591cf1cbd2c163b68afb166a0fcc5824ca980d6394c8d48237242e458a368c8210e3632a43688e50995349dc3ba87710eda4664654927b15f62cd41f99171160949ee3ba877324f532a63ba8773195249ee17d82931cb149e64ae8bfc99531db46548afa8da320843ba877104f2105c36852778eea1dcc3b6809d01320bfc48a46d18da23922939c06b0eda458c13f91e91ca51b46728806b1042395c185871b0eda07fc20680ff17fa25ec655833922be100441184f11182202414292670da239ba576c29305f5208638d88210e5e1c8c576834d12ba0ac49424be985620eb2576c8210e5e1c8c3b68b3507e610045828aed077e4a124aec76d17d20fb44ae4be98eda2fa45d5c3f3175532a659a840115d925762008caa90431cbc391876d22362bec1a68bfd24fa458415883af10691c6e410871b12ba49f25a9c2910759257688d872f0e461db48b082b1075e2e54940895b87f22ff2410c71b22361cbc391876d104245844ad8b5312ba2ff25a9c7750ee2105a4aec3f924ee2e524add16122361dd439787230ee21db420983af17fa20d61fc8b949043396472b871b0eda257c16c8b5301ae208472682db05c2394c6ef82d5004602da410c71b1cae2d4c3b6895f05b20a4c1548da901f620d472880eb1cae0c2c3b6895d12b6446c7298327046e0b1c40a88131182234c404882122c6479c1fc864b17cf0cfc37986e696a71db438d895f05b20b4c72982db05563932506c3670701282e04d876d16a520d611e82d48e370b643ba87710eda49ec38d839b08020fb45068a0b195620d472982d505a600cc12180e70636394420983a107aa05ec71048358eda283416c9161106a2d4e16a82d30066039c8a448359c560e848cd8eb88e3749ec38d883511b2230c16c87750e5e1c8c3b8876d17ce0fcc5a99283013645841d78bab08260d1c1698ed897cf49ec93c916125052d4e3b68b53077e0f1c6558b4119512d4e3b68be917560f5c5f38b418e821d9238dc72f0e461db493d83df06da0d9c941916124f20fcc38d927f052649cc1da8baa8e371cbc391876d0e3649cc89883af16811c6e3ba871b0e5e1db45a98bab07720e42941c2d90eda394c04e82d505a6008c11e80d70636393472b82e1016e377a93dd27b25064a1e1558e58a50b0a741d652839c9a0b6c72b927d8562396293dc76d24f610041f68cab25021dd43b8927ca5031dd43b88414a4f7458493c83f324f549fe8b087750e5e1c8c3b8876d24fd49ee8b087750e5e1c8c3b8876d24f649fe1d78415175549ee8b087750ee21db493d8bab24fb0ac420b527b8e5e1c8c93b52798e5e1c8c3b68be9075e)) (q (ReplayFast.packedGroup 6 0xaee18792d2839f073c3ba816303e608ee033818d03f208ec94987df11a21ecc3f288ad1016063407c81f901d2039c033876d25a601e4184830f062e001c020918b05064ab432586f11dcd08ee0c680f902c607e407392d306120c3c72b92ad1ca5073e0b181d3031a03e40ad81f901d2036c033876f0eda3944049811b25261f943f188ad11821f443f781bd037e073c26a8ec8839f024c0fc872f0e460ed441a83ef097e033a0b1c1f901d2039c06d876f0e5e1c8c3b6916104222514204816304760ed49508ed11cee49549718eb914160b5c16c8033006e073c26c81d31d92025c15d840d259a3af496492ad115a379c3e280a68577063492a92a1044a4a243fd929f115a38243e29275014e379a11dc4090422458407480e701b61dbc3b6929b04761f0478182ba8f831dbc39187710eda1cb404a8091012e39e46f48edf24a644cc8ee85690b0a1854770860513c50aee11d929b02c61024108916103f2019c15d8e7901f2063461a80cf0f9e1f044608005238d30d694d8e7901d2039c39187710eda1cb418c830b1dce3b5437886ed0e02199c30a8ee10b0a3b7430285691ac6100c61a47c188124a6c73c818d01f245fa15dc40922c207e406d80670ede1f0415d9283031a3a048ed8e03062200f409180cf039e1f2c0e988d10f7e029c16e92de85771f040b1840903f2019c15d800502ca0c448dd42bb8f82058c20481f901b6019c3b782bb039e044c8bc47c180ee03e48fc80f10f8239f215dc07705764b5c18881f92577019c8ce42bb83f2019c15d87c125b945fe033917ea3b7378c93a8e028f8306d436880e901ce1db407c80fd1d1e378c8ee91db1d150aee0e981b50da207e403380f10f820aec8ce47c181e207e403380a70f82234c3e68311019d08ee94d8163081208440fc80671d2e3b9407c8095062208ec06787cb0f9e234446087f50fc64aec2068f1105323bea11dd29b04223b9404a84091d2e063407480e701b61dbc3b692e91e8244cc26c8f35006a10ac27a8503039e3c947a58f5703a6010c24591dd0dda37e43808e0705ba3bea0b1c409128a08440fc80e901ce038406d80670ede1db41cd823b1da23a5c94d80f9031a3b94788809506220a4c75a8041046a467c03c87b311a2213c3cc92e91e8244cc26c8f35006e1074215828f00363c9432581630916119a974c0e901ce1db427d84ff1e6a3d5c973c6670de14b963458f40847710244a281f901d2039c06d80670ede1db411d92a11cee0634920925525c63ae450582d705b200cc01b81cf09b2074c764809725ca234c3e080a71bce4ab475e840d0616457a972c7cd0fee033c1fa8224a5c7251492a9241081239dc0c692a103f2019c04a92dd8622467292ac03d007e379c93a8e08a4831dbc3b69240847703a407380db0ede1db411d8f0389fa1414280914f0de2199c26a8f2a84773c0c020823b109e23443d9929b0812019c96e8e7901f24952970c3191dcd4b7611d885311821f3c0fc806700ee025418892dd019e03e48fc92df853239f28edc68b19523a62781c23b10a623043e781f900ce4b7c1498f031ce6025418891daa5bf08ec42988c10f9e4a6c0fc8ed9012a4b7603383111d02476e07c80ce9d53103419f4e3781d2036c8ed423b881208ec71b829701d2036c03380770ede1db4757913309b23ab420e842b0ad23aa42314f03a5363b641498e9c9c6f4a6c8cd8095081207e4188919f05423a0211dd29b081206d436881f9012e08ec3458e7906323b64149919f1d3908ee1cd840900ce38dc11d864b23aa4b6c3338ead05263c0a96dceb705263c5211dc0e901ce03843b6828f0de208ec75b4e37812e4a6c20481f901d2039c3b692db0de2025c94d80670c9647543338e891c6e3b7296dce991dce38de188919e881325140da86d1042245840fc80671c523894721929b01f24af471580950622033c3e788c110a610241cd8e371c761a2c90b8e449c6f03a407380e101b6019c3b7876d2266136471c8037083a10ac1478e370c964b662458464881345841088e43257a2514714929b1c560c4471280f903f2019c04a80cf0fa222b441d92171c8a1e1c204840d1c660a6471752c18c0a14c290bc0e901ce1db44a3c65d0de12516108916103f2039c0338947128a389472180f9062a4af490b92c1019e1f3c46088092517039c06d876d22c609fc8f48e2aa42f45844a283151c4a03e44a3872f0e4609e41da81b50da2019c3ba8771082e38bc2068931242d251603b894525164b5e07c91f91cf94a2e4a3821122c207e407480db00ce0c549699283031a380c74b92751bc6024496a880d111a4a2a96ac0e701b61db48b1827f23d239e2969c06723862234406827f002a001c8bc4945928e08440fc80e701b6019c3b6831525a6251474b818d23862234406916304fe47a477251c380ce1eec3f391c2a5a70c544a381f901ce019c07c80f11bc649d49568e031cf2062408a916322f605924a2c315128e07e407480e700ce1db44a288ad0fa2202c13f82850022192c06786f125a314148a74945862a251c8b0872f0e4609e41da81b50da207e407480e700ce1db496892c925a6251496a83510dda2fac74c86b921de46d68da8284a5ab2e6c5058aef057a39e2969c0e901ce1db43c392a71d314b463fd87e5128e4584397872304f20ed407480e70ede) (q (ReplayFast.packedGroup 6 0x24c282876f192a498c950c5ad1de526163b88775082e14140b181f901ce036c3b68e511c92395c7298787081a0b5c4c2823124c545e63b88775039e105c282816303f202549508e511c92395c11b840d24c5073e282894502c607e407480db00ce1dbc3b681cf0da239448bc91a91ca649b4067868b226613643e792231cbe107421588c11cba214c96c517982c607e407480e701c2036c033876d05ae4ab401b82311bbe024401e80cf25161f2c325864f11a2397c15dc7b322f1073e2828945039e07e407380e101b6019c3b68093019e1f2c3e787d111a2230445687b310a6202444592a125560aec73b8e8b1cf24b0c3c385ad05ae08542f0803325aa06142af839b02fd0aee282894503f2019c04980cf0f9e230442992a125561f44456888b0f9623443d987bf01ce036c3b68787257e16b476f82d3255a0b6415d8df2a57f25140fc85dd0c064afc77152c78e12151295fc16301ce1dd43b792ad253207cc56a821d03ae08546f252bd8ede3b7c3c385ad1ae94aae07480e701b6019c3b7876d096a136401b841d08560b5c76d8eb924a6193c96c52a18ede1e1c1ee85a5188907663b7876d03b138de3458c40928b1f1c0b180e70ede1db407c80fb01e203f47248e971d3239f46f18e8f255a477473c81d99d160f7434585ad1881073e3e381cf02c607e407380db00ce1db47108e291c86024c4a292bd03b238ac16b80371c6e391418b92a1251603ec07892bf1c5d4a8607480e10e461cb4325864f1c724a7e2bf84829c6f073c0b18e210f8e390c06d80e90eda039c0ec8e2b1c520b4c95e8945012607e403386f10dda192c71b928b06120d44717528ba2ce0a020ecc1cf0f8e390c95e8e29128a058c710809303f203a407380670eda0c3c0ec8e450de21bb43258281101a22343e980cf1c6f03ec07e8e2f0e0238f20ecc1cf1c520c3c3e38e43257a058c710809303f2019c71b8e3b0b5a1a2c71280f9019e1f3446987ed10c6132400b81d9037d43be3b692a68f8f073c1098e250f8e38cc20682b11c5d1f1e0e782131c5225140b18e2101260c5471280f90e5e1c8c1da81f901d2039c033876f0eda1f1c140864b21de1bc47178e450c9e38e48998e3b09fe033c3e587cd11a2234c3df8813251638ac1ee868b058d43be4a281631c42024c71280f903f2019c3ba87710652105c4bd912f1c8a1b2c931494581ce036c3b68231046e0b5c71547c780ce073c10981631c4238a471280f9128a024c18a872f0e460ed40fc80e901ce1dd43b8876d101a201444688d10fa6207c3e392b7082e0cfc4bd86f321de1bb472247c78426073c71280f902c638840498e29062a07e4033880d111a1f4c0678809118220e440a87c701d2039c3b6928b1c5608dc1ee8407058e1b3c9538e44a517058c1098e210126389407c80e701b61db416992ad05b20aec6ed494581260c540fc80e901ce036c3b7876d251620344028809111a234446087d3103e20e4067840507ba38ac16b82d3006e0b6426c83391c7638bc27f84f3258d237e3b7876d09fe140c96541cf839e251446f529385b20b4a941c0e90eda039c9535263862e019c07d80cf0f961f3c46888c1103e202419f82810de61ae43259230a25f0c2407480e70eda1bc4376864b0de60a04897833ea3b70b5c73c517988fa121403e515191aa22fe45f8716928b058c72483a1062a056c0fc806700ee39044a29292974b08dc1ee82d9058125163f288ad10164b5246fc1cf1ced0ffe3b792cd07470fb41fc8c44871b1dbc5d28c9508022fd210ac0671289073e0fc838d039e063407c831525a5073e1c6815b02c608540e7818d01f207e407380671ca2046c949917925121f8c6f381d303aa2304704883922a2476c75c8311073b0f74202438d82b6058c10a85cd039e063407c81f901ce019c1d08e510126046c1d1839d22f2379c1ff81d303aa38248a882d923b63ae418883dd071a486474d8041046a3b3c16088151026230446987b70fc61fdc03d81670b0e08b21c6c1631ca23ae41ee831105b23824760809303f2019c3ba87710ee63af420b82fb071a2d141c188311086237c601915f24861e228edc2d900ce4ab41778ebd1d360c2c020833900f2471e923882287ff45e46f381631ca2073c0c680f903f2039c06d80670eda08941f787fb07fe0f744568eb9104a0b4c95682d906723af28bcc1631ca2024c0e7818d01f207e407380db00ce1db40eb822507de1fec1ee88ad1d721f1416982d9007a029a1f7c11b01260fbc0de4e0381f2358e033808087df1dbc3f787ed1182234c3f187f702ce089c141c55f0bfa17c20e7c1cf04770fb41fc8c30839f063407c816303f2019c0e7823b1ca2024c94987df0fca234445687b30fa20a0c06783ef1d362516020807887df03e406a80db00ce01e401d803d1bce48640598ebd05de498a15dc03d12890a0e20692ab1d7908ee0c680f902c607e461a823b1cae0a0c72692990576394a141c18d01f2058c0fc80e901ce019c3b6823325a6470c18b888d1cde2034141423b83f230d411d818d01f2019c94987df11a21ecc1f78deb007a01e261ac18d01f20c2496943ef80ce06340fc92930fca22b440587df11a21ecc07c80e901ce1db41f792d300f20c5c003804108120a0e14189e38c961bc24a2c1d7014d102677392991d6d0fbe0c681f901f2) (ReplayFast.packedGroup 6 0x39f40608163235207641ee8e970426389408d9279052239ca93cc067008208d493c82c6a5cf391408d92e587ba070a971ce3b25c31e148d052df8f0e4b928a9ce9922a60f7416c81c3002a0b023eac7d5019d4b7672185ad1c754b6e72284ff1c754b6694d8edd0f424b3a96bc31125363b743d0915aa5ab23043cf52cfa4a613fc773514d8ede1db48a652cda4a616b47725199a3521dbc9668c450386046c8cc52cda5660f747158ee50f0e15a42f052cb819e4b263e588d10f6601f2961ce7903aa382a95fc48f031201ea955c18902cd4a86033818d02cd08e60e7829d0471453e033914ea513019c01d807ca463073c94d8163242f1b449368e6ea3ef37cc6fd85ad23431a2c264519b8ede1e1c2d68ad4a2b70c44970514f819e1f2c46887b300ce446e021848b00f944563b7876d10da21c4460883d10a61f5423280cf083a109418884d91dbd3c0e30291149d0b491c43647a18eda4b9a3c2c31107ba005c00c81c309820b1a11cc239039e0a847754239839e485c11c43ef80ce1e8211cc239039e4a6c18583ef02c646a40fc80670eea1dc43b68e9911be033c3e78e491cf2105c46083dd18062ff4429868b1d0908e61f78e9900ce058c0e783ef25360c2c8d481f9047239e434588df019e1f3c46088531d0a1e147244e8591be03a406d80670ede1db43648e8b22661364744841d085611942458e848f0b0f741f78785039d31762e281bc8f0b4a6c3ba87731d020a4c73982fb05b62bf211cd1a90da239e40fc83dd22361e1411c881311a61f3446f80ce989f44cc7a042398eda0b1c1628239046a0ccc62d86810cf231748808c4e994f16ac6204b058ad248fa1f7c40d07de073c074876d01ce1bb43b88775082e2c14653929b0616058c8d481f900ce1dbc3b98f031cde3b9c959912f17ea2ff417f915f22ae12fc7a691dd1e853c0e0b181cf253646a40fc806722be32ae3b686bd0d8a32aa653c33301d21db407386ed039e4a6c0b18ca717fa25ec959828d2461329e19980e90eda039c37681cf2536329c60186bb1dce0b6c96d4ca7839e4a6c15e919a960b1dc43ba81cf01d21db407383ef0dda105c94d81630ede2c142068cad19262ffc65382bd1dce394c3c381bb036e100477282131c5637960c69288960b073c94d80e90eda039c1f786ed06161dc43ba841702c607e4033840d23521db419e8cad17fe329c36792b287df073c94d87750ee21dcc78187c7082e0c2c1f7829705f51ede8fb8f3709f63d0a1f7c6f302c6073c94d91a903f2019c1f781991dc62c1416d914e87df1bcc0b181cf253646a40fc80670f6e456c6f283ef05ba2c16206912f160a0cf458386cf1cdd0fbe3ba8163014207cc10981cf253607e40338e531c56075c206811b07de4a242008a988f6f019c02080790f6e23044118ea89bcb073c94d816303f20354033915b04264a847138e4d1bca468474e83dd07dd4a8614b81cea3931f2c067514f839e453c109915b9d6a0a4c788514f831a389c1498e32a25f10341ee8af09e07073c07480e701b61dbc3b68f030de6058c0e7929b235207e4033830b22b51f1e90b81cf82c607e407480e700ce1db43e381cf0dda1bcc8a7912f1ca239dc7689241012603e406787cb11a2207c8e48ea91d79472694181cea25f039c3b681cf0f8e036c03391c91d2e03e49418efb081a44bc118823705ae3b928e4d14f01d2039c3b681cf0de2192c0b181f901b6019c3b791c91c9203e48e292a105ae00dc11884d92516025c73152a1a352394c8edc237251547163b7876d09fa14048e251c9a29e03a4073876d039e1bc432586ed03f2019c3b780932392476c950928b09fa140496552a181f603f473e87011d1d476e07380db0eda08c411b91daa39303e4049914f01d21db407381cf0dda1bcc0fc806725064a848e4915b819e10348ad833ea54303a4073876d0de2036c27e8501254210348978231046e0b5c92952a18cb63bc28e4c163039e4aac04986b701d21db407386ed2542453c0fc80670f564722955d2831cad4a869678e7ca39303a43b680e7039e1bb437986f12506196c37e8ef11dea18148bcc48f0a6145a61ee8c3aa29f0c54074876d01ce073c37680db06220c2c75c8ebd130b0d4416941cf839e251618c83151da5073e4a287c702c607e407380db00ce1db40e78ed31cde3a647ab914f0126033c3e588d10f66261477382d7047a3adc10a81991ea926160b18e6f012607e4033914f019e1f3446988130fda03a406a80db0ede1db41ee823705820b648a991690381073e4a287c702c61dbc3b681cf1da239ac4c28ee507ba45e427f8503231747247a05179930a3b9411b81631cd6024c0fc80e901b6019c3b7876d019e1f343e788d31182204c42982c70d163d0489984d91e6a1074215864f25b23c924c2c1631cd6024c0fc80e901ce038406d80670ede1db416b8037046208f426c8eb51e82010427f928b019e192c32787cb1e6a234415d41cf928a07e403387750ede1dc428281cf082e45e44c28093019e1f3c46088532556462c73b8ec91d7a1e1c9505263881a32528c5d2630ee21dd420b80e701b61dbc3b6823104660b5c8c587871cf23b7c950c40d0b5a3252931c50503f2019c04980cf0f9e230440487710eea105c13f839b0f0e4a849318e8b0b5a0ffa950c78724c6103495083fea4c7)))) (q (q (ReplayFast.packedGroup 6 0x118c23584910c961bc47aa53358a1614647a6428380ce1dbc2478463050614aa6f2c5a50ede1db46f29333813e4c42990c09f0ede1db4988c51109a92a2e2068a8a9bcb08142d2816325fe379498885030f6e13fc9678075239e027493d92db24860e847458c351de60c6c99353119bca0c6410285a50126058c033876f019e1f2c3e788d1118221a442987e326224a6c76f92051dba473c28a8e2b0bf6046c2af816703223b8a902d29b00ce1dbc21292050a160a747708ed50dea123c298828308c548160b180670ede17ec2af920508c54c466f283190126081403380cf0f9e23043f185a502c61dbc9919311266216ac79591cf0a2a4c8471d533182c6019c3b78ec7239e145471485fb0236157c0b381911d9d4cbe03392b71df238bc0c8816aa65702743e788c110121f2c468881f0f660c640b180670eda3bc499582d905aa00cc118823d04fe3ab41cd83a1042a38e40c2817aa6570c6419c840d1d114c4604e83190126081403380cf0f9e230440488530f9623443d981630eda11649948ec924520a0414282310032001c1cd83a105ae11ac03c8e3b01c6157c98853298126019c06787cf1182214c0b1876f084a4ca499680eb0bf6157c9958462a65b02743e588d10f66019c3b682d7047a3a6c020807d265712447675329884a027403380cf0f9e230442981630ede1db4327846b0abe17ec07582d704624a2a993c76f0ee214542fb80ed021e185a992c06707dd4c8e18c8093040a019c06787cf1182214c0b1876f1dbe3ae49918edd239e14549908e2aa647058c033876f084a193c23592f90abe3b8428585fa9bcb169497f81630e5e1c8c3b68ee71e86027493d8ed326461edc25f91cf076a391441a811b07423a645ca81b71bc94c8e773809d24f63b4c4a282050126058c033876f019e1f2c3e788d111821ecc42991f11e6e473c28a8e45264317ec08d83a1263f157c91f51f1884a47c498ec4911ea947c604e816300ce1dbc3b6846300fa157c01e80410bf637ec75b80eb23e110263e788c110121f2c46887b31dce027493d8ed3128a058c033876d08120c6c119821505ae09fc0c2802900660e6c1d0817b1c894bfe3b6851925fe4c6e1928946a5ff058c28c820523f64c1497f9315239e49a475c8ee31c564c660c8931787424b4a98ad3131e563b7427992791e5d4c4e27d84f51dbe49e479d530586160c5475e52ff82c61464102809300ce1db406787cf1182214c40492ff260a3b748f5832313c54c163b785190bf6157c1028093239e49a475c8c5b1c5549a63b6832324d147ae033876d1d8e3b7404e832323d54bfe3b781630a3217ec2af80670eda48c4212846b08c6192c24886f106463b8a918cedf24f208e28fdc5191e4b1db49544c5b82360e8491f45a5a462169497f829126090fbe327928a85230a44049820507ba0fba148c0f101fa0a421f7cf5706263c943b6876f22663cd4281809f26263bec1f78c5b23f63d2a62dc7710ee61db428e86f50e1631843648c5aa6271db43b791331e4a3d5c79a85030626019c06787cb11a21ecc3e788c110a6202414e8f5706263cd4281816300ce1cac3918ed10cd208dc327828712b21194234839b074200242af8e4300f64c460c28180a60b48c42d28f570eda1dbc97f91331e6a140c04f80931dca49ec76883170c9e4c141029310a60b169477292ff01f64c1418d8efaa6233c943b6876f22660fbc79a4f258eda1dbc8998f350916123c79291091e954c3e334930b8c9e314a956c31b25591b5e98586f50dae4c3604f80670ede1db424793070d724c32983c09f0ede1db4983530d8a62173c9845307a60e4bea976c09f0ede1db4283810f25da1362985c067091e4c2a78ac2b11e294c2e04f876f0eda175c984c463260f107426b511b80ce3cdc88d8f28a60b027c0b1876d01de03ec07880fd03b20b5c01480ed0a0e3bd49568df4a60700f4055483b8c9e0fba203c7d1115a20ec7a18313040e0f743c3840726063bcc2068e8aa607142414e8f430e561c8c334922918b10aee033876d013a49ec16b8ec9005200dc118823d062e3abc06780410f964a2c468864b057648a2918c76f0eda48c497f53018a2648d297fc5a50b563d0297cc4f300ce109497c52fd8eda1bc432584f301fa024c0338311019e1f343e788d311821fb4409885310121e1497d8f350f42479c76852fb80ce4be62478464839f019c3b6927b05ae3b4411e8315039e3ad297bc8690a594bd62869266a5d71db404e82d700524baa979cdf305fe44be16e912ea5d71dd43b9876d013a0b4c16b80ed047a4baa978c46300f64bbe2af818502f94bb601580eca5d7042418152e9813a1db419182d7006e1dbc28984d8a593192c945423980ce1db476f8f3b013a49ec19180fd047149e6286876d064649ba918c09f0a26135211cc2d7091e3b2411e83151d5e073e06780412591058e3b680e701d2058c11c80fb01e203f40e78e571bbe39948ee8ca9246139ce3b686ed0f423bc43808f2e8f8f3d5c2b48e4489771cb439184590b0a1dbc7158ee51dce15a43c38d5c852337e48ee8f4a83b33b946f48ee10b5a477476f41cf847203e40788de301fa3a3c8ee8e8b039e4a6c73c87c71d321a2c3b7876d03b20f7462084bb1835076611c80f901e2378c07e8e8f23ba3a2c0e7929b1cf21f1c74c868b01f6) (q (ReplayFast.packedGroup 6 0x1ae43418d7aa4ff081427880eb01be0b14049927ea6071f3446988630fda081427880d901be0b14049914d0812130c1ee84db09be07047948dfb03a6017405a527f839e3d048d08ee48bc31e1c2f051998f9623443d99224930b03ac06f82c50ede1cac391876d1e6a3cdc3348787188a35e46ba83dd0d723b744c28d7a9e33081427880eb01be024c3b685130a2e3cac7638315019e1f2c3e688d111a61efc3f6881310c6216426180090f0a2e9676e92ad05a637c416c80aa90b30c5406c80df0126136c26f8f191be24ab402e8edd174a02da22fc8591e4a251427a809300ce081422f80cea2d3468426f8eb9255a379a22fc06709ea123c22c8f250f9e23044298dd90f9a234c43187ed0f96234443487b3040a1c8c39586690ede1db46b4920b0a3a1dc430a848f09ea1164162809308be4bec914864f09923b4473b86b9258135a628e87710c2a0b143b78f571d321024302916888bf0b1404980670ede002400b842508be01ec0df8e8b043a35a26ecc45908c611a420e842526a248a47a14859891e13d422c851d0652024c033820510b2251428d80cf0f961f3446888d30f661fb493f855f1bb24662961c03509ad376607282c5036a058c03387750e5e1c8c961818302fa0eb40c281a300f607c40208dd8a333024c1028067019e1f44456888b0f9a234c3f680eb01be0b140da876d23321f1c0e782d70ad208c49928e28a4ff1f3c460885301be123c27a80670ede1db49844859840a13d4049806710b24d7406783151da248c62b08ece90b3144c10280eb01be123c27a809300ce1db49af80cf06220c549188eb9084a4ab416984631bce0b6442c84df24fe4c0a9afc0670f9a1f3c46988c10fda214c9ac8462a6bb144c07584f50eda1f343e788d311821fb4429935925f64d6e32586ff0dd14b0e10280eb01be024c3b680330226048416b81c3037e0f749615359840a0b140498017084a070c1ee9230a6af1fd41165355819e46dc0b353538eda0c1437686fd1d960c2477a5117864a13d43b686ed0de21bcc3259116a637140c22c876f02c617ec2af8067263610742129351245248dc23453518ede1db4994c09f09b14c6e281876f02c617ec2af806708c611ac248864f1d9d445e23491170a61476e3e788c110a61f2c4688869091e019c3b7842525f2118c327855f1d7a17c437a91da98ab47fc62a45a58b4a024c03393291de61bd48ae45a5861a0c5c75e41b980ce01dc76a8eb90c9e06e2162c5a502c61cbc391876d058a03bc07c80fb01e203f473e934907ba378c04c931b26964d3491a8e8b1d1239dc8e78f25076a389474c934f87421a2c5ca534b8a161454797531b858a03e40788de3013203ec73e934907ba03bc0b1876f0eda4c6c9a684d526954d36039831d01d94c6e2d2851126354d2e22c872b0e461db479286691d163a6473b868b26154c3e79d8f4d0d164c3a9a4ce79255a378a9a3cdf5255a3b8298dc2c501fa169428585ab1e754c3e22c872b0e461db49878eca858b16943b7876d26660b12790c76d09f24c6c8a64de58922122c7904c1b892a14aa162cde507ba08142d2809302c6019c3b782c509e217ec2fb855f0bfa4d0c60d8f2b00ea473c71d8f3f023606440b387df0fc6234446087f50fde06f49a38e8b045a075c2068df31de6026418e93268f430c943d053479c760c4498b8ec89837379416283dd0eda12dc25f8c1aa68b10345fe53438ede058c27885f70bfa0814033845909f613d43db92371e764bd47458f3f063e0664779840d2683020491cd24904590b166f28311040a1694049816300ce1dbc06787cf11821f8c16285ab1e56473c28a8e3b0bf6046c2af923902cd4cfe3b6931aa67b1dbc0b18c5d0bf6157c03391790236059c0c88f54a6770c748775339a44238f2954c067259145e679b91cf1c89316e102809318b5317628a85191e6d0b166f283110126081403380cf0f9e230442987cd11a60f742d281630ede16ac16285fb0abe48dc23187ed0126005c62e42c59bca0c44049820500ce033c16285ab22f21f2c46888690b4a142c79d848f053a3bcc37a85c30a594896033800900f9476e2fe8530a2f30b1422c8de50622024c10280670b563b244afd22923b50b162d2876d12be0b147a1851926350b166f283110126081403380cf0f9e230442987cd11a6204c3f685a502c61dbc3c282c501d60c9499d85fa92bf257c6f283110126081403380cf0f9a234c40983dd22f23b247798237244a0b028bccde50622024c1028067019e1f3c46088530f9a234c40987ed0f96234443483dd057216940b1876f0eda1e1499c9335266e17ec193855f08c611ac248864b0dce1bf47a3495f9bca0c44049820500ce033c3e588d110d216940b1876f0eda4aa418e82c51e86146437692f50bee1bcc79d85fd22f10b166f283110126081403380cf0f9e230442987cd11a6204c3f687cb11a221a43d983dd0b4a058c3b7876d0f0a4cdc247828308c612f426f855f2512257c16285fb05b2036428c80b71bf54aa62d2876d267a3d0c28c92a8a67b37941888093040a019c06787cf1182214c3e688d310261fb43e588d110d20f742d281630ede1e1499c9335266e17ec18f933b8abe4c74231533982c6019c3b7848f0506118c25e855f058e17ec11b85191da54cde0b180670ede1db499a85fb0abe) (ReplayFast.packedGroup 6 0x19c06787cd11a61fb43e588d10f6637c424782c51d260f74756c1c3000a01f2749d29b1dca1444720c7cf1182214c3e588d110d24a6c20492051dbd37c6627809300ce033c28e84590b9a146c06f82c50ede1db46f883dd188a453c3c38f290856135a6f8c7d1115a222c16284090f0e37662ff85dc989f0a0c94d82c50126019c2898517040a313c76e8f2b07ba0c4406787cd11a61fb440988632449313e04980671bb2033c18882832536313c76c4dd9989e123c289851905060c7494d876d0f9627b4468864b10d21ba437985311e22144c2478ed919530b143b7935f07ba174c6224c4f85320a0a5eec3111cf127b63e788c110a61f3446987ed26b24bea4f5d1b5019d2616187916285771db418f8ca885070b140b1876f0e5e1c8c3b68205050613c415d85f71e4a17f44c287ff2266473c1da92db07fe27ac92183a117be1b3c5ee49eb80ee4cf47aa87df1d263a6446893568fff1dbc278876d0ffd26163b784f10eda11643ffd20b0f6d0aee278876f0eda0aec9688f570a0613fc6279362857713c47924283840a0a0c049806705761ffc7928945019e1f3c46088530fc6261498d933105760a0c3ff82050126019c0b182c51e4a251406787cf1182214c3f1898526361f2c46887f50f661dbc2fb85fd0bf6157c03b872f0e46316c4f591cf076a389472083ff045927ae7448f330332089c10a81d303ae3ab490c8df0930b1dbc0b185fb0abe019c99e931d1bb11ffe162876f0e561c8c3b680df01d6142c28a85190a224cd49a58ecb1e7619a43278d71187e35d434583f30d764c8c6478d7306aa0b4a15dc283058a058c3b787ff1e4a0aec7688ecb1da61e1c0878c4513da27bc07683dd25610aee102809300ce0a0c3ff8f25128a033c3e888ad11160b143b7876d130a116489989eb05760f7462092df18890aee3b6876f2266116403a82050126058c8f4915324a60c6c15d51e99e963b9408784c6a2a701d410282c502c61dbc3c385e113de17742fe915301da0c6c77091e9090a4b1a8f4c5fd058a1dbc66985431dc619fc2c48d7ca2a706d43ba810f020e4d1c74781f31e8f075c8cd49eb840a024c03380cf0f9a234c43188130fda0b143b78f4d0812453408783dd046e1e14261895703820b0405281d305b202e46fd4985928a0a0c16281630ede1cac391876d0cd24d8c4c2864f13d635c461f8d7507ba1e1c35d8ee524fe35ca4c2c7cd11a6204c3f68205058a024c7a68409021e0f748a981c08fff081414182c50126019c3b7876d01be03ac7a38945019e1f2c46887bf0f661ffc8f489850a123d2c7a68787188a0f74770934725320b5c169803d1d62008c019823105b2085412c80a7030a0df409c81d3029e38628f4c2050126019c06787d1115a222c162872b0e46116433491e91da23b4c918d2310bc147a6102809300ce033c3e788c1101203ac06f82c50ede1db4964864f187e35d41ee84010f0e3b948f48286a59308140498067019e1f34469886310261fb41628f571e9a1024283840707ba48963c29199838245a62e584c29e8f03ac10282830126019c289850d0a2e3cec7658f2f084a0c5406787cf1182214c5d2846509223d1a5d2c76d26b5117e469886285070a0c27884f509f213cc792914c8507117c28e81630ede1dc414188598c2e17da263c09d063603b2239c067091e3762141c20508be0b1404980670a2a14642888945019e1f2c3e687cf11a2234c460886910c6214c2398ec71d923b4c2129169050511ce049820500ce033c3e688d310c6204c3e588d10f7e144428a80eb01be0b143b68473091e31747958859098e130c3458009174911ce049820500ce033c3e688d310c6204c3e588d10f661c8c28c872b0a2a19a428880e5058a11cc79588591077489426144738126081403380cf0f9e230442987cd11a61fb43e588d10f660b140b1876f08e60f740e18c3f0226005c002811b0c9e118c03d92ef1c8911ce049820500ce033c41d840888bf117c2398ecf8ede1db427b84f3231511ce102847308be0b14049816300ce3c944a280cf0fa222b444593631d9e1db43b791330126081403380cf0f9a234c43182c523321264964930907ba31149b08f54a6131f44456888b0f9a234c4318205058a024c9ae8408a593121403a8093040a019c20e8019259211f28ccc76d0ede44cc3e688d310c60b14049919926120f746228d6926c346849b053098eda1dbc89980750fa222b444587cd11a6218c10282c50126058c20493090f0e17743008ee306360aec1ab84c30a4a35ea9b1c76f0e561c8c3b68f351e6e19a43c38d75188a35e44f686b907ba35ec76e927f86360d5a78cc067019e1f2c46887b300fa001c94543578eda0274169835701d911ce278845f058a024c033876f0eda081478c8945019e1f343e888d3115a218c4458985226611cc981927f26ba0f748d08c4526c31e1c7a0535d8ede4c243c385dd0a423422984cf411dca130c95684df1bf149fe22f8067058a3c642788093040a25140679303130a1f44456888b24fe11cc24c84850f9e230440480e5083a0064984855f08fe192c1405309840a13c42f08f50a6071f3446988130fda0814049914d08121e14981527f840a13c4767ced11da61e1c2ee86011d9d11ce3b6876f22661f344698863058a4664981927f0f0e35e466984731aea))) (q (ReplayFast.packedGroup 6 0x235408f811d117d08e69068d708373081411c8d7d2536456c0498067019e1f3446987ed0f96234443487b3058a0a0c28e87710ee61c2c62a81b9091e058c669876f1dce1bd46bd85310f0e17f42fb8ee49afb0a0c11c81b9058a024c03389451afa08140674d7d88b21c8c3958669128a14743b887730e16123c0b1876f0f961f3c46888c10f66214c40484730abe17ec4f68ead0f8e01c46be4ead8dea073a6bec55f02c6019c76987c700fa0204003818504fe0e6c0c049ed88b21c8c39586690ede3af477e8efb13c71e1c3278d74847306e499f8205091e024c03382390622033c3e587cd11a2234c3d987ed19a519fe049806705060c4406787cf1182214c3e688d30fda1f2c46887b305720b140b1876f253a25540e18113002e001408d846300f64bbc717423985064c1411c81b9091e024c033876d019e159c974832313c627b22b3c09300ce033c3e788c110121f3446987ed0f96234440f87b3058a1db475c8f1900fa192c00280070dce070c13f86f307da0cfa11cc2831daa4ba419192ff04723bea0dcc205058a0a0c0dc929b0ace456c247809300ce033c3e587cd0f9e234446988c10f661fb4429867f19a70f74654c2c50126019c7564c558ede1db494e8efd18823114604c6bb188519fe28e87710ee61c2c3b7876d1daa3b9c37a8d7b1aee1e1c3648ee525f2144476f4567840a159a2d2cefb0ad238ba2b3c5130a32036407580df091e0b1404980670eda159c18880cf0f961f344f688d111a6192c3d988690fda1ba494486f30a6214b42d28f4109be0f746fc81c1016b074c05a45a5891e32a22b3c5130a3206e494d848f0506024c0338ee31dc906e610281b8839f1dbc3b68d7b1aee1b246b941b98506073c4a281b90572024c03380cf08b21c8c39586690a3a1dc43b9870b091e16942b38ed11da614441ee91db245231522d2c2b9128a0b142b390ef1da5159e0498067019e1f3446987ed0f9623443d982c5036a3c6403e864f000a4acc0e144c9a1de3bf20dcc2830eda03ac06f81b50a3a123c0e781b905a60b5c16c803708b2024c03380cf0f961f3c46888c10f66214c264851b0b4a47c47a144c98ede1db426b41b988b21c8c39586690ee21dcc38581b91dcd073e102851901d6037c24782c501261dbc3b684c91da20c540e78f191dca192c1ee86e90d063022264c51301d63ccc11cc6b7091e147414182c50126019c3b7876d260a08e406784250f961f344f6935f11a2234c32585670ac221a443186e909921bcc31185310d22174c4518cd311b219fc46187631af93cce28980eb091e024c033876d0622033c3e589ed11a2192c43486e90de632a42984ee39daa0c2c067935f080f1584771428382c60ca4141807325360c7420384f109aa3ccc96c8e7325a20b140b1876f17ba0f743ff8957264d3cce26a84f1063a116427d8e9325da0aec3db4e93a46a3cea26ac4f109ea13e4279914d0f42497a203c205080e1354141831d253601cc19482c50126058c03384091ce64b5c06787cf11821f8c79991150ede3a4a88ac76f1dce3b843c3810f13de03b2204d34b081235a47208bdd21df1dbc1ee8787188939062048f4d0a123cda6b4cee10a123b72204c50d0a2e3cba203c4d505060c7494d82c50126019c20390ef22b6033c3e687cf11a623044318853081235a414892351c8248dc21291a1266d1026049806705064a6c18e84d5080e43bc8ad80cf00e60b140b1876f08123a4e1ee8c4512ae1e1c076810f1e99101e26a82832536024c0338407189e456c06787cd11a6218c26a8c4f05064a6c16280931d260a442858511266a468479d4c4f8a3214347a5440789aa0a0c94d82c500ce313c8ad809300ce033c3e688d310c61fb426a82c50ede10241ee8c45229e070c0e087871e52005c7a6910922d2101a204c7d1115a222c3e688d310c61354141831d25360b14049816308123b843c392ed0bba3b7c21285c70985313e04985130a1a3cec770842506220f7406787cd11a61fb4431919889ab081426a49e98b0217ea26acc4f05060c74049806709aa4b5c06787cf11821f8c4f4933f1e670c7494d8073058a058c3b7876d17ba17ec99e92351c6e0f7462089570d164c9c7954e378abe019c76e85771c563b8c08d819102cd2f763b7876d1e6a3b947ab913307ba38dc7a049e98126019c6278283063a135496b80cf17ba313c99d828289ab313c141929b0126019c24789e909aa456c0678d698f9e230442987cd11a6218c3f6828325360b14049816300ce1dbc14885fb0abe48d42318e41002e4b92148c2c501263d5c772829123423d0226ac283063a4a6c26a848f02c6019c3b785fb0bee157c2fe911689ab0b143b7876d1dca4bf41ee84d51e8127a6141929b0126019c4f4915b019e2f763e888ad11161734141929b058a1dbc7998d68934b137c4d249e985060c74627876d0de2192c37686f325361734247851d058a024c033876f0ee21db430a89e917ba39e406783dd13da13564ab84d493d31dbc30292c113d244528d0c425234137c63b78c451876174c6194c4f840a0a0c94d8c4f22b6024c03380cf0fa222b44458df1058a1dbc3b6930322a646d41ee8c41188a1a2c3648c3f0cc23cd42888f2aa36b3b9428a8edca2a74a6c3b78f338f0e31142ee83dd0c023b8a6f8c20505064a6c627915b0126) (q (ReplayFast.packedGroup 6 0x73a45fc09d019e1f2c468881f0eda27ac945839b04620ffc16a82d90671132604e81b90eda132211cc11d040a024c0338567128a033c3e688d310261fb43e588d10f6606e414182c508b222fc11c83dd0e461cac33482c501261dbc3b68c41188a255c0e181c1187e005408b81d30d920b0470f911b05b20b740308dfb17cf042405949ed85aa0b648ae4239858a159c102809300ce251406787d1115a222c3e788c110a608e47698eb913da4c6c9188ed093db03ac9964239858a0a0c08e8567117e1c8c39584590cd208140498067128a033c3e788c110121f2c468881f0372058c3b689ed17ce027497580d704721bcc8ae833f05b20ffc16a839b046209fa11cc7230e56116433482c50ede1db4669864f0472073a669c2c50506047445f84590126019c06787cb11a21ecc88d8c55895615025f3c4590ede3b9c928864f187e10046ba49ed858a0a0c08e8567117e1c8c39584590cd208140498067128a033c3e688d310c606e43b680df01d6142c28389ed09930b5c26482d293db3b9c148864f257922fe391872b08b219a43b787710ee61db4765870b1e9a193c11c8d728cff019c06787cf118220243e588d1103e1db48b192a907f22f9a2b3c2050ace19fc18881b9058a024c033876f019e1f3446987ed102622fc1ee89570386070400a81d305820b6416e82db1bce486c74d48bf8f9e2304404850d00ce1db48f3864b0db31bf4373467f85060c440dc811d058a1dd43b7872f0e461dc47658237040a0f7466982db1d620aac1d6841307fe2fd22b3c1b9023a0a0c3b6867f0a1a49e49a982050ace121437e86ed01ae150233fc1b9023a1db47658ee1062a027419182d705a60814264c23105b2334a0dcc11d05063bd4162809300ce081433f8efd0632033c3e687cf0fa21f4c46988c1115a22343f6881310c61f8c44588af03723bc408f84c925364b8476a44c98a1201d477e8319040a0b140b18ebd117e3bec26485e10f0e3b542af85dd25d617f406b868d8d1a1bcc36c84a50c961202346c509094a15120dcc283040a024c033867f1dfa0c6406787cf1182214c08e82c50d1a4a6c0dc468d9dfa3bd44f6850b263519fe141811d1dea1db4286867f064a49ba33fc11d05063bd42868205058a024c0339305019e1f3446987ed1026218c33f8ef1023e49a476a929d244919fe1418205023a3bd493c81b99daa19fc2488ef8823b0b140b1876f0e5e1c8c3b6811d09e213d427c84f31d9e4534790868d2266473c76481b925fd1a3627a84f31d9e4c8479541b9876a38ec1ee83a11719047e3b7876d2395047628e82830ee21dcc08e870b03720b14049816300ce1dbc08f8d710d1a4a6c8ad8205019e1f3c46087e318aa1bd441d8c4317ba0f7471b85fa98ab0474346929b22b6024c03382c50372147414187710ee61c2c10280cf0f9a234c43188130fda1f2c46887b3036a1dbc62a468d840a04744a2809300ce033c3e588d1103e047c28e82830ee21dcc38582c50ede1a3437a8d7b188635f61f9833e8d1b1a3404e811d128a024c03380cf0f9623443d9811f1da632a403e84991ea932a60498067019e1f3446987ed058a00ec0028007007a06fc6698dfb03a60b6405d468d823a25140498067019e1f3c46087e30f9a234c43188130fda1db43b782c50372147414187710ee61c2c08f868d226635c40b18ca90bf64cc499e93230aee157c62d92e29ae3047c08e8d712536456c102809300ce033c3e888ad11161f34469886310261fb43e588d10f664a6c28e82830ee21dcc08e870b03720b140da876f1afa14545ee915318a935f63b78f371dba1bd41ee8c429ae3081408e811f128a0b140dc811d0a3a0a0c3b887730e161a3428a80eb01be1db465482d705a608c416c8cd31da620ec7684cd38126019c06787cf11822024162915f04fe0e6c1ff4ca98126019c06787cd11a6218c40987ed0f9623443d9851d05061dc43b9811d0e1606e416281b50ede2f7441d8c55a29a3b9c95987851952310c29184c290771dbc37a87871af51a3639587231e6e19a4756411f8a3a0a0c3b88773023a1c2c0dc82c50126019c3b7876d1de23bf462a820522660c6404e927b1de6033c75e87cf11821f8c34688bf1df61e1c08f883a917f058c3b785fb0aee157c997483b840a024c0338319019e1f4c44688af0fa222b444587cd11a6218c3e588d10f660b143c385dd0db2149c292883a8d1b0a0c04e927b1d7a0c6410282c50126019c3b7876d01d6145416b8efb04621e1c945811f9af21ae46bd411d83720b1404980670d1a047494d933f0616144c28b82051e563b7406787cd11a61fb440988630f0a1374261411d840a06e434686b7058a024c033876f0eda0c2c06787cd11a61fb445f83dd188231140e18015023e04746698c3f0c461d243289151113d334e32d92a91d8d22fe049806703721a3418580cf0f9e230440488bf19a63b742b380750cb6121424a847d08523b6a669c76d064649a4378864b23d522fe162809300ce1db406f80eb0a2e08147638315019e1f2c3e788d11182207c40488bf0c961ba4379915d067e0b641ff82d30736458c76e48bf9d8e019c8f391ea8d1b1adc14182c50126019c3b7876d1de20814899851724d23bcc3d08ed5253a3af498282371882311495480cf0d1a30fc3e6874911a619443f6889f0386) (ReplayFast.packedGroup 6 0x3c9408e85190ffe145c28984f101be1354188809505760c7c0b180670ede033c3e587cf11a223043d987e31952218c7328c4f22c2074471e8113024615a49558e18995304740b180670ede397c8b081d11c72048c70a8c3f807e2f9e0c4807890c704740b180670ede218c7318f4122c2074471d8113024615a49558e16960b047428c87ff0a2613c406f81630ede218c7318f411d9228a68b081d11c76044c4aac3a11609135615d831f023a058c3ba876f1452255494d8ee11ca6135404d81cd03a2048c5f3934d1813041c0fb4be7823a394c8b08e2b0ede026c0b181d10246382c0c4803f0da2019c28985190a2e251c77288bf0982123c2b4807b17bb118c4abd1890f650aee28682ba92ab3c94514831f023a037c28985190a2e255445f89470ffe0c544ab4a2981e203f49a34957812e13c418f811d00ce033c3e788c110a6218c7328c4f174a45848ea8e3c917f04740b1876f0eda397c45f8edc92ab04740b1876f0eda394445f8eb8928f04740b1876f0eda398c76f88bfa3a20742431c11d0da212f416247ff8412083472191611cd50b1604b848f00ce1db40e780cf0c961f2c37488d10de64bda0e7c067012e46b497c411d823a03ec07c8e7d053a058c08e80ef0ede0b1445f83dd12ae255407e81cf01f603c43ff894701da1cbc3918862928f1dbc622876d18821cac39185090cd230fc3648f14917f047407d91d9023a03c407c934890c70d1c5f4838c8fff1dbc3b68ef51e9a4d1c1ee90ef18823d2c3458f3b0a223a4a0e7c1cf0a1a0aec08e828381f647620e7c11d037303f407d8ef505623c2a08ec1b905060b143ba876f0ee21db40e7811d04720f746208c450d9e105c74c85d5881a2fd208ec11d0baa0c9497a45d590c61ffc0e78283058a058c3ba876f0e5e1c8c3b883dd0baa105c1c68bf5076a10348e78e888bab17543b782c5039e0f744aa87ff0506058c3ba87711da222fc5c6838d0742104c72183d5145205ec0908f51032e387245fc3dd058a1dbc3978723075a0efc5fa840d1d2d17560e783dd058a1dbc62281b90baa30ec2e687710c25218e08e87ff039e06e428084fb05060b141ee886326424d0a431c2b90eea1dbc3b98f4123ba0bfc6fc82dd15ed04760e781b909e2047416281630ede1cbc391876d267e0f7476588631e5e44cc79d84fd267248841d083b51719218e0dc811d09f6140479d93211e951ffe0dc84f1023a0a0c3ff83251ce64c0427d8ef28fff0a0c0dc82c502c61dd439787230ee21ffc778811f09fa3bec8e78417076a0e361ff838c8fff06e414184fb0a023bcc9908efa839f06e414182c502c61dd439787230ee2073c96882390812140c27f92cf013a49ec25d87ff082e237c8e783b5099310341c644bb8ede1db48c544098eea1dbc39787230ee23b9c04e927b082e3a647aa840d03320e345188291878a0eb211cd1cd1df9073e0dc81c1039e494c25a84fd25fe3b920e7c50126264c8477241c189e24ba49349314837306e408e8283058a024c0b18067040a073c94d830b019e1f3446987ed1026218c11c84bb05221024185820501261dbc3b683dd1882255c0e181c10992005408b811b03a60b0416c82dd05b648d44a392e321de1a2c5ee91cf1e550a4625d8239023a0814049806703720a0c0e7929b0616033c3e788c110a61f34469886310261fb416281630ede1db41ee8c41188a255c0e181c1002e005408b81d305820b6416e82db099222fc4a390ef0d920a44235855f0bf5251e70f8dfb1d6e017c5f348bf8ede0b141ee8957188a024c06c850b0a0e0a448fb87870166387c02f8eb689931dbc622876d18821dc43b9870b18123d3225dc239023a081404980670372073c94d830b019e1f44456888b0f9e23043f182c51dc23b6425d84091dba13242f0c073094a198424044c99dce0b142af8e370bc22f7225dc4c9039e08e410281b905060c2c16281630eea1dc425d856787fe105c1c644bba536024c3b7839b074e12ec71585fb02364c7a264c1cf2536047477082391dce0814049806703720c2c06787d1115a222c3e688d310c60b14285850705223b7c3c384250986171c2ee4239823a081404980670372073c18580cf0f9a234c40987ed04720c9408e82c501261dbc1ee89570386070400a811703a60b0416c82dd05b64bd470c8df51d624cfc02f80d9016508e6192929b0eda3b842868946839f08140dc809300ce159c4a280cf0f961f343e788d111a623043d9881f0fda202411c81cf058a047415c8409128a1dbc3b683dd188248d4264868da48a3b4a264c20501260b141ee81c3000a044c3b78955188a058c033916323ce01e41cd8d71030a05ec97341cf84720474102809300ce159c4a280cf0fa6223445787d1115a222c3e788c10fc60a0c1628163039e3b4c7638eb926623b2c03a85091da24bac2f087870bba035c2af85fd0d19073e11c811d040a024c0338567128a033c3e588d1103e06e414182c50ede1db40e78cd3013a132445f80e301d6192c654932b1ae235e435c8d7b22ba1a0c16c847d006e0b526b8c76f0eda1b243608d7d188132a60dc809300ce033c3e588d10f663cdc65485f500fa3ca424b8f5499a708e42b381b905060b143ba876f0ee23b9c92984b526462f743c3841724c639e20e7c76f0ee21dcc3b68ee10e163d3445f864b243a))))) (q (q (q (ReplayFast.packedGroup 6 0x74443183b503a6044c091831b068a17ec2af84bb1ad21a2c7648e3b1c2e0e8401f818902d21f7c46887d7027935a68b08edf1c56082461944bb80ce39147738ed304120e848b78d5c868b0c6c3b7809b02c60744091811322c2047436880670ffe2814619925309763b2471d8e17046e1e1c1d081891736059415e87e515de22b41a2880b17d61ae41434c338ede026c0b181d10246044c8b0811d0da2019c04b84ff0d163ae47058e2b03120e840b287e5115a1f4406780f91cf1281608e87ff0ede026c0b181d10246044c8b080671dce3d5c6ae809525a21f9445687d11ad2033a45fc11d02c61db472f868d00ea027418d82d3069e03b2239c0b7128a135408e816300ce1dbc3b684730bf6157c45f84b5013e136401b8035083a45247378e512446140c2358857111a2034946811d00ce479c72948bf89aa1dbc0b184730bf6157c22c80b7128a1c8c39688bf22c2160245fc4590f6e04740338e6f1ca2398c346864f084a4a642358e4d10ae08cc446880d050111ce39180b70e561164334894509aa04740b180670ede1db43ff8473096a027c26c8035083a10ac8a48e5d1cde39ac911848b0a061e1c2328a0510a623043e780cf01e206e48ee8dde88e71c8c05b872b08b219a44a284d5023a1b440b1872f0e5a1edc2398c3322c2218c1da858506361e6c04a8d790d1648a47a08e3b0f0e22fa6bcc76f0136058c0e8811322c204743ff8e450f8e3b4c1d0923f1ad303e474c4c338e461cac22c8669023a058c7328e6f1ca239ac346810f0f0e193c04e831b140603b2239c0b708b21edc08e87ff128a1354368816300ce1dbc397872301fa35a404d916103a2218c1da811302460c6c3cd8c33012a033c3e788c110a61f8c2398d5d0ad246aa6b4c0fd08b21edc08e8e6f1ca2398c32781ce90c71dd43b788628d1b047490b44d5853a047426a8d750ffe03ac06f80b70da2058c3b7876d128a1a347208d7922c20744019811302460b5c6b4868b1af644cc9768f2e9af735cc0dc85091e5535e673285091cbd35d607580df023a1b440b1876f0eda142c99a85111cca3cec0e8868b00660b5c770468d8e4602dc39584590cd21354075811d02c61cb434692ed1e9a39947658f4b0c9e45843c38e3d0b0a22fe2b48d648d1b04743ff80b7128a03ac06f86d102c61dbc39787230eda1a348b081d1076a00cc089812305ae35cc07c879b1d321a2c745479b8e461cac22c86691dca26943cd468d89e203ac06f811d0da21db47378e511cc649b404b92ad05ae377c11880f12649135614e811d09aa22fc3ff80b7128a1a3245fc0eb01ca037c08e86d102c631749938511117e1a2c795468d81fa13c407580df02c6019c3b7876d0d1a45840e880330226048c16b8d73096a44cc9298ec71c72385404a83a1031246ca6b9c4f1023a1b440338947012a033c3e788c10fc635743458ec91c7632a470b4d5d80ce391470f8ca91da5251e27880eb01be019c03b89471d7238ac04b83a1019e46dc926468d81fa13c407580df023a1b44033876f0eda397c737913324da398c94c92ad05a6025c7268ddf05b2033c02084df240e02aa26ac0b709aa0a7428dc0eb0eda037c3b7816303a200cc16b81230226458408e86d10e5e1c8c1da851b0a221a34669c2091c8a38ec514c68b1c551a368ad80fd09e2047436880671452269404a80cf0f9e23043f1868d00ce193c7228e1f19530e849254a2988b21c8c395866901fa13c407580df00ce073c7a18ec9128e38ec70b8237012a28a228dc4590eda037c3b7816303a200d428e84d70a3530ce08e87ff08b21c8c395866922b6019c7ab8ee51da2390c70e80950c9e08dc514c3a1031246c45f249a59dce193c75c479b9dce3ae4715878707422f9226ac0fd09e2047436880671cde0c6426a929b235249b428887ff1cd6033c3c387cb0f9e1f4446888c1115a21a4429888b261a376226ac11d1cde0c6424780fd09e21b44728864f09aa49b4288840289ab047403392ad0f36377a201c11d1cde394432784590e461cac334831901fa147427880670ffe146c7358787140a033c3e788c110a64c1a05bc0b71e490b163b7809b0132027c6ef89a51cc502de26a82bb037204740b1876f0e461cb406f84f10a26146428b87ff145202dc7328c4f1e7645840e880971c7a161408985691aba30cc20182c49453047428c87ff0a2e13c406f82bb03720c7c03388bf012a0c4406787cb11a21ecc65440b7823a14643ff85170a2613c406f84d5057606e418f81630ede1c8c39680b7128e398c7a08095062245840e88e3b0b0a044c2b48d5d18660b16200923e816f28a494d811d0a321ffc27880e501be0aec0dc831f02c6019c3b780b722c20744019811302460b1432592f9039e215418888ad1dca38ac70587e5181315a495542c58e5e1c8c1478299075d02de514929b023a14643ff84f101b2037c15d81b9063e1db47298311058a073c26d84df0c9639746ef86e900ba0d4405b4a29823a14643ff851309e2037c15d81b9063e058c3b78c091d92251c7318f41062a02545144c09823a14643ff84f101be0c7c0b1876f0eda334c0e8803305ae30246b8c311062a3ae2604c2bb03720c7c3b68c0899a7047428c87ff09e20aec0dc831f0eda394418a8c09a6b6073a431c09b039a07440138123181203b226ac2bb0372) (ReplayFast.packedGroup 6 0x26c0b181d10246044c141916100ce033c3e587cf11a223043d987e31aba12ec1ff92551c522f9c70443ff812e019c06787cf118220243e588d1103e1efc16c811d0da20cec8af86b907fe4a2c14284bd000e08cc1d080ab1c4e0bbc6ed44bb80ce38bc7078ca91d7911ce3b7809b02c60744091811322c230cc25d433f823a058c737868d1cae398c72f8e51012e13fc19f82090ffe473c710433f81f6027408e86d100ce1db406787cb0f9e1f4446888c1115a1ecc404888b067e38841d089eb04fe1ae411889ec867f03ec08e8163239e39ac3c3833f024237fc91581971cd10cfe03a809d023a019c19f821500f2393401d8043047a00e42148e5c867f04740b191cf1cd601d4033818502f605f41cd855f04fe177c73480070b2a01f20b4c081016e0474368816925361a348b082830372334c346876f0136058c0e8812322c2456c22c87b700ce0cfc2398edf1c76385c04a803f0312033c3e588d10f6648dc03d44738ede058c8b084590e461cb44f4915b00ce025c06787cb11a21fd43d9811d0da2458426a876f0136058c0e88123039a074c28584730d1649c474c85a5881a089219fc68d0ede026c0b181d10246044c8b084590f6e04743688067067e025c06787cf11821f8c26a85a50d161f1c9558e1e8b4b019c7058c091dc913565148e44867f019c76f8e3b1c2e3d0404a81890ad24d520dccef31daa1a2c77e416988b2020405b811d128a05a48b081b90ffe073c28d8d74837302dc040894502d21dbc04d816303a2048c08980330e46458414184590e5a13544f48081128a02dc0b4809b22c20a0c3b7816303a200cc089812309aa11643db80670f36033c3e788c10fc60cfc04080b7128a05a48b0879b0ede026c0b181d102261cbc39183b5050611643db81b90b4a282c16c867e8f371cb439184590b0a1cac33480971e8638ec7a092290ad2279233fc4590e461cac33480671af2457c8ae864f23fe0fb44f545a59de64adc71785a5012e48fa0dcc16901364584141876f02c6074401981130246135422c87b700ce06e43cd8a05012a257a26ac76d01d60b5c6b9416988b21edc08e8e6f1cc639440b481ff1c9105a63278097023a395c07d8067251608cc9438e4c810305a499f808102d202dc33f916109aa159e10481ff1c49135605b8169010219fc04d916102c60a0c3b781d1024622fc1918113260a019c26a85fb0abe218c75c8e291c123b2404a818902ce1f9445687d10ace033a431c1690ede058c05b80810cfe026c8b0828303a2009c0918035260a1db443186e723a60d12431c1690ede058c26a85fb0abe02dc040867f0136458414181d1024622fc1918113260a019c325886323ce025411b880d255222343f385671c76251e1d0816c8acf1cbc39183b5016e047436887750ee212fc2b344d5816e05a4040867f013645840b182830ede074409188bf06464c1403384d51d7249547148e091da202540c492412339135605b8169010219fc04d916102c60a0c3b781d1004e048c45f8323006a4c144318345160a251c26a4b058e461cb494f4947846e0254033864b2552479c27e880d1c86387444683a10312470a45fd3050eda1bc432d8ec7039e0d1671c83451c29218e70583451c5519fe982811d02c61dbc72b8e631cbe394407d867f0bf615dc7108e69109f082498c467f823a397c9348e53046e1b4404b8e5701f6019c3b7876d0ffe39ac8e292a90cfe1b9c379915d057a168c622408182d24cfc0b48459010245840e780b705061dbc04d816303a2048c9829267064606e432ecec909ab38ec70b83458742062496941cf823a058c3b787230e5a27a43ff41b9884a13ec04b93050ede026c0b181d10246044c8b08067019e1f2c3e687cf11a2234c46087b30f3a1f8c40481b9039e0cfe7148e09247a4aaa0e7c76f0136058c0e88123022645840338237003600fc6fe83a122c506e63b7809b02c6074409191611c1638ac1a28eb8810305a408e8e63267e109427d80b7023a395c07d81b91cd21dbc0b185fb0abe0474033849108c6213c46887b30102066472441b9823a394493383231ca608dc27d8097061603ec36880670ede1db43ff80cf25161f2c3e7864b11a22304373881f10d2202437986fd06760cfc13f8e65057a0fe4247852d097a31120b4c0b7023a058c033876f0eda037c07584f10a1a146428b81b90ffe05a48b081d10066048c16b87df039e3cac71c8e15012e00fc0c4919c839f02dc07580df0ede058c0b481d10066458407281cf0cba13523efc31106163b5226ac72f0e460a3c15083ae88e706e40338e0b1c563b8401f92be839f03ac3b680df0ede058c05b816903a200cc16b81230226458408e85190ffe14340dc84f100ce4c144a38095019e1f2c46887b3039e06e47658e3d1c320d160c4922a839f02dc982811d0a321ffc28681b901d61db406f876f02c605a40e8803305ae45840898123128e02543978723076a1dd43b88b050acd05a608e85190ffe14340dc851709e203ac033876d1cae398c7328e6b1cbe0c2c04b81cf091e033c32587cb0dd2234437988690a62180473440b7816e058c3b7876d09aa05a494d831d10c6482c346416989aa04740b1876f0eda11cc0b4809f2266136472f803503a105a623980b7128a135408e86d102c6019c3b7872f0e4622fc04d9161039a)) (q (ReplayFast.packedGroup 6 0x27418d82d305b20b5c9569299057247b48fd931508120b142398ec91c763cac79d8df31e820c541d0811b0ad203dc91f4473a3f61c8c39783b523da024c95682bb0eda027418d82d704620b4c16c929908e6046c25d85ad069a0e3225dcf4b1e6a3ad46fc8425008e137c07b80ab00364b543e144738ede4b7471e8ddb09be305468484011775102600881d11b910b1601980290e5e1c8c39682af075a15ec0c141d1802236d46e68db11b3a0c5402384df01ee047e95280aa8147028c08e8205242d047610291fb0ffd028e8d4811d023e485c0e882c50e5e1c8c1da8d710ede1db41ee80a31d9238ec7a1806b046e046c1d08b9b172a1e1c3648f41050e14542fd880d0abe22343f3816c81470f7422c872f0e460ed46b8876f0eda087408580a30b56310426a868b07423b4a051c3dd0ede1db4495892d171a2e5425f85ad09aa1a2c260811b1da63d5c62e82370bf6157c62d816d0fca1f8c45688c10f46205c3f7801b058206f401d80a305b2074c0598dfa858b1c8c08f872b0cd2074490b872f023a0ed41ee82c51d9238ec7a1922907422e4a162c1d1023e485c3978723023a0ed416244078ede1c8c39689e8858b0f74159821d80221db46da8da5269e375a0e8c11f242e1cbc391811d076a35c4008876f1b6e3b7c75c8e2b1dce01ac08d83a103a2116410e85150bf6157c0b687e5115a202c1528e9d046609fa10ec76f1dca4b343c38bde83a31dbc39587231dba19a44d285ab17b5047e3978723023a0ed4008831f0576047c3688e631b5239447108e6500de042c1d0821d0a2e03b40e882c4843b394471083a10ede1c8c39691fb1cbe161473585690b462f4a08fc31f023a1db408f926b0e5e1c8c1da8d71235247ec79282bb07ba0872141c4bd170d087639687230b0a13c48f687710c2a101c96e821d02363b247958f4105062552203c76f171a37c476883a11c85087627885ad25ba3b4474b8c4f02360e840808b8f019e1f343e788d311821fb43f181bd043a059208fc31f0e5e1c8c1da80110ede1db46db8edf1d7238ac037810b0742047c28b80ed128224f40e8c4bd126d047e715876f0e461cb48fd8edd0b0a3b942b485ad17a5047608f811d03a2485a19fcf570ee20cfa201c03508a90ffe1a380ec868b0d24076433f8c2a0cfc7a641d18566074219fc76f07ba43bc61d86051d310746008876f0e561c8c3b68db51b92375c1ee868b188244348e786692616371208ec2bb1ae207447328e490202047479241d19e4a0aec08f8d710a32145c08e828303a23a5c0808c4e85073cec0808e8a83a30f743b886150e461cb42d6857b1be105a60088dad0202373208fc0111b6e0abc76c411d8a2e47b428c84f1057646a400880cf023a047c0b481d11b520abc72c41d18a320e6c008838d221a0abc78385ad1e2105a6278851723da033c3e788c11012037c18f816924e639420b4c4f10a2e47b406787cf1182202428c872f0e4605a41d691631d923b442d6838c82c7058c160416989e2145c8f680cf0f9e230440487cd11a61fb428c801107ba058c157827f1b69058e00a823703863b242d68ed0823f1dc43ba82b1082904763e888ad111613c476f8e531dba3b847728e790b5a181420385da816f22b43ee40818a324cfa008c0b7023a1dbc3b68081013e0044039929b0fbe4c0408f93110ffd047e3b6876f2266027c08e8163023e074472f411f8eda1dbc04f816302d2047c0e8d2c303a1073e37a852c823f04740b180670ede395c71091a91cde03ec28180cf0f961f3c3e988d1118222344348853115e047c9a8841d0856397424584630abe15a42fd8e6a82d304740b1806722c2395c8d48e6f01f6140c06787cb0f9e1f4c46888c1111a1ecc4348853115e047c9a88035083a10ac72e804309164bc208fc11d1cde140c72b80fb0ee21dcc28385111cca1c2c73586d7107500463b6876f010244cc08e816300ce004405f80cb0ffe14442fd9351039e157c20e842b22c2397472f8de500862f7403e4011816e4c143b6876f010244cc04f84b5023a058c008811f1cbe3b1c07d916103a2048c1a24011816e020498281690eda1dbc899809f02c61cbc391872d002245840e883b5006a136428d85070a2238f47658f4d1e9616141d087870ad22f5a008d30502d212d408e80671cde395c72892230a0603ec1419351085639742458f190f4e00441404283823a141c28884031cc905a63b6876f226604740b180670a264ba49a880350856452472e8e571cbe39448d48e530086122c07d807d0f6623443e58805019e479c27a864b0db23992040c11d0da2020419f929b0d1a45846698081067e4a6c346876f0136058c0e88123016e0a0c8b0811d0da206e48ad816900ce01dc3ba877107fe453471d8e171dbe00fc0c4809522fe033c367841711be10340d58a3287ff020419f929b0d1a1dbc04d816303a2048c05b828322c2047436881b922b6019c03b87750ee2025c26a83ff019e13fc25f8e1f0312105c74c81ab081a28c21ffc11d0da24a6c26a80670f9623443d983ff0d1630fc70543ff8f9623443d98067187e387a19fc169010202dc4a2833f22c2159c05b808102d2251419f876f0136058c0e881230506458432e8081128a02dc0b4833f22c21cbc39183b5023a1b4423982b907fe08e427f84bf08110ffe50580970ede) (q (ReplayFast.packedGroup 6 0x3b9c73c8ee1081a087e37a8ca08373028c01487710eea105c05281f303720f743b982ff0b561b5a0e0d30f1e5d06e6982876f1d7239e46f4806b081a075c3cd85c11525058e008876d1bae36dc6d6868b07ba4d1208ec0a300521dc43ba8417050604740dc81630f0906e62ea811d260a159c19f8ed0814b1dbc3b681b9253a329a014c0a506461db404e82d305b20ae40519305040a024c0148ec91de63a2c035840d01fe07048af402981461db4052832324b61dcc3ba876d013a0c8c16982d7047a0c0c118802905b20ae49828205012600440e0821f0a3203b408287c71b75087e3b88775082e4c1410280930ede1edc3e3810501da143428b861523da146c7658e77043e3b4228dc093040a4c1428d87cf118220243e588d1103e1db4140864b0dd21bcc36c8e9701fe3aa23e3c0111b6a36b48fc806b081a457a3dbc0110ede1dc46dd8e7d1df604142d680ed0a1a185477a8605191a30ec1f98d6c814b0294074876d01ce49623c2c6d91da10a0e3b887750146105c75c81630505029605180a51dbe0f74764806b002237240378ef30d6e4c1410287750ede1dc420b8e8b081a03fc6018331020a014432e85cd0a3217dc2fe86170a3a12c40478185045a1fe43fd88c1115a202441291e71d521d242a3465d8ede2fd460187711e8217443098bf686633b7c77987750ee64bca052c0a30eea1dbc3b8876d082e029475c8ebd1cee0b161ee87b6814b1dc43ba80a3082e0294286930501261dbc3b9806b02c617dc2fd85fd0abe197408487dd07ba08dc3f387ff058a1f4c3f287850f8e0cc474082c1102a2304404827f07f22bf415482fa8fcb1cbc391876d09f612fc3f28e888f0b08dc1ee806b040a024c0678c5b0f9a1f3c71288d31182473c3f6881310a61e1474447ff80221dbc3b68dad0f6f10345fe87b717e91f9e05180a502c64c143b88775082e14343b785f70bfa1974084809900221dcc6dd805123ae3baa3e3c76d0f8d1f965fe91cf076a20d23c2c7850582118c16c848523fa48023eec76f0a1a17dc2fe85fb0ee21dd420b930500221db46db8ed51cf2103407f82c50fba1f1a162c05100de0264397872b0e461cb4260838d076a05dc0ba91cf221610ec15482c48fbb0814049872f0e4606dc11587fb115a1f4406784bf262a25748e783b48cbb01ac10280930eea1dcc3b682ff03e61e6c1ee82370cba1b5c3ee8de305ba03d457d82c1097e495a3eec3dd0dae1f4e3b6840d0f8f2ff43dbc4bd17e119761ee80111b7639f46f581d714ce0b7c32e8ea08f370814049876f0eda3b546f48e7903ae03d4206868d84562a5c54987fb097e4a3a0ecc7d1019d058e03587710eea028c20b9305040a024c3b6811d0baa07641ee879b0d1a16b474b840d01fe2ff425f80cf0f9a234c3f6881302c60b6c75a82a91e211e6e77d86d98b5a1a3615a84c083b30144050810d00de1dc43ba84170a3a4c1410280930e5e1c8c76a8e791dca076407f84c909fa1304067839b076a1f3c0d288c1011e202425392608bab1dd43b982ff03e617541ee868d0dae16b474b912f1bf11b5e3b78bf515ee103416e8de28d1b1dbc73e8deb1df6075c2d68a888bab1dbc76a8de91cf23b940eb840d0b5a2a4a08ec0110ede36dc6dd8dad221a0f742ea40a5814a3ae41ee80a31d7a1dd43b78771082e39dc2068bf50b5a0474768467f89e648ea32ec2a91dd513063ba872f0e461dc41d684130719029605184c1260a1dd43b78771082e029408e856780d60814049828307ba08dc28d87cd11a6204c16082d909b1146e28d8ef51d1e3d2c07f92b88a3713cc067810323c91366028810523490a0e3b886150ede3b5473c8ee51dc2087e20685ad0c0a3232052c7710eea028c20b876f03e604743ba877305fe1dbc3b8861509b20f7414185ad1512305461d8bf515ee029410f8de289b31dc430a8ed51bd239e47728ee109be10343028c74898300446db83dd0ede1dc410e811d8a322162051c76d0146036c07380d501d207e408e8e631ca2025c03583152506485c7379299255a0b4c27f8e4d1bbe0b6402384c1023e03cc72444c1802236a427184df1cba399425683510a810b161248038823b04740088dc9055e3c1a08ec2c5128a1dd4397872309820ed408e9299255a07cc159809300221dbc3b68db51b4a375c6d68db11b3a01ac1d084ff008e075c0798a81241212f453f411d8e5e1c8c26083b5058a0472260c2c50146084c15984bb80221dd46eb910d1ba636b48778db7255a07cc239cf471b390cfe2d690ef067d0b1694180a2850737e474b8f4b03ae137c542421d8ee21854008876f221a374c6e68dad0c0a30ea0e8c76f0eda2e541418b8c823b0acc0088db707ba0872051d27d01260474051876d013a0c6c16b802905a60b649569299040a0b1420482b3002207446e44409821e142407641d18022375c27f8db500d60742162c0a30eda027418d82d700524a6495682d305b20474049820505661edc8f680111b9207441628357821e142c07642c58e461cac33480110ede36d46eb8dc5221a278c6e9411d81461db404e831b05ae4ab4008872f0e461cb415d83570a32145c08e8e6b1cbe398c6d48e511cca377c16284df076a38842c283a10ad22ee208ec0a306ae145c08e43578eda027418d82d700520d5c376411d8126047415d876d0146) (ReplayFast.packedGroup 6 0xce415e82d914163b7a067c2b5019d058e00d92771019047e8b08e251c5e389c0ff80ff081a457c16c82db141638aa067c097036a1b448b0809b00221dd439787230ee236ec6d2830b00d2082420b91f91b5a033c2068a0b24f60b641da915f097e132208ed29b0eda01b44bc8e39023a1352067c09722c200446dd91f91b4a36b40348209081a047c6d08115030e058c1088dd309fa033c3e587cf11a223043fa87e3045a05940b3839b0b9e0e320b1c01122c2369403480970ede07340e982250ff21fec46088ad0fc61f440b380cf0abe13c427e85fb1ba5047e0088db71b761dd43b7877324ea048c6ce82ff22920b7458082110b46374a040c01101020a6414d8dbe816b00446df40a381460e32040c02922c21cbc39183b501020abc3ba8771082a00a48b0872f0e460ed4783838d22c206d436880a3897a38cc05183a11d81028e0518b9e810306d43689161013600443b7876d1b6a37246d68da500d60c5404b81ff074202046eb84ff0d1636dc5059299255a0c6c16b82d91b62367401980f3008e047c8a484bd04222f7c3c38dd28103025c03580110eda0c7c15d8dcd02d213cc06787cf118220240408287046208dc16b8db681030c7c5d24029802200a40408da9053e3962040c7710eea02d420b802925361db40b18ef31d163b7c20683dd18062ff432e80811e861aec3648bff0ce22fea0b1c029016a1dc43ba841705464a6c008876f0eda36dc6dd82c51b5902d6014801102c602d4014829b02d9069623a858082db4a6c008876f0eda375c6db868b07ba329a05ac029063a1db405a8519254d02d60148011016a058e14d8dc8816b00a405a829b097502d6014929b05760a6c05a411d8a2e1e8205ac0111b6e0f7410e40298052396400882b51b51029602b910a814707441f98bbe805300a40519305040a024c3ba872f0e461dc43b68417014a036c07380b51d923bcc7a18e8b00d6103407f81a71e82084c1da8e3b12f60e845c18bb107ba1b3c35d8edf25260cf205ac0a5014602d4109872f0e460ed43b88775082e070205ac7710eea028c20b8029002206946dd8ebd1cfa08e477e8efb00d60472052c7710eea028c20b8029260a081404980110ede02946e48ec91de63d0c745806b081a03fc0b6809d034e3d040b181b70bee02d43fd88ad0fa220940678cab1d5106de278828082c73bcc74580ff01261dd43b7876d1be607cc0b181d701d62a6454b85f70d9e17f48c141a79d163d0c10280930ede4b443c380cf192a300c3e581b711a21fd411586031e7d05b67798e8b081a00446e4806f1e861dc43ba84170ee61db41938edf06620f7404c810517fa300c32e80ed0d76142c3858bfe814b1dc43ba80a3082e00a4052816d034a069c0dc8e81002248b20e0c5ab071906e604e9305040a024c008876f081a03fc0dc8ed31b6a490c0e085f7016a1fec45687d1019e01a48f691cf1c510706769872b0e461dc43b9850b0a2a1c2c7658669043d06e607f840d013a0814049876f00d606e427f80cf0f9623443fa81c1050202d42fb428180d602743b680eb05a60b648af41c1840a024c07f806b09fe033c3e788c110a61034008876f038217ec2af8c5b1b4a473c8ef8dc483830274008876d01d6142c16982d9235d06e603580ff081a0274102809300221dbc6eb81b90bee17ec2af80b50ff21fec46088ad0fc61f4406784fb22f2046c4a340b58bfa041402880b5045506e6035809d0eda03ac99a82d305b2455a0d3c5cd260a081404987750ede07cc0b180eb0bee17ec2fe855f034e39dc74c88df1bc601ac07a80cf18b61f3c71288c1239e214c8ef8e88834f0814049840d01fe06e46f381d71202069a0dcc205012601ac0d381d71bf613fc62d80cf1bb61f3c90f88c1084a193c429846a834f1dbc3b6868c834b1dc43ba80a3082e00a43b781a70372070420681a51da6490c76885ad12e204720e0c6d91d2d0696082805100de1dc43ba84170ede1cbc391876d081a07042d584c10992324464a83b50d761b240d28c93191e19bc04741c181fe01ac982820501263d5c96885ad019e130426487cf0736230440482a904fe08cc75b41b980221dbc6eb8dad221a374c20687871929069e3b88775082e07cc0dc81a7081a0a040e0806b13021e1c76841a78eea07cc0dc8771082e1cbc3918e991d2e16b48cd84c1071a49741da8053034e04841dc814e85031dbc20681c109fe04746fc81d70b562a4a0e0c76f1eae37ec2d681d7152506e60088dd71b5a11cc6e9416d8ee21dd420b9305040a024c008876f1b763af473e82391dfa01ac08e8efb037207042fb85fb0abe185c1408283239e38bc95b811b22fa05b2141c7230e5a3bc42c0864f23c647bc0e14281813a1db4118823305aa0bbc75041c380d60a020e0c06b1cfa02743b680eb0a16145416b8ef51de208c408083ee837301ac10280930ede37ac07980cf0f9e2304429816301d617ec2af8c5b1c5e473c8f04163813a1dd43b9876d231a0b4a08ed305040a024c3b7872f0e4616b43c384c1071a32541da81a514be088c11085dd019e45c444540a58ee21dd4051841700524c1410280930e561c8c3b98327014a04740b1806f0372026408280ed0a16145438591ed0cd20a0c1ee81c10cfe1f3446987ed10260b0400a85ab03850b0616082c705b61a2c1568eb68507)))) (q (q (ReplayFast.packedGroup 6 0xe6222bc78b0f051136226802508ad2e7e02e8b8f8856113a38bc71707012e36399839293d7024404a89ea970f0f341984b058eba0eba580c3e104de0cc257bc7950c1d2a663c88782952f02340d945378f2214dc30b4a9387c21e0a544c37107292a161f0833c94ff1d740ba83ae94cf18ac19f4a318eba05d42bf4a298f260d6c20d4a0b918a1d9a502c7930f0527b6317862d007127ae19982e493d30d9c1ef42d1847a0b424f2c097012a1a4a453c8c7114d278e1a68412934b231c3b349858a1614ec07646938c3a1a4a4c0c09709fe1e624bdc10912f301748c9497188ca257e4ab807c92bb078405349558c620cfa4a3c043091611944a2c95700f5250649b90b3092e42b249bc48b092242ba2f6c5ed125b154c1ce492b841e04a40e44875814e21d41134901825e072246fc40d03fe087246cc5530bc60e7242cc4290aee2162433c6ab10cd23563d9807c91a701748d24665808201f20e0c6390381198e33186650e6d234621a84330e6d23261f482fe918310bc22748bf85ea469245ec2b31f49132696284c8917708cc10a917704fd22c61b882fe915f12841cc48ad89ee1e62455c03d092a13a4454c07b11474a5405448a1842605ea44ec7090a85226600e9192912f468c8c24891a2da12fa447c0f1007a01e20dec3dd0622028c40881bd002a0b1a0dec3dd040a06f2446c15102b2049417f488b8dde1bb4441c63108312206304852a90ff107c23148778242060a43ad2270fed21ce217845290e314542bb82a890cf18ac20c48638f361f0a430c6a90831217e24c86091ac62176924822690b3145414f4853814606fa426c79b0279211e27480a89087142414f48418c12089a41ec167224e135a383c5090a7d1c0e38387030f0520ee214844e9073180c2b18227250a059a41ac799230920c60b392b5037d207e09e881b816e135a409c5750cad203603e9177097d2026923807c900b145c214839890071cf439c83da9003108c32047ff883e11923fdc6ad05f50bf6090817a85f30bf43c082f88fdb21a429547eba48e01e23f3c1fb03aa00fc10e47e58852114a3f1c1090a8110be217842d0e6d1f7e10387988fb70c241d9c0f5008e0b843ed43ab87561ca41d947dda3de1192040c06b0101073603381cc8fb702448e047d380d64a2a32bc0750cad1f4602981548f4f01b43d347cf83fa467a2bec57d0afd09960a582648f9b03f460d47cb89ee4b023e0c5cd0f811f1e0488e06881301d420447b783fa4a823d4c1fd18691e9627a92fa80fb019c03e407980ce01e203fc06700fd01ee033807a837b024c0de427f80d609fa055c09101550b0e04a82c2837f024c0df446780da119a232c06d08c9029e04880a6898b025c262446380da118a235c06d08d511a60368468850b01ac142416780d2059a0b5c06902d5130e04b84c28153024405440ad812202b2163c095058d1e8e46488968f432354433479f91aa206a26ac8c109a91e76460887e8f3723043ed479991a24722268c8d109a11e1646888aa8ee72344430476b9086210238bc84310611b66448888e8daf224442f46d1917622a2367c8bb11411a9e45d885c8d4b22ec44c45b991b216e2351c8d911451a8646c889c8aa320f42a8469f907a22c2346c83d110519fe41e88708cbb20f44264649911a200a2dbc8ad0b6d1786456888a8bab22b444045bf915a1fea2b3c8d30acd134e46984d28b7b234c42345bb91a620022dcc8bd0e2d154643b85508b6f21d42a8456790e6154200dc7a90035146e3d2801a89af1e8c00d44d58f3e006a269c79d003513463cc801a843b03e4033821c89930f7410283110809130603381fb01f6064c01f81d5043912fe035898483a307ec0e844bd8a12178225dc075220d120e04f84d08177026405d43958e7a0e521cbc73d072d120604f84d288ff027c26b447d8eda1a82147c073051d0b5e04e82d6859f027416742d1813a0b42169c09d05a511ee04e910285ab027416a44738ede16e220cc76d0d4910463b785ba87df1dbc2de439d8ede16da1ccc07508f905ee038817a830301c40c0418380e2060a047c06f011d02ce04c80b28173026405c417f80e205fa0bec07102f90e4e39d864887231db4351438d8eda1a9a19fc76d0d3d0cf639e839286631cf41cc42ff8e7a0e42162c7390ed50b0604d90f48397026c0e541c98136072215dc76f0b7d0abe03a847e855301d4240429f80ea11ea14cc4b500510a1e2189122850701cc87542818022374211cc0111b91087e0cc8226843b4a5c03c41d18126045c0ea81bc839b182424c9340838318dc01c41b980b2464a0dbc0fb2455069e18580ff081a0ce20b6d1bf102505a602881052325047e03a8482823b17dc2fc85530b79033e18a806b040a0e748b18809118220e205ac4190ef61042051c8d10fd500a606780291e0d02068b182bd232900a60148081019e02d404b81b50e5e1c8c8b083af0da21dc43ba8413071a12fc051929b052a1f7c08e87df1dd63a04104806901fe1034752915e823b025c8b08e251c5e047c206811c814700a40da872f0e46458406783af0da21dc404087750826028a0b2c09101ea0b8402380a6819f00a404080cf0022372414f8ec905523abc119930522c238ec03483a104fe2014468881f0e5e1c8c1da8ef3036a1b443ba8771082e3a2c07f840d1706) (q (ReplayFast.packedGroup 6 0x46442dd825d1d3a070a76dc0f900e601c4820909f031a07f4767c315262d379615890b691c33b542488ecf1352121407280d300e637942a2909f055641fc15890b701f60c2476c88e111753b660389041031a41c26f2ced50922122c4d4848507a600ac00e867114023b6475790d91bca436a76cc491090a039406980730c9e14fc84f4ed587a63af44d4848501ca034c03a90dd0a8a379438490e1216641bc03a8073213603ec18b8071207a06340fe93169d9f26a424280e501a63b5403a89a9090a039406984911d9d3b5629f90cc9da7122c85f4ed1890a39f2767c53f2189226606988989d7307844314eb19d6241140ed8fda9d6307840ea8fd493533ae424a84991d621484293848500ea435c015801d1d5e26a2765c18d1fed3b2603a8071204606247ff4ec78e821e225fbc3a1062a2fda75cc3d31d723af62c989d69d733ac403780751f711f4e11987d29d63149c758852113513ade015801d0d5e1142758c487091e12340378eb11f653ad621284c29b43080c6d04eb1805600742428eaf8cf2114a752c82b07013a7630d86409ba7374c3b448638152218c09e4e9b8d5212024b8c9671f45001e00c800712e126461f183550835259e2478495217917e63d9918908c5116e359878287a7264422d83d30bf201d40378fc3091e437a1e9c6851d3a2644038806f004e00744768e9707ae0f4c4b390251f0e06240aa90009323116c752807500e20f6434285f90b06264474d8499131526464c6848d13213a963428ea4928f107c4a3475580ea01cc037848d09323e4222dc75507b2116a756c71717bd3a8603a806f1f8a193c7dc48e180e20e84820445b9d421d5407280d300ea01cc038806f0d0a0ac415586750d0215147528fbf2082427c86e907f20e242dc0c689670612238447b845b0f9d3a9675288f09d5301cc038806f1d523dbc0cb8ff09d5301cc037819103163d92752c9bb0b2a262a750c3d70ea93a761ec87549d3701d4038806f1f863df42b28fba8eab01bc2fc8fab0bf21d5274cc6c10a8d1d5603880750b064344864903309221594342898c8bf30394070807500e217e42fb87550aa6160274bc0711d123a5c0c8819920413a5e74480711d2740c40c690669d133a24038806f1d1f3ea40c78f729d17061c7b94e8980de3dfa740ce81031a064c7f94e819ffa06248104e7d81ca034c29f4e798e0615124c8c0752191259e4c888ed0446259a713ce2711e109ce3598273171b2e3417f4e7780e601c41b883b09bcb03940698de49ce71ee442a848f08c6002403d47d386121f4a3d3c7a7038539ae3988735049139a620f848908c539961198e5d862e070a72cc465019a070a404c52b101221b272bc051020a023a726c5170731392621584829c8b011c189823505be135440a82c29c870c3407a91a68b6316c446b4e4180d2082c4104e3d88721cda71dc5b3222138e6101811b03aa061c4184e378c1e323c2994e3387d607cc0fb812311ad1a66289869908721202696cd2d0b8633d2717cb6b157e04e45244e298056007429b84509c4f241409c891e9c4b231444a86409c431d7439b4e1f8f2a44aa1e3c757078e0b1270ec61d0c8138663ae857e9c2f0eec5fa4e158aa60e743c585849c1f110c3204e0b8e1e1d92704c75d0af51a8e30e88930d461a3a225c6b90c461a3a224c449089600e2201c0210805381e02e80ba9107027c04e88829bff0ca437c4dfd9f1a421424590868f471e8c45b4dfb8c3a190c38bc717113537e604c809d069a37d613482f89be709a41984df187c20bfa6f5c5230ded37a604f809b0821379e21291869bcb1bf42a24de39526377e48385cb1345376e35787829bb3094c5064dd788320e3435486ee9ba72314415871a9ba30d9409c838283eb026404d81f4834b1d640d24a9387ca3712491c8c510562832479c90711e604e449149ef8f5a1bda4a8c61d0c8524f639e8a92927700b406d81831b92254449d89ef127924ee49d85c5120d372604f809b1b7f154c1f749ef880227ba49dc951005a036c0bd8099013637246df893a9b9b0f940f9493b927625be1f28414927724ec1f6896e9b93026404d81a303dd371604c809b03e536fe3bd81f29b771d541624db787c6278a6dac1db1fbd091612282470e6d36c604a8307104136b690783eb232536a608785429b4b01ac11984d0915f10a44574da1823630d26cec09709fa1e626bec315041a469a6bdc0f501fe3d6a12cc23304b135e60c8816a9aeb041c17591a49ae7430424a90cc9ae3405c24a90149adb145c1544d698e123576284854085d30c6c1748cd3847a0b3a655c645195343fc3b24ca788de00e2647c071191d32864538690992b1be4649c7ad119525164a284629923167c34687bc991f01d42c14c8d807a137c0544c758b5a130a62ec499092a40e262dd295014d313e026813c988b03ec03c47d9892e01ec3ec813c987f04bc46b4c3b89a61ed261ac06926a930ce319875b0e6d306e06c80d70dd905b6183833902da4a42604c307046a0b6c1614bff841e04a40c14bfd8a2a0aa23c5c50f0f152fde0fe91bb02d52fd61b883e906790ef63ab83bd05890bd617a810723492f9e28c911297bf186c3214bdd8ca62f6e350889297a7052419e4bbb84d20bfa5dcc55308e5056609181c882a705640108152974b1aa43c1478b8862) (ReplayFast.packedGroup 6 0x3b3a49bc1fd109d1fae0ff848501ca034c29f88e10022064c07c803f126e1fac3fc49378bfa2384008819301f2038403a8027044e074c44c88f583923ac244cc1d31131238603a806f002223847dc48e78c0a26a2471c1e111c5239604a823709a5238e07980a891c301bc03a80711eee062c09988bb835623c242ec13d10b71e6c3f7460b808a03cc75c449d8ec6182c24e43d38ac6161c2c683d313e1213e0c687cf90ba01e23d5c2e101551d5646587688db31eac297460d846609fa203c6c10ca10e2e1c58fa3092e42f21c5c49109123e8214cc48b2181004600885cd191e01cc038806f0716183414c86d90eaa14042038f9f1f7e3dec7ca8103061215a447282ab1c823e2c8b682330f530e8413f44078eaa1734647806f091a1584308840713c11d5603a806f0b9a323c0388fb71f723ddc30085630c22278236cc2990b9a323c03a80710db21d5424c903b0322158c47a83d913ce18442c989e08eab01d43aa85cd00e24374859903d09ee0c241558edd0c2241bc30288e70f9d1b662e68c8f00e601c4248848f213e410485b8ed90a020194105856911ca1b1607d83090f3230d43d9800500f1183676880110b9a18343c886128d3f1dec309449b8f2a184a203c6031f090e2e00885cd191e01d4038806f05620e2c7d18f731f5206c44708f7e87171734647807500e201bc1c590c7205e158c0c881b111e90e2e2e68c8f00e201bc24890310ad206c474988f4853301d41c5829909220e7e24790cc8533431c12ec4992189004675e8ee30532097424784910936004415890cc802312142458491073e101c00880e301a601c40378027003a1a7c3628783056206c438486d906c20f941f0814e8db3009c00e83e707d6053a34fc2b12181126e14c8ee3080e185c14c825d0922122c03980711dfa41b481c90970daa24da1cfceeb1e3d09767718299080e185c14c807100ea1a7c81e906f031a03e4863839f04ba435c021807900e201d481e906f03fa063407c87b90b7e08b4158840d2165097603880750d3e40f414c906f00e6426c863851d087a0aac24d907d10b6225441582b104ba42ca362c0e501a63adc2a0469f8532125c771860d0d8a1a7c03a807300e241ac81b86d521251b16384807512821a7e33c8e288c1b034c24280e50a81101e03a84070d8a1a7c36c860d056242d236cc075056242c424c90b28d8b123c24886c50c1a379486646c5a1a20ac485c44078f22121407280d300e6101c24784910d8a1b642a090e28db301c4306907120821b561d087a88d8b4284306909e880f01d4039869f080e427430687548d3f431c86484990c1a4312203c40706121b1407d8075109e0aac83e440786121b1407d879500ea101c34f906f03220e8445d469f846603ec34f46c580ea01c481e903f0932183481d4407861203ec3c687910f2a032c362840d080d1b1603a86c5263241ba362c07500e2408a203c97d12fe260c5a087410d8a43e43c442999dc601d4038806f05320e2c20387551f6e3ddc1558f890466185c3ca879105623e0c7cd8101081a1a7c28f897c880f0e2c03784071f7e13d41558f8b0c2e01cc0378f95046601c47bd879505623e1c7cf81010d3f0c240fe80650742103413f88e322cd101e1c5806f00e601c42468f931ef2159430b87950f1a0ac47c28f9d031e1a7c203840d12fd1a7e2068982880f03fc03287411682230c87b87890a0610344718bf6871701d40378fa31f5212347d3429980e201bc14c81b11d1223c214ccee31d7a0a641cf869f01a6121407285410c1a101c03a806f07161b547798ef91ebe12247ae438b8d3e034c24280e50a8201d4039806f005600741c58f9109123abc7c7438b8d3e034c24280e50a823b6c1c546d581a63bea1c5c40700ea01bc77987090dfa1c0c36c838b0daa3ebc3278fb48dab01d403784890daa3e6a36ccef3080e01d403787090dfa1c0c1c586d91f3212247cd46d98142024403a807100de01941848d7b0daa3ebc7ba8f811f6a15940c781fd0a0630d436c801708d51b5603780a11af601d4038848900923ddc7c1818f03fa1b5443a82e105563e2236ac027003a074c0ab469f81a6121407285410de6183420380e100ea01cc038806f00ca00ac7dc8dcf1ef63e547c381fd1df23d8404880f31dfa3ecc20f87090dfa3e7c7508fc50612140c8d392a30faa47cc22f869f08d61b542af86890bf612042d08fbd09c6130a77ec0d3090a3bee0728541005600747574ef981a600746d6920f1deb1ac43c14ef380ea01bc6e78dc309123702203c0e501c201d403884069de348bc3f44eeb8056007439d84528533121407280d300ea01bc7e18fbb091a3f0430987910a8108e6072806f00564d4414c82389343268422189c09dcf217410a4ee3873e26ea770c8c510561fa23aac07500e6426c3aa90989dbb41f424c907a9d7b01bc03a8ebd1ed6121480f84971daa406a75ec4851d7a122c248802b003a113c80e4ebd80de3af42448f691db7121476ac02b003a113a75ec06f1ed93a762d98e489cfb16e446148e1831e159447a46d990aa47cc89391a7001e059a1cfc5fd073e0f4c4d48ebd090a01bc73e8fbe8daf1cc439285808c171b5c466439f9352121476a849111c21da446686d90c160394069853f1db509761198309008203e40c687a900f20e7c3d987b50706))) (q (ReplayFast.packedGroup 6 0x23b276acff11daa3f8a7f9c1f117fe06b27f8cd191a7616346604fe39a46161c6654fdf8e821d1c3a18be49fb718bc13183929fa314447e84fd78c461ae43484ccf8b2e16242c98a36947328e42c88599199d28e651c858d14ad2e8e3a3874517453c66899920b1e3216127eac13d22ea089a7e8c42b09013f0e35d8ec69d331d0474c49ef9196148c4f74fc186663eea7dec5d71d8d3eee64a8b409f6b1b0437b4fab8a2e0a7a592cb250b862c3a7d2c45d080d3a96129874116821c5e88088c50e263a92387c70f0e2d35ae02c80b29a1b05ec2c24d059a1a171c2e08d049a1b35ac2e18d0c9f3b171c2e08d009a17342c2e18d669aff43fc3b14d0f80c2114256bc7590e6d2ad66878ab50b8e2b5a687c5cb0b92343a56ccd7f1a22172c56c4d7f8b8e172455b4d139afe171c6894f9b978617045e24f998b862aaa7c4cbb70b862f0a693cd270b82171455e4d279a4e172455d4f8598f6170c6374d2b9a56170c6784f839a62170c67c4d299a52170c6774ca9995238727c0c5c319ed3df67be85c30b8233b27becceb0b8e349a750cea11ea13de68b5920a9eef1b243a4878894170d948a88a0a9ee7172c5854a7396c2172c539476788ba16347b987669eeb1a844614f7391963dbe36786509ed3186c3a191008ea30d943a885b89ecb188c3648eb686bb154c704434586ba0d1223ac75908ea15ea7afc5cb19dd3d763a187649eb7187474a40bb80b602ea7abc2531eab0d941c04e3d886e38f27a8c6230d921a3a7a7cf4d1556171c55e4f4d8b92172c6764f4b80b6464a7a3cac70b9633da7a1cc6f0b962a3a7a0c35105f53cfe19482fa9e771d146454f37887218ea79ac5070a261c2a799c50709013cbe218850f09013cae13582fa87470e8c5e14f298eb219a2670c3e319c126963a089a49e4b0efc1d54f218022266a4cbc011132d3c66074817a9e2b00cc01a82d701d64ca277cc0e701d23be2788c7390f1a1e0a785c555007120fe41f87669e0f1e54307851d0ded3bf63ac857a91eb188c3a188f49df71c6c89f8b409df30b5c01b93289deb3b74757ceaf11b53bce39887250af53bae107812903953b8e28986ec9dc3229445a86f69d270d347494edd8e921b043c44edb9db635426b8cd711ecd3b6e3608d4899bb1aec3648cdc9db31aec3648d4a9dab16242c98cbc9da3155c39b4ecf9ae63ea222bc73908ad3b2643b81b09d7b0d4c181482993d220a45064eb98d72353a75bc45d0ca133861a6830293c327846704eb19dc243c2757c8c716813a8645391429d2b1d048804e9384d60c0a739c01113150c8604681aa8487090c19082d69cdf048c0ab4e638b12290a729ce530c02182474a4e5f86461bb2729ce910c0a3d3a404c0fd101139160488e4490eb03cc43a4839840220e242fc0fd10bd073607e81cc87a703fc1e944078e92101a728c0fd1ce5390e0488e429afb01ac6be421f81f2087a3d5c0470f55239603588e484b3010412c484781ee211a6b4c10f1ad12576022895c915703dc45547e783261f9a3e5c1010f951f060ad87c08f8f00f43e34bdd89e62f722fbc2110bed390610888e097a70fa45e948e3808a238a4c8c793132136b60848dac96030f2c58048bf821222fa391c0930eda1dbc04b8e632266397c04a8e53253639449748e6f0e561c8c7204a678d56299a098c21102613a263c68dba9c2f052470b447b864211ea73ec6710d060e62003c64f000d39e6049809513d1397628c832301d939063278669139538a637d8c930ed138960c9803f11bd379620f846690ef060443b81b28173042405c4db585b6069a3d3c51306461a743754007800e1e9a6d8c05f02ad22ee45d8db5208d1d2e3a787450e96364266fca450b8a284a66dc9e119be1ae467149e18d821aec66d45b1807a2782098c1310b6105ae8bd816a9af708cc18a827e98b7014c09081a102a1311610881588c6b18d401c47b18e821ec25fbc42910852f7621084db098527c632d8e4c93cf0434258808e93c303c462d80788bef14442d985f684e70f9c13949a987d61e4477a46e9807e3112373c6e701d61ba24c1c61b17be1b045ee45bb8b76201a4bec58b0b2234ea4a0c057095e023a49bc7430c3638943b248f59cfa1d92070c64f1cb9004600880e100e223d4248848b1db640e247ac07100de12147bd84891daa3dd21e9c1e107a51ec63d8878891cf078c11348e18b66072a427c1fd01fe30d23f5d291103236c2008c0110fd6062442748bb83c207547eb489981ca034c73c47eb80221fac0c5884f826601c403788ba8fd70044099807100de22ec0378011030e3e1a3e7c20b0ad2059a1e9c2e1014d06de199840e81c301d41e9906101c20ac482e40e1802201d41e988e101c2009c0db81d311ea004447083d3113206de03a8071204604540998ec900e641540db87b522e600fc09e43d391c201d403887eb128224dc1e981fd2076126481e43d391c200440c980f9007e01d403980710f9e426481d90b1022a06dc3d9884f234617f43db83d321b91f3e4708011032603e401f88e70f9d24de4a088e101f2004401f807500e225f447382b1126e40ba473c5fd11cd25fe0fe821c92fb1fac03a82b12189250600881e103a601d40698071003a25048c98fd09283074c00881e100ea034c039801d1282464c7f1494183fa0044470819301f2) (q (ReplayFast.packedGroup 6 0x138c454424785a60b3c123833ea483180c100821ea47f04a472047d9807e1f6291ec41f0912111272fc69d1cbd48ee08485072326009424152378c5611f291ac0fb00f909f613e8652a463140c11987dca45b1a74240522b8b922412914c0f9044a492403d522587aa06c2911cc930ec936961b385b891ab01046d288d4a1ff2f7c87f9142a44314046be4c3b987601f290fd0b504960ae417d521d8652104a8cfc3e706e20eec19e41638466058c6bd4e9387c63a4a4c1c74913050f4e02283d2928b061c4a2511587d2467a773c3e122291eae07a87aa9ca31e343094d69894a35a24aec0f312b90f263ab878d079121360c5884c857f1e5420a4081857e02026d0c0f91dcd1f7632787dd01c125160fe90508f6f1254021807a86a70634728848f224e1edc00b8005128909060498da080ab0154120434386a60d0c076521b80c244d40a8521980a6023a5ddc3e71775485e086808d0a814836030844e95032a042e58bbca41305d40d7520786060c041a182d69d7b02bc75e520580ba01840f747dba15641e47f487db2119480604d809f07dd47fe0bb858118c615fa149c3af05260ed28e0cca32381047604d809f01b604746f451fd82de0ec2635c3e5145131a663486c918d547ee3998725075d47e61448248a3ef290c2cc8cbca3e3463c3da51ed87ca07da8f5c5cd0c2526163c886170362184c109898494330fcc50c51e9873a0fbc2f6821101d9479e1ce8f7ca39f473c5e751e5874240d28f1c06102a946161bc88d6995f37248e4803897db2fb4657509b8aaa10ea3a5c75d213509d63a5918484cf09d413351e186e230ca370c6e108f93d9e2f186129d17178c5dc4e819d023dfc7458f66975f2ebc0144ed18eb23b428efc77b03ed436e86d8d3ca04b027c81251dd87f20fcc57351db8b8e31ba8c3c1c7230d476618d82d29c43154c71051d786360c7c23e51d586360b3a857c20f02f9211e0248846a0db08f416a5025885600e27b6d1c3184911fe23f862d08560e4a765d02520023b2c7b65051822a059a812d0511ef6064c8125051830e06247c344c1a0da3ecc857901d09824142345c68b0585474e01b80330ede235c07493510051474621b8482a30718ac8c151cf978a164c5d950f581aa43d2133c3e904cd47360f481b298c714541cc4bed98c60fb45f651cba1a21e1c86951c98ab6071c8e4903707dd47261ce84730902071c89251c5838a11ca5d7cf352415099e13391b723892e665cc8baea38b051419e4b8587e62e1262fc3ed18bd333e21491b69473333c51c51c38b26301a096c12d0e6d47063ae8ed0a37f106437082cea377051401c51b786e60dd401c4ca386ee328a8dac39d11ad46ce10981b0a36305bc0d55183a30611f2651c3790071315e51a8597198130063c4874918ae0fcc65146c580d61b1242fc19910bd2ebe6008401175d4276528909d1a7546be5a088c307e60fe487b8b951eee2e4a8d6c1c503e145be8b78c86a3571d742ab83790e6d3ffe7ff8d5a946305d451885830aaa0e628a2c75d228946a66188a0d16e946860ba83aaa33f052419850e58e6a0eb25c5c3f307f22e2a7fbcff7190d297e29190e494bb42ac206906694af0fb451645d18ba229742eb8a568b9f297c2e78a5aa33b2fcc2008ba097330fe41f98b98a3372f448cccc3107da32228cac1c507dd463609281270e6d462e1bc83ac9247248c5a051838c561ab420c851307d609ac17d86ff230538ce07680af1c65461e2ad84728b0b17ac0bc8584a30b1d0c6b2518387d60bec3369112a2ff20443fa517d9a4a294c2c78ccca2f7170c51e51798d76151a8b8c591149d45be63c8591145d45ae5848599142929366638599149945a62cc8a42a20f00b488351679626164450a51639a3e1644526515d96261634584515b998e163468f4d1798ce163463c4cbf9a2e163465f51579a4629442c78ccaa2a71604450857aa29f1874707514d85c216c289fc10911a544ce37a86d8878f1e341e3512f86c20ada895c2890761202626d8808a24710a4157511b8c3a1a3a88bcfdf0ec544561e58a28a21b0584818510b8d76325489d5107803e05540fa4eb78d723ada881c297076143e61e78414a1eb03642fd4f819f0234ba877c5891a353c669998f18a1d7171c5db470f8e1e190a871c7590e6e18d631986348eab1d5432149a58616040c8af48db934a236a870c5891625437e130826d0071436e2e38cf8a1930f5451450bfa50214aa3aac6a50ea91fae18387ea94171d1c50550bd89fe130a85cc76321fe254258ac5c7147917860ec85e10bb529560da81f084470ccc11145d38b822c522e8c5d10ba6295285ac61d0d210f261e482c49bf70d941298dfa8be714442f94cef8b8e33ba858cbc71492058468d50ad8d6a1e0a850c1f103e601640aa505da0ba32f42c58a349fe31d147f8509d8b2a332a5e9c3d117a5426e2aa8736a0f71aec7dd506ba2e6214282ec5870b2a290a82ac3330df122ce35088b2a08f171c5b05045a07634ea3a6c6bb0e9a1e2281fc6bb1d5f3abc763503b8b8e33da81bc511090140ce2e38cf29f831aec7e0502f9f6a324c8a1502387aa06ca111c223081d406e35d86f6a02f008c01b844ea02b32c42e38cc0994332843b24fff9a7a164c6664ffd9a7a165c5294ff798fa164c6334ff18c461ae43b34fe38022) (ReplayFast.packedGroup 6 0xa4409981ab03660f140ed82a105560ac401d868d0cee254c3db84b30e760174242845517161f743048f2d1b9621e44ab807e8fbb02340c28291026606cc1e281db05420aac158803b0d1a19dc4a987390eee185c3ee8d3a930b093c75647dd8e7634cc49b8d348f6f1ddc30b84a1130a1edc7418ea71e461f741008da092a71ddc30b8133035610f425989850fba24ee5e28c7d07da30923eece5312763a32346c485094a12ac3ee804d0d191f766e08e831c4a3bb2346c68d1b863a1c03f80f90f6a1ee43ec85bd0baa005c22285c70b391a36084895300fe36ac6d98daf1b7208cc3ee80ff1baa14342a181ff081a17f4112859d0d1a1ff24a9c7b30f7246242ea8e690b3a13c42fe85428077023409981b303b60ac415582a10cee06ac2428291030a254c63484ab00763a1c7418dab009a01fc3da85bd0b9648f201dc1d3090a0754084877f0efa02e48c982d905f600ec4958e5b1c9e392c1198ddd00fe369a6eec7b30f7646244138ddd248a39843d387dd1cd931a6148808d026606cc0ed867705560ac44a981d3054212140c2873b096601745c589791c0e115406b80d905b21074634803f00fe1ecc3dd9189104e21e46eec1a71ddd31a66d98daf1b8648c43778dd49717017439d8e871b5600fc03f87b3231221e422a4953894a254a4c2c71f0aee44b45ff927907dd254e3bb86171e9924ee30186091e91076e04681330366076c3bf813303ee1df46d58d9b05560ac40f08daf060636e41708a6a83b7023409981b3035612140c2803f00fe1ed4913895303b624ec01f848500fe1ed48b981170279254e3bf813303ee24aa49dce471bba0aac158895d1c960b8472a4879a48a1074215846309ea3ce23dbc4a11b811b8607e87b68693186c93142918efe432434191cf10f21ddc14892d112761b842f580ed0692184a2f5c7770bd6184a370c7770bd214d430743498692254c38e877d0dc10d261a48291239e178c2f581330e761c743bf87770efa0c8c385844d241215dc8b281f112a60cfc91d81db24aa2a724a9c291026648242bb873b089a19c497385cd25c649544a98eaf235e31a24a9c73919950a469298d2525ca345c97487190e422e2c1e28291239e0fcc151895313094ba69738d2524a62e2e5c58d16a5cf1c64390828b05214b9600892d113194b8e338887125c2495466652e18e76113292ad2551e2e3bfc24882b51b81495624484971e020ad46e152538e72348a8e7c1330d06473c904c1ab056a06b28e7c7390efe473c8648ff6a39f1ce476a8175239e102c39c925292771c6438f803101be39f42c08175127521e643c8683241121e63bb8878a413021c09987391daa48243bf90c90e724952904c3c524114b7e02b87e4a5bb1cec3f252db889a370271bc5e91c6d4b6696887770c26185c2f58532a5af34d42cb8a4a958f2dcc5288139158d4b56099877f0e7a07d447952d38b8e33c2968c7190e3e01c403a858094cb14e430b45d1809a48f22e7c5d10b9e29921dac75b07690d9e1b382bd07bd4b3e356863108f9328631186b91941278e1eb89e2a59b048c7204f3f85723cfa368c3290da14b2e8c68038a5930fbc963cc4507394b0e129870ea58303ec10a51c1a38200e295fc60504554af603380fb060e07621d9c40d06160eca8e3d1c704294ae63b78782a56f170c5564fd5822a07f47ea52b58d761a42959c16d21694ac62e587aaa55b016490752ab8246049c23952a9877222c236ec6dd12a94a9e39e833d0eea1cda142c3150509439639390e4a54b32945fd84011751001e2818006a00315944a247d583fe04043ea4de18a120aa20edc1db1c8e07846ee41db83b607546f04ffb9f9e3fec0eb90008fbb140c20f84890fb927e691186fa924f27e448c8253124d4a86020807aa53f08ac412c5bf10493a3e7478199031a40c27b8cf71033206348164f719ee2063c7cf529d807a029a536c5c314d94a6e08d8166a533046c0df5297848a0b3a74ec5111d394a562888e48a38f471c19c5293862a1e625fbc49f17ed4a3e21284fb08c94a3601e807aa51703540748540a51312d41ce5287842207221d3c3a701693f4e04a80931fa505b611a82db02d94a1601b803506f610ba941c65d0f9149fe1f586ad1e2149f63c686169083040442050af825242ba93dc18102fe0354010808ea4f3143c218811e9103123444052378d5648da36dc5050db549de034806b074949d672b82b6a4e704840bf471782ea06c2387c7170e1a1c3a38bc7170ec949c61f290c88a5b13cc2965037a36e00e40a1833c8f131d0c364878888731cc423983ef087240da937c5110905478639e91e0a4db176c0df918f110d1e8e29184430dee1e8c320526ba43a3eea934c6bb1952446c26d86f6a4cf1b045ef87a30df13cd679a86df067d269627b820d1349498e360864111261a8432982790759237636788dca43f0f8490f526187c209bc90f525f899e0e7292ec3c10169496e1db913ca43f0edc458515f820613dc8af46d18c3a1a94368921f0c85496635d841706523eea1aac3e306aa1e4c20b4ee19dc21a3a92bc063204949568e792539ffe0fe47fb41cf8206073a928c0672595414601f811703aa03e40df91f100f5082e105856320a149362808e68a49713d42b28e68a48b13ec2128462a487127c42c48a9822e07ec0df42d3892e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x291a5c9c2ff227a017c0a84b918b8a34025c5c5971a652e1663f83f3184d2c1e9528c5907da2f92578cbe1193a0fb46284aef95de2e9c2008bf895df0fe41f98b9094af4a941fc83f3172528ce5198ae915e210045834a33a3ba2bbc1f68afc9443271c52b8a32938f271c5104b73a0ce3dfc0c89020962b2e645f64a1b881a36e250cca1514d604e45704a1389ea18242468530940f01640ab49d580c2055a296c4db0a59273e07e84990a623a1403d49c79432286a4dfc10d243126de1fc8b84936b30e45eb83ed191526c649e83e502a5217642e81be930b172c6784861813e02744304961936a16244df48bb91763fea4abc6b31d25245e081816c913726dc2e189a2823b1dbc06f811c90fb026404e87790ef60c023eac4fb1bcd1ede06f80dd013e02746eb475183ae089a350d2af0fa91a3648b8a07057a258231fc2692229115e35884568b530fbc943839c8b3735fc70e4567984617145434383813a027c433436b87ce09a417d413786d604dc1c144d18eee185a235c73b0e3a1c6439c8687053a19a2220c6690d0d109e3a3922f1ea9103e389838086ff462443d434992ae49120edc1090077141c2a0401980321cec39c873d0076285c5b38b7316d616645ac86830cee2dd45b8840f16d900ee01d8019162a00ec2cb8739207600ee0ed803b00321ce469d8a470b32315c33b8d35027604d47ae88c50e7634cc676861b0e7234ec3a189b9137a24dc880844106fe093c26b91510b8616da0edd2d1136100ee01d801902660d2423581db084e294c525873914a21cec524877f1d4a28540fb8a350e76292472b80af147a11342218dc10dd249543388566884f00ec00c842688d71ce48fb8d2283b700ec00c873b0e72109c52481db14a1109e0998195032e109c72b8daa884f1dfc0fb41db946a294c30d8b41118a22540ed434980321cec39c86830692290c5248a51149e19dc5258a53081f186c2358b408693065409a813b0692103c33b8d1c881f006439c8d230e76346c96191671eba233c3b5842706520d34207916e884f1cec68d87391a463d7446288371ed2093c1bf824b126e186c3a180192586459c4d989af0efe1df417d82b919d2110400d8c2113d245442d485508693006496a86830e761ce433b83491ab2351c6a792d91ab63da4961824b16461d0c3bf877d06820bec15c82c9194235521a4c6770d06121439d877f0eee0d2421384d11a7e2f2475283f9163632041a6841689a32d0446190f70e761ddc2688d4323d63b72268cb41027604d430d846b139e274c3db4427827604d439d873913b235146ab859b1a9a2f3c4ea887b084e1344127827b1305109e30d87490d82261432088930d421d44213865086931a0c39c8677027604d4242873b0e321c8431f89d91a8a355c2cd8d4d13aa1b0443e879d0e92186c34684d3130a0d2432083bf1126226c64390f70d421dac89b8edd0ca2488432949858c361d2420f8423080e227c44a915106fe2f7a346c7390e7635141b489848c7f19dc341873b0e321ddc38f8b41118643dc31f8d3f1a863b742e6857b094a183a31fc01925aa1a0c33b813b026a121401d871d0efe1df4752863f13962c6c4e387b70c3a3524387824b0d1a11f417d84190a26444a3dbcb41118a225446187410c8244041bf824f0b72108c268801b108a15442e184448c7f2d0446586cf0e821c743be861b08d62c7c31f84590ca21adc76c8d5108fa1a3616492d88c7f2d0446190f70e3a1c643be871f0af616142e685e90bc63abc7bb86b71aa211f41648e3288d7230c87b88cb0d9e1c6438f84071dba11642e6857a8523172452341db9c1e28f201dc0190e7a0a4401d81db142d0a4650981db832a065c73f82b51b5500ee00c81390b9628f200cc01907aa04cc0d983d50efe1ddc159841a8033006401d808303b64b7439d845308560ad420e82910e721a1c15682a30566192c7518ebf1dd23c047828233061213ec0e191ef08d5076e00c82b50e7200ec1488019010e076c39d86870c7e3bfc39d8d1b088633a231fceff0912124c7808f090acf11e42a041db8032076c15a8efe83b7006401d8291030a1cec39087390e7a32f46658b5919861c3c127863f06fe0ad434382a30566192c75f91451dd22ecc184874703861d94403880b118a17548a8859d0b820464211856680330614346803b03b61edc97080190dd201fc3dc85d5078a1ce46658c67176616741f691c28dd3125c24c8f1c803300ec34687b725c20a440c2873b0e7200645c584970d0e198432d82ab0562192c7618f271d4e3bb473291770dd12e2e0c2868d052200ec0ed807f0f7217542ce85fd0a79006601d868d0f6e4b8414881db030a1cec39c925500fe1ecc8c491910d0e0a8415582b10c9600647628eab1dde08cc066c309038500666f2846908ce3b0c06680190385254e91388e290f312442268f168fbb113477f47b7826606ca346c03b0d1a1edc6de8dc11b5e0a4439d87390d0e192c0c2877f0efa0a841588db31b720c2411981c3100e202c40792270baa4abc3ee88790926372c4a98d9b06060b843d584431631254e28487e290f31cec39c86870cb637546dc8cc90b3a1bd42fe853d1b951f766e08dc324aa37923dbc03b25c11a361558dbc83b71cec01f804d25b500ee099808d03660aac01d803f009636ba01dc08d030a) (ReplayFast.packedGroup 6 0xf8c1f58583151f2a3c2e285cb18e54a7663186d6a5371b944aa51e9a3d21fe2946d11123a2160293fc58307d6159a926c157035d481e25289f0904b03fc19c8825045947a68dc8e689f3344d44ea4e8d8b8a34c25dccf991575160e3bd8bb907d63a2c49585e311b2154c2bf860f0b061d6474651dd8aa615fa5dcc3eb1e9d15f62a9857d0739090e14e824305f10c4618a8311210115f62a98bb9125615f2578c5e30c292bbe5778af0848b1ca4390872f0e6a09125ebc7470e822f5a3a8c1fb0ea147263a491e89c3307ec70c514787aa451a8dfc04323b91ea618a87a88a2f140428b51978a0e3152509c1011425278e1f189e2a2ef025495e41cf89f2073a79ac6a91e693ede0198fb69d7b0f9475e4eb589f63ad26f2c4db1bc9383e38e91769bcf043c6f3466789ea383a192c66706493c8e0878f228c7f0f4431f51658eda49fa72fc0f12519082e2898e5e8317062c10551578ac24932454c1d5115109d63b082748dbb1aa436e4fd381223f4a86bc20f22c90156037805498033b1c600484d822a213286ac3e3240d431635491bea1571d143b34fb7804247227d8c77b1ecd07360cc81cc9c431dbc71042758e8209d22c2c75d0b09330666091568be716cc2f9475181e61d42734c2032535203e16e929c81c303844078fe881c308cc07091910f66011c3248fa9250e0acc855480f846603849278823062e092c13c880f21560adc08186f51cd21362407c64f1cca46443d9880f001219247d8480f8c9e399440792af0f4a3ec61598fa89f5f0c8c34e82d09073063c41c4d939b262e9e5d38491091a12247d84d939b263ebc24b84931f6d3ebe86a84991f5d364e6c990d692e325c486251778e4a1ccc3959176a21b10a48cb419b82c2066a6edc73b1bb5115e1f584569f931adc7574c95992a1d92376c5190dd93cae0998a549b330a34792445b8e76116a6cbc5912219364e7e490dc9b1f1acc1f1834d1e5522e619986c111723b726c5cd8b1b1e1b246c94d8b8d761b046c54d919b22366435c8d969bcf14346f35287900e489c9588164a06f0eec81b814b227947a631186c90ca545a68f484cd01da17be2f791c491bb186c76e88dd080d417620c833f06461bba660ccc10b1a45a2660ca350b2232f2523d05d1982291c2c78d18a50716040909152a4cb414c814818d1f190f761ee9080a4c71e3c1f083cf24b70bfc39482c4a4ab1b047dd4a9782922a5a62cc6ab18b1488e3a192230ded494e0248445250602a2207c253112a20ac207864286970d2c3c98f38a47b0d6420d435389ea0d4a91dc1fd044d25fe0c6897ea1f306544205051832a313a70cc19320a138263c783e121f1329e70c8e0902ee329a667c075199d2346468829e8047008c01981508c6b05340a28634a4432b04525813916d9486635d90b4a41f0f346f840c38b3a21ec3ce91890ff2118c06580c3044d0dfe28086030ac2118c1bf859c98db0fb42008c6ca3ef141c24151ef894a1c1a8f5c4fd0c06176a8eec497248249247255175832a21048ba8c4e8fb3045c3ec495f8916257a63ac4fd18e9227607480d5113917e632484f50bf1473e0f9805903e1257e4af92448fab025c3ea51c3857a3f5a785c1271e1537766ee8f248bd317a430885090b0536fe9638dbea35f048c0e5517791a20aba8b9c7911749459e2f391c4a28b0f4488a4ba58eda2e9289bc3e7236e0e5a5c3c3e1170d44b61f0921f00be496a889c3710776052c1ca4a7f86e20eec53f50d987d607c20cdc76903361ebc46650c98e8234c284ec3e704d24aa25a9c3e106e2487c1db8b53082540ee28e8610a04300d4012814e9f9f2b1409c8b7092fb25f47e785971a313fee3bc878108253f3e4be8d229cc7398c52845f3842217ca731ce63148d3f36291902e8cab117432a4fcb8f2a25ba7e4cba7092a3ee27e3c3e503913a3e358854096e73a3c5b94f598d721bda7a6c6b307253d2635b92369063046c4184dff8d5a4b3c17d86b71bfd375e39987250759288e27b820d0f3128161f28a04944303fc6eb49c7938e28841fc840114450ece0f083b29e730f9420b4f2d88524832791c31f0e020d8278ed20f004a3cca456c10111593c5e1f0925a9e0701748124ec58dce1bbc28984188bbf18142ef4ead8b1231e2755c429053d3a4e021849519153a36252878a9cdb12941434e6985b20cea324c48f1915096e11980411916096c32487ba9baf0c348d347ff89ea121c3ff4c598c560e4a303cdd71f963f347e38c59056a0aac7ac8fc91f9e066410a87b90b7e06640ff840d0c0e08b272dc1ff1cb52fb62148bec9cc31ab41814d9d8402367272dc40d0459393e0878e4e9cab14442d984829ca70c8c34e82d69b4308046d04e4f863e4992725c0f91c8f066403d468b86261a2a719c025011d383e243887e9c0f0e846bd4de78e021512122c24505ad316607d8c591eb1145e2b48468823f145c08f4de589e610842624325864a145c3754ddd853602d26ebc2b11f9904b6095812c9b4313dc7814d3b80ae113a680c1ff06161e62676c0950622469a25dc43109753276109817c991703f403e46f18646144c34e86f098d3040c18b848f000d316615a8fcc98af069c20681ff253d30e6179913e97db12844f84be187d602bc0fb4ba7974e3ecc24790d8974f121c2458fbe9733427462b85990b26)) (q (ReplayFast.packedGroup 6 0x14ca01cc0110071227e452889e91f72a742e58cb091f30a1c33448f784962542478c24b22891b463d686d10df123be2e585c5196523b6008855924be00e2474ca7104a62a8a3e9c737038300440e0458b8022098486f86370ab508e62c58cd0845f0ae47a4419b8f0226c20aec6ad0f0504b6008814d237501d64f7876280cb04840be401d825a05f2008c01100ca0074931801d00ca0f5c60e8bdb11e10046032801d07ae0044342801c802301d460e801117b623b2072c48b2129038e3118eb680eb019400e878f07c2455200ec01d056223ba039c7950c2d01c62c8819a80df0f34015c3e1057d007600e802b1ce61a0c49c8065004f1e5479c401d845e00ac28e806500ea01c40378027003a01cc484892501c6053c47d8e8102720efc0088f210fa6250c0ae86831ba22804507882f0f5a1bdc3278f6b203e06447fa40e380ca0f540718f2080e708bc032807300de08e412588e91c4e0adc73983bf01ca23f4037824b00e60adc03283bf120a1d94462882b0fd224d2474c06500e20f549264239845e0074013815700561474032807500e601c403782391ce60f5415580110d0619dc7138f63200a400c804900b1fde03ec1848191000e23e491188f684730074013815700e201bc9268238845f01941f083cb045e22663ca841a84733a04474422f8056275c0378065079601cc15b824b04de08e433b822f12221d8c4628895113124464dd80650796165c4788911245522664e08bdf139108e603283e10e7a08e444c422f8e7e39dc072c7470e8619dc49f402b9ce601d403780e5096600ac00e845481cb19f473940e381ca038c039807100de0adc341867d0cee092c50789f7140224744a18a110dde08ba48ec06500e601c4792422f8d8247944c142298f2a0f9420d40bf845e02fc114491180e201bc7e447d380e63aa480746d78f22376a347c6b920a918868c887b32469119627a846287b3028c241815f8b4206fa069c5e31c29019600880e501a6262c65583d902be26540ae854100c9057e4c5867702bd0f664cc867713fd057633a867713350196008898b02ba01940af846507b219dc4ce44658cee26321ecc07500e2323c36b85cd1819057e4b68a0307e625620aec66d0cfa2652032c96d0022276c232807500de12cc21e86770e8a1d9446587ad118a22544c583d9002201d4039807100de23dc4e589f3123a164432086f90dee188430f810300ca3ee47ca8f7b09ea057c3e9406580ea01c40328041191630ec3d9815d23121e9481e446588ca23bc3a28765119e1dac158898b07b201d403786b70d1e12cc21e867711ee16444e890dd0d6e25b43b288c5106e22544c5801100e601c403780650cee272c4f98911123a27ec32086ad0c321c4c310861f08fa256491882b907be3e54815883f0236010461d468f8ec232ac008807500e61a1c4cb8631133a19a43ad8949080224ca232c8ef0e8a1d9446288950562262c1ec801100ea01cc03789871fc6264c2c8895119521a3c35e90dd083e119491892af1f2a427c3de8e928d1f1d9446587ad0d1e1bda4c3c07500de12cc21e8ca90cee27ca347c765118a229400889930c3a32a434789869957262c00886710d0626524c5c98b13ae1a14739498b931600444b689db92920fcc4ce498b8cfa262c4e049d192da01c403783331ee206da4c5c9db1eba231444a861b0c7a19044e886831315276e379863d0ec2192c3438f5d118a225430d8641087a232c3d6807500de12cc28e8fb513b524e607280d30a850f6647783c507b1247e3a186b91929247665589f291fb23f42e5891c87b323bc1e8891f11de0f644eb491f9272247c3a38765118a20ac03887e902664822477ce97183a23c2474c8ef0b9623a249ac5cb12693f260a481a8907f03e407d883e9e5308041134c1d80e201bc0d84bdb830a01c40378027003a055474049a18c3611743208bdb080d262e4d0898a981b01d40398fc91e51110614b844086470cfc20c8323252d301660e8c050a4a303260ec5210a4e3072975c5c718094ba635c92818d1e1bda870d0e1162d47d668b8c86a3a316bc28891d09b3b18146ce44698a0611a28e0c75d0b021b5c39687351cc5437686e86f521652f5e3a28bd6815713cc26f852b250202aa7f2c0950122025c7f24e638e9647024bec97d1cc54786036850323e9156e3b787370ab3156c2ac8038886f10dc8f052e78b9633d2972c3cd01694a7627c86f50a614a6e315929b20b9328644a88a51c3a1384225430f8e86328211bc237061e0b0a8f8c8a923e24b1a916c6ad0c720b2c23e4df387ce37ca289c513245905ae10483a102d61ea272ec09d1cb91f7e04987de9b3b13cc0808d9d0fd93f5e06a80e90a891a3e26d868e914f450c4538fd6a2434a7489052cb80de014c96552e3811a1a1a34bc7310d2e0fba96ec5cb19f14b562e58ce8a5a328745e08591179d4b3e2ad8150a58f00fc07c819300f1364604a8307234d28ee08785448b17157c51c8cd50b1628ea070d0d320f2433486380e12119362e6c58d90a57b0ee45fa4cd19472296466885951ac145261088511229200d49a852b1849628328fcc2cb0c7247e2952c087056d303e4db8c0e9d1b171c5584c739d1a2b222c1c58318e63e0a93fca53159204e45ba4c73a4fe0fcc639529f806a00940ab524d803a009c037924c98e7) (q (ReplayFast.packedGroup 6 0x5b633b89ed03ea05b4172806f07c20f447a781491fe50b961728bd30b1a23de5ca8bc085cb2f5c8cd81df0ec6231444a806f1a263d3c6aa88f72289077e2c68d2482db07d433b89f713da287c0ef816d07c20f2c3ca8fcb05ca4024540416d943e05b453e8a1f02da256a0efca1f23360f2c6aa8bd107c22f5c3b188c5106e1e7c4ac81de85cb487488541df8f2a2cbc628836d057a0f7c7e5841315b60ca40ef82e4943f16342cc8a5b144e100450f49f783ea19dc51c8bd70ec6231445289f717a6102c54f8bcb178e442c90c90b905b62baa54fd009153e3d724fbd19b07c20f2c6898d5517a225665eb90b91a4a294c1258d9724e60cc20fac1f513ee25625e9cbd5179605b689d88c5114a1d0435d910b15de28cc85a833521720ccc15e816c93ef01bc4fb8bc3972a2e241f98ba09757317c6414b9587f246724fbcc3117a20fb40378c8892b307d433b89ed12b22e541f083cb175644ec7e588c5112a22945e18a8115d62f1c4fb895097871e542058bc3153e40225e1d26b0d7635025d5cbd10e8e1d8c4628837114a351c6aa8c3116460db415e869307be12d42d588d91a612e568cd8bd513ae29f65d58b9493af403c575495b8802256a4acc59904472874512840114a507d63ac86770ec2088c7a783e917a605248a2873306ea07d413688fd08ee07dc8d28c1b0881088e3ac8f4f04460f2c6f1812d006e11dc4ac42239e9e0fa433b876117321cf43cb8c7b0445174e1368061066117065e185c514f9088e7cd85d30e8e1d8c46288cf106e22943b585c11a0a275c5f98a25044630922e0cc7f07da1702623c4771ee1170662385c11879317e1fc8c5e97ab46641fc8bd4a01f2e847e08bd098f71dbc85649d786da0fb415e83df13ae31ea805c3ed15e92a7e3a3876311961eb446288a52172187435d910b256a100454f5009880230aa802c6bb20a9400e5df8f431feb0fe45644fefa3da048c6e64d0b97962cec57583671711189e7ce8d0a8b7304d418ac83302c20e9411983150386201c26986270a9a16e24accf71079644c4542826d12b1071606a81c49a6f40cc69b4fe3947a16446744d0d9ab210046164b918bc634325c3c3f91ab1052e136814b170d2abe55785cb17212f565ea8c889fab154c2f184749f9345c46904597978a165c50e4bb99772172c2e28cea95872b0c2e58cf297170f8c1a68a10960f16b48f84a5794ae2c1a569c74315a528165c58a488d5f1abc39d8a049f73411c5b44f95a1d62f12096cd0704da09840964d0d8bde154c8c38d0c92b325649414f718e6a0dd48a94d0787d22324198814d121104b61f4812d12120cf21a5c0d501b20d2a564d2dd15912f562008bf2932b0dcc4ca4bbf976e172c53e4ad38e8a1d1c5ea4ab3977e2acc2e18ad2977f172c2e28d06970309bc8a24b49969210045c04a83977e172c5414ac5a5ce2b127b5c3cb1f953d8e2c692d515713d7e2c68d1a9ebb10046134f49824232727a0c3eb08b52c9626c81f68ba7174c59245578aae398a79ccddd03513cce15c8d8e9e431e548824f0b8ab20e72781c26f25510d7646c8f2f06b934d69698d349d6f09c413180389d5b17349444d398b2634e2754c5c50b96340a74bcb571d27172c5384e8d825a4af2740c73b0eda18ac8d548bba15e22ea73bc1710755173e2e790d0828305048d84d3d9a7a16246924e739d5a31f2731c75d23fd33be6778d349cbb3ea480c819320cd393e2398d269c4f18b48904e15a27246325dacbb51a35376e7af8abe9ba334742c88a4a958326145604d3380c21152677c5c91d19334601091a4838b0f940e28cb7a39e32d68d28dcc8bdf154c2f74247848e0e42657d0fb082132ae02e81f6994f43bc6994ca388523eaa647c147035129168bd8a4498db285c2c88b66983b34942c88a52981f34e42e38cf4981b14cc30b4c0b8bca03b21aec5e306b92fbe1df8acf86b202d2557cacf0b862aba5edc6170c26179c2994bb58b2229221bcc37923f9132e2f2839d15ee132c2668f32973b33bc69948bb824222ea5adc12107610eee136911284cb0f9c1b8919f0776099417f4ad792b22b5a551c55512912a8665b85cb15492a7e48b86f695370f547e54a1187aa22620c3c1871fa9283e2f191dc94070d6c0134a01899e0cfa4ffc2b90d620fac7a049fb8c26178c7c249f7a2160b6c90c49f3869a49d467049ef879637ca4f6cc07199a10045d946d18d761b42372c76516821d1c5da46e38dc61b9407649d1936e2e744db8c6d17dd26de60783ed136e2ed247cc8f912a923be47789d093b70af485a49d78b561a4a4e8ca9f0b862a6a4e4c6190ab5270615e8692937726ec2e585c9196926ee55085c7153526c61a0834f01d904c60988af6933b235c6e6499ba5d6302a4cccb5b0b8e2d5a4cbc33319292656011839693270d641ff4011802239724c6c0112381156e008855a8ab300442ac498b8022398a4c3c01122d1260e0089036868b00441a2496d802244da4acc0111e15252600890e28c6b004431a49438022329a1a5c011069524fe00891bc9273004478149358022495a499c0111c9d249600889ec87ff00441ff434380220d0a48ec011195d2446008902484cf00441334909802246da482c011194523f600890de8893004422444c78022131a1abc01106ad0996008826481db004407645338022) (ReplayFast.packedGroup 6 0x470c5f9436b8dce434a1b1c3ed07f2314218ac2bd114d067e1ed8683033d09f6633914f18dd09ee3948f7108de242210dcf570433013c4f2861d0e8e0d943f4824f141649dc21181190a36135c40c85b70b4e446c34983ed06264a420cfc3510d620be2038c071179601c45d541818d922f42038cbd500e20604336867917662f045e48ff11799067659d8bc725862baa0c0c07117aa1da4462889517662f1c09fd14f176d01c60388bc10e8a01c43418bcd027e19f45e3413f8ed22314452859b176e138488d813b8d762f42038c0711486060487888c5112a229446587ad00e204ec0b686831a423474311868f061e247c58982b906520dac67486b325d2387468d413b80e243c4462882b16ce3d543f4813b026a04fc33e8d1a827f26cc4d787470c3a166c1278a0b0846006c67485c30aa101c60c090f111961eb446288a5112a067c0b680710d06292c52786230d1e0c3c48f8a1505720ca41b58a3d0d664ba470e8a4880e306040cf816d090a1a0c33e90f111961eb41f6819d027e01c20cec3e715ea30b43478c2880e30fb4614874702c243c4461882d0ada15bc28088cd0f5e232c367827d00e223d44e98d4306c642e42cd824b009e0e5c099819c827f0df487888c310661d1c38a854f24ee04fc4e58d3f21720c542cd413f8e8e058487888c310661c541d2854d0a9e23343d7807104f604fc4e98d43043642e4020883f144904fe0388d430e8e058487888c310661c541d2827b11961b3c36583f524ee15342a788cd0f5e231445290b90b362794027819d09ae02dc09f419f8cee060487888cb0d9e2314452882b0e8e1214341819f1496293c50b862304fa1ae4225891f1eaa1fa450586530ca20cdc119804b0a9e0fdc3ea419fa1e21d1c5c38071139616445b6407182c243c41f688cd0f5e232c3d686cf0e8e188c13e86cb0d1e0c3c35c891f1eb2194c19b806b04f61fac9488219102a01c40cf9247007e322a0c0cba10ec206043b3816d07b628bc1ca8c788ecf31e45d187630302232c367876714fb320464280e318cd1d9e33c8c7f1902319c30e87670d9232221caca8124f6365a0c0cba10cee06043418c8118f2188c33e8ba30ec6232c3d686cf118a22545178395056a321435c8f590ca2147422c8a7d09650e566cb8a8102fe49cc09582ad072906063418c790ec20f6c5178d971502060425882a3055a12a407380e90dd60382540cd9724e6397253ec43d1c3a31fa26ec6b90896137437b42218442172c2e28cfa84434adc565419d82c201c40ce821904424942365c6230d961184328427d8c461b3413e4591918a20ac4618f550b221fa217cc2fb06060a0c93a421b84360e840cf42798c460c3c35c891f0572194c19482f904f249d2169c0f105a518a63148e2694a7040c94e480f81e2203a2efc4f70bbd066e3ba819a8c6b040431a45b9820216e21a9c0f906a5278e3c789e2948b00d47db416380d6058a512c06718751f5603687d4943f0dc45c942d380920b4a4fbc20724d9213601f884c930f154c4c345f9891e17e24afc04312bd1f6610091ea832f065c3ec49c7877e3772456c5531b7d220607f8d008e9f080445645df8402177a396c0ff18ad066e3bd819a8c8337446a6431781f6471a003c317000d18d627a88808b73080495f45938d5a460a1a0c3411641038e3a780e284cf099c6834591809620cc1b292770b7110fe21f861f0c810e1e29190ec85330a647d443419612164c58b42e5957a162455c426980c2223212cd27302fe0dd4542424384d2090c44641c3945e16646334189944a1644610416d82da062431f81c317163d3a0e1c16d213a062431f9002831305b484e867713da062413483cb13de0d341218df90cee0f9c336844d03862232121c05900a6090c15b424586060c041a082d6831309640b681891776427439487352006289c623812c83872eec39987351be619dc134812d029a09140e142598ec219dc660816d0cda11340c48bbb0e661cd46f98671213a27b41349003144e04b40a6824503860d041598a7d1ad23b3a122c6770ce2090c33082a30876076c6c941c3977609a415b8e57011e37d406b8244831305b43368671213a19dc13482b50542070c3ac876113da400c0c48b990b3225b45224189a0061d644f683e70e7a1da44628895114a06241cb814d028a0b947c18f851136271c31a825915ae092415c838715de110c90c8cf2870f2bbc1fc89f684b31cb478c80288313400c226875913da1cd43998375070e289c12c85ef12da05ec7ca90db031210044a48aee92db23647978b9084b31d641f38f1903ee02c44b684772135070e15082b1056a05b4336909d0cee09a432582d907ce27b43b08cc1089a0df43b488c5112a09641cb92730386294c85890971c3a0e8450f8bbc938f0fe45e6425986fa0dd41c3817f0312294c0e1d027205a40ac7bd830b0466070c12c4189a03a40e47d98189138d29f639987290e6a10ec77186688b772d0436888ca838716ec0e14a5b888628f2529d0b1088631bc60883ed176d05b6336816c944f480444d442f885e48320b6c67102d9287e22189f79c3a2f2a4a4c443182105b64a4816c92b72e5c1f98bea82db05b46868bcc862b013c18a49598b32293a0b6c16d12931d6c1b8828d07720eb20efc1df19990b963b78dc90aa625220fac59914a5)))) (q (q (ReplayFast.packedGroup 6 0xf843c782c524b61ca43a9833d0dce0a6466d90d28aa7355c52383e10f1e0b1492d87290ea60cf4373829921a6154666e8ce68a9f01bc7048ab48a9b148468a44d7892e12448619123219511d629e90cc88b7259c2438fa085ff0bfc19e805f22390dae6c5836a88a73ea424590c684d309a4198424387c20d3412189ee88972784671429980be054401a82af218e19ec15684530531108e1e783e1243e3c5c1b88757143e048488143f78eba05d450743f19a7233221e8ccdf0b3223ba1b2c76f08b50d8e7ba8764835723bc0d583d106ca0fc41b18f650b8a2ada1f8ccfb0b8a2ab21e8c5c30b962b545658f6515a10d967548ab086c734246598f651a050c867b98a6a85f3188c3648f770ac21942128c67724f1088611085cb14d9088653485c5161906ae3a290c90b8a4ada09dc7430e82353a038cf511d5a3dda00dc07100362f2a038c01b00e20d9409d8f890bc623640d58611096a2f4428e8bcd0d763b843118a568357178c46c8553064101c633c80708277006c5df80710cf2006c1b28071174206ac5e08bcd15d61d14199813b192906ae7c4876f0e7626a45eb8bd10eca232c46187ad21ee2f3408cc6bb04423f0a038c07100360d9408c825103562a0c2e088d9096a2d0446288a51ea205b45e441ab8c7e06aa128c01b177e006c5e382f90233046400d8bc6823301c400d8365023218740c28bbf03a62f443a08b4122022314465882b106e22947c485a104a2160c2f188d90aa6184c25a8f2f0ef21e447a88efd0da22f8a08cc01b176e2f043a28ca908862ecc08c8bd085f301c41b1861d11e24402128caeb17422cec5c48d0b04a21c6c08b813d07e20be21d1c24b0e1d0d9600d8f9486c705b4569401b86c60fb400d8c2a86c7006c6414301813a026418041ab82920fa40fb81f109b206ac86b88d90bc63c74308401b8476006a0d4c3f91f05006e0d4801b1f0a236479785e30aa63bf425a874706ca1d9446288a5190a112c1b18ca486cb1e444fd4363918643dc46587ad0d7608843a643219e5e3bf218ac44318cd08862e6903b0ded06a613c83f921b50676477858d0441006e00d8ff50339006e00d83e900e205240f88bff03ee0c5426c83d103510c56038863f003506de5ac858d16cd006e00d83a28303301c2c68c208037400c18a81d30e8e06743b288c510561fa409981b7003601c40c283630bfa0c841b28397030245721cbcd210b1a33221b2d0d917fe48221b1c7610cfa3b520dbd003033a0d8c1fb80710036067433c839683031d1c3b288c310660d9493b88cf0ed6232c3d688c50f3e27ac0db905521da040435f86bd03010e5e3a38765118a20ac3f481330642232c3d6866d072d0fde7a78315003606741fb8c0f084619b469a43f79f720fac00d86b3062a109c125866d181e34d41fb8f3f114d108e3a3876511961eb4347900a87ef34d448f8c0e862b19e400d41378b8e304200dc19d00e204dc00d836284372d9c2c48b6880371d1c3b288c51056061400d87e9194e04cc10c83211bb508667af8cc2826f0674038831514e606146ed87470eca231441587e9084e012c461883306ca49dc452861d0b36279410d8dfb049e282c2e581370b8a08642a683ed09aa0fd440a8865252242d485e8692862b0c541d1c19d06c70fe45ba431580e206740c281d304360d8c0ce421b8e8e42e42cd804f0eca231445289e50c3a230c419882b06ca1fa41278a0b24ee086c2a6854f103d09f606880dd06c106767a1827900e209f45c08c790e8e067433c8d170ec6232c367866d14f906763a38321033a2d4213ec07104f21d1c18a83211a2e35fc13e8c7e86430c845ff81f103de1dec3098617042636b40108182862b1d1c09981491de22d4217cc8530fad09e68ed8c7c80e301c45e58071175506760998ef080e3067450e819d00e21d842cc82f925a22e842cb8bb30b82178c2a98bd108ea09e45e442f980e206743b08ba125a2165c5e8827917921d644b68f8884f32d0446190f7118a22947a88f77096a168c46c83a282332d045e387411952232c3d68bb70d06139c80d8bcc80371d1c3b288c510561fa4213804b118620cc1b29277114a18744f28ca9049e04648a881370b96171421184d7003616dc32e858d0889067611d919d191104660258765118a229430e89e51952093c8a881190846206c627418187ee20d209fc66d04d61acc33e82f880e32f545e58bd5177e2f54038816d027e060488b88c5119622943d6827912b6067451991c3066615b213ccae9175a2ea418a8b82830304fc038816d17aa0b6488b88cb0f5a230c87b8181033f2e241f98bd0830324bc4988bad0a362ec209fc67917aa01c42a8813f02da2bac5e48bc717121da415e88c5114a060485a413f8f221cf44d483510d621dbc5d7407197aa01c409f89d7179906765739005173504fe33c8bd5033a01c63b083db17aa01c42c1876911961b3c0cf813f04d61acc336867d05f20ca45e68fdf04f215b68858be4827f01c45ea819f0ec20f6c5e38769118a22545e6856d027e27b22b6cbd10d7619dc1b5455197aa3e520cfc769118a22542c187610cf2067c1258951178d146e35d910b1f86269437b446f883e17e21f3ce1502a1067e338819e874b3f3c527439787da0e941fc8396874b0fe463043979a9e333435c8deb19f10e5657f8c851902) (q (ReplayFast.packedGroup 6 0xaf44b1438da1ce116a1bacc590d56244419143739b2623ea071c3991c9a1e2c075824680df1aa4862833e805700ac037802b01c60f2c54b8f4e86630b3c2cb4085899e16a2015c085079600aa16ac2a701690a3e15684b285031edc4c5427b852e0eb2133c6370b2a44943774085810a153a12cca051ed24b5a0a4c4cd0bd9021615380e30d06038c1e58df10e521a140a4897d1bc61cf41f083310e5e1ccc1b982592596021404587350cee0a8c4f38941095210ec7be84cf0dce038212cc0e30d060f2c05a80e307961a1490f8de3068e0d641a68f4f1a0e052412c897d04ce11b40768b73038a17c42e7426781c63d3c1e58df10292487c1f083311bc60dd41b98d07029a1a144be8347069a19dc14783590e661cd413d86e704ce10ec25580e084cf10ac133427b859e1ccc39a826712220e345f391e684cf1ccc39a84b30876227449f41498796487c1f080e3066237c46f18f4f029a09ea071c14901c60f841e582b3113105261e58f4f01c60f8413381490c7e2c92133cde3025a009416a80e38796112c7e582670796487c07182a70ee2104a071cee704ce498413380e307960dc4896921f0e7a0a043ae887301a2037c2a28031202a364c3ae829710260ec2140c267225a0dc4071844b07963c5c0a2921f05021542133c3cb016a11dc5808de308960f2c23b82670c5a0f840718149054e452c3948f71079e15b41c945518e7a1a1c551812c88ef11dc2a7c3cb016911de153835b0796112c46483e101c6378c88a8d070662051470487290e6a11dc8a94521806a155a23bc4770d0d112e1e5802b1e9d0e7e441839e88270f8420943cf8ba6333a1c5c38b1fd90f362858540873f1db43188ed1154600e212dce4920b9038e07183cb04b60f8419882a501690bd60d68e5681c70f2c12d80e30292053416acacf011d096e704825a85030a9c1e7425da08231747bd425b81c60e7c1e58fcb02960f8412d85d3089614f42268647226a113c90f817f08520a0480a81d30816162412e8fbf208201044bf90708503096c071839f243e44d40bf8b7284e73e7c85b848f2165096e14080e30796378c133862d04b61de4137839284b70a0407183cb04e6378c1338025006e0f340398ed50c7a0f84290826f18b22e3420982d505ea0a747d490cd20f242947f4908d05be096a290c3cb079a01cc2c343cd81c63dac225853c873f0524811428188960a041cf8687079608e43ca858713d90e7e3ca853c8503038c7b5844b0a7a0f8439e83cd19820a043c18687079608e48aa844b0d0e0f2c0718de3025a18cc01b89ed1b260a1c32d8661056e0d348ea839e88b7339465c852519a9112e1f087930796038c1e68fcb148e0a0449e870508350e7e1c686b4871712642478fea8487090c1cf425d84ba29842918a3e835706ac3b1433d8b323e3211cc28d0a9d052e0a5823884d3116c225425d8a42149c520414b94720972071c0e307960f84159859a81c7038c1f0873d0b6e15440a583cb01c60f8419e838b04d2164462c8686871709bc226838b11f5169e846819120510e2e07183cb0aa20cf42d3838b1b25169e1438d6d1c1e3fec19f438b87960cf46f082238716088a1dbc6ad19c10cf60a580e30c621db41db866d089a27b419e80e30aa20f2c6c982870cb63fec4aa433d8296038c318876d076e0f84336867519820f2c29e833d089a1504284822313d915461e5814b01c60f841ad834d054e487c4ca82691be20cc462c87290e66475444680250b4e154493186868aa3378c1ad89ed1b260a7494585508b4f0a1c7d5838c82970f2c1f08a2925ca038c0a585a7241e1ccc1ba8373069a47542e0844d243e17144f6868700de14f46c982870cb60e322e2c5a724c5170662c891110cd16de3c98ba48b4f0f2c1f082a70b3722647a7439fa18e0e7c7d44599a10e123c84545979d8a11f22cac47d0722027c0e043cf87c20f3c2c8c78f083516267c5907f091e41f2071cee701c50f361e683e10829161e76a8ece8aa703cc8c04487a0ea3f8416f90808847456c6a940e581ca121a071c0e315850ede1db842282db00d4012815081c7038c2a983e102da0f2c1378b01111a01845c6856d8ef210520d5c8cb0d9e06aa2a9c55307c20acc5088f4e8aa7154c03783cd07c237c439a88b103623b245ff82131c9d154e13780e302db1d840b686868aa324cc42186688a9f0dc43ad83ac88470f8439e8422890f121c7c944d78d462542243cf8f090e3e42072c0e5092a123c84940e581ca426222dccdb0aa1114e2858612867b1e5491e429992e2116c7698fa684bb09742ca858714b10976531858f1ac1090e1218fa7091a3e8a121c49104b9033611992870199038e1f0854f05321e540718cc1077a498c1e78259058a1ca43a9917d067a1b9c02f8151006a0abc156824319ba40d48658fad0aca064451b42439db2135c7d640e387960a64071879504860daa211cf17143e1d6c8c6424384861d6c5a9424384b240c45288d2302c22f3a111c4532181038e33a80e30ada0f3c21182590dce336c81a8a351766058465e40e38ada0f3c121867508460964111855301c62f042c1cd250adf100461040e382c2038a2a9c6e70aa63ae481a40e397922e2457580e3113e470a2b6c4231a42356452783cf04b22f340b086750aa71b9c76c903485330f2c2a98ab5148e) (ReplayFast.packedGroup 6 0x100c22a893500dd05be14b802281cf1544319802304da0374354829701ce165423e872506f1039e06e8551004609b43198683052e385c015809d19a6039c07583ab02de02142fd82811a2e077c1f985668503472c564411f959244ec462889508762aba011c551023e1d7414092a906e218cc4648a8901ba008c0b6828f025a0b9419386fd0dbe05b45828c5b0d0639f40b68d3305250c9e354839123ee0c9a172cb0512563a2c7a74293853223ba08fc2810aa24aa41b8863311922a2406e86a9004605b41478d330526008402982e5023e1bf423e839123ee1cc48fd892b193a11ca172c6a9075a0adc39286ff08f9047e3548327023e1a0c1b942938c661544544837111920a04011828f02da4aa406e86a905260b948fb86fd07210b963bd82e4864f1dec14e870a852715443198a8906e223241408151255617340908023051e0374354876123f611f435b868319820a4a140c55114fe18cc39e80dd0aa20dc454488c925520eec0a182810ef61aa41938037051218e41a291f70dfa0cfa1a2c6a908b60cfc20886df0689116e9378410864f18cc06e855106e22a2446492a90776050c3bd86a9051e0c9c2ca44118c1e3d3a1a2ce770bf50c9e37e82e58c2e3d3a149c7b115910a3e23d91d50afa0eaa140c2590382190c39392c9099e133401c82890756316c0b88345056d096631f88608493165404e81c1140200e20d7d2a501d9053606d87b702fa47ea06ec55106e218cc36480dc825b0dc41d640dd8aa200ac319814d025a104c06e8371035e2324125825906ba08866948f691a5506be06e802b0aa205340968413035e092c12c835d04cd06be01585510c66053409684130eba03741b8873d15124aa4011816d0ef61dd431d87371c42349c3098573160904b601585511c2e099c2a88e170c6606bc096802d013e16a414b90e4825b03740d7906d04c2092c2a88a7f1c2e00ac1dd86e7029a18cc39e855904421ad409685a9096a24d4797828104920a5c153877b064e2f6a140d15b03be086476c84d684931dbc046828f221e11cc49581b08443050c0b781ac835f154453f80dd0776385c0158761029a0dc43198a892552050c3bd81af0442026c04f89df120e25844e684110b9a185c28e8e990b9626aa0d7c289035e47646eb8248844315642d484b51e862b245618ac1158a3d4445283f3116a1a6a096cd3d194e39cc17290f321c20ccc933898481bb1db40a6855106e218cc015873d01ba104c110826104da0a0431b8293025a0a54149c22104da1544015814d01ba104c3ae845b257a0514149445b8e7a00ac2a8814d01ba104c1b8876d0442098413682810c6e1cc412582590bc6116c9008942844300ac2a883710c664aa4464877b0b8a349c30985cd151e08845598c7311722b022e2c55125521dec3198371119200ac0a680dd08263d9c7a744138ec23074166c18907e645ba06ec0dd0aa2385c14ac02b04cf159c54783f318e506be97182b681bb15441dd8633059a09840d7838f0286099c04d809d013e037406f87b70d2e222c2ca42678776385c2098982835f0eec70b913d0f0206bc13387b7010b09842ac808511f906be0b781af052a0eaa166c5510056385c1dd83710c661d8439e8a892552050c3c082670f6e190c39385a9099e00e41448249059a3d3c343808d0b8a44ba321c55b0c330a241d6412d913604b22becc5b056d15ae79b92c8829b15441b886330d92053221dcbdf1a5505362a883710c661944464824b0da200ac2a88651257a0dc431988c904c2053421d856b0afa44ec8a18d828afb231446588c3114a1eb487b857d0c32326c5fc8b03192e470c64c46198c320fcc62646198c3227d46c280718ab201c230cc3f30d82415457c457d9b0636246288b2f2386361a2b5c6510aa20dc431988c904c24af40a681451c2e00ac1498727240223b42e68d4711b6351c3b0857d18010a4e1b8873d0b16036c6e4817d052510ee015824b08761c143b190b9118a22545ef8d8d18a60fcc64f443b84c2092c95e814d028a0dc439e843b0e7e09d46e4858a88774af40a6814506e200ac39e8763118a230c44a882d0c8619145ef86190e2210f43db8e211d1a23b42ac84cf0b9a10ec22c856b1aca31e41f98c368e1b1bbc382c70d0ea91bbe3b190b9118a22545ef8d488da334ac87f8d288d971d8c46288952172190c5ef89fd139119462a883710c661944364c75b051a0eb235fc51920b91a8e3a190b88d372bd45f98c3118521b0482a46518056194234acd5907e630b21cac39519051a3e23b905515ea19761f98b228ca31da446587ad15923d0c5628ac10d820fcc82a8af48c7f1cc49004633877215422fcca870b9630422c8c5910ebd17c68b380ec8bdb16a45dc45d39f92355a2e7c78b100a0cfa1c5c38b1ec1038e3c580e3006e01ba2e2c77b14c9099e31c82668b6f19ec226459ba3663b222ccc5190c29165e1e6861284cf0704133809d0b2916462f188ec8b0f26fc30b447788ee3b6476d457d9a7e351c3608d428adb09bc62c455781ae036437742678dce070434d869501ba099a037c63700dd1546015844a8a9f23dc4da4545855a364a259c025006e027c71e855b246511de6ac8eb91aa911b6267843a879f0f3c6a2445b8bc615f2225cbc32335104e01a803107c3133c2ac85a8879f110c67b43cb9232))) (q (ReplayFast.packedGroup 6 0x266c13785c7180a3ed460c426f982e3f34624425b8d5619b433e83e50c56316480b833101ae03ac94d88d3085648340fb416f84f61cec33c816f0d66096c00d8e1f1d7a126c039872b0a1631547a6425b82de1acc39d876d1c3e112a0e0c37b0eda0ee40a38591085d05be13d81c10cf205bc3a3801b00e6147469689f90652009a0e0c6ab0c5631640b786790cfa09ba0b7c16f0cf209ec12d801b07ca1e5424d85e31536458c0e08fc884b71dbc13d873b0d563c8433c87470eca2314415839103531d1c3b288cb0f5a008c33e8b4906e610045aa8ae516ca0e1c5af416f8e7606a4359816f04b6006c23f80291c3d096e0b781a90d661cec13d86790eda31643158f210cfa0ebc336825b01d23ac409990d9226a235a0b7c1a904f60fac359873b02de006c2c983af059231641b2887d04721d1c3b188c51056008c3b087e9026619b41dcc76f07d62f8486c81f7130e071c1d8c0b10ebe4a1401c43af80460dcc1f6840116a90d164f4832785b638a20d4c27b0352006c3ca8679064e34b41a2839588023e0a1a2c3e51f0649646154327804619e43a38763035209ec00d83e50f2a23141a28327038a2a4c41587e9026647b40138329020e38a428e8af70bca0ffa1a2cb49106e20ac3f4813303e206d4616840113d2365415e8b36864f0c9c5b741a98d5609ec39d876d1e420d140d48f84868b09ec33c87470ec62314415834507231fa4099838f8d563164315867d0cda405c19880d701d64a6c46991df03de16cc309437988020fb4656437396960fe45a2434580462d1c2008b7486871acc3178925016243520a4c5ef1d7a0fac0a4898706860b2417d432796e249645ba42ffa4b22d7a172ccf908023042160ca6f0b962c3a13dcf4f04f6400c359873b07c605bc5dc427b8cf209ea14ac057095a113a13dcf4f158a09ec8018ac915861aec5a08eaf119617343d68f068527008c539428f85b62c3a13dc27b1e9d05ce0b992248503335c2918d1084f70a0433e86790d563164801873b0f2a44d413d816f1d162bc49458fc685033d3c80187950cda1d843af867d0cf21aac62c862b0eda008c39d9017226a09ec198837b01ae03ac39b8541253616bc30a427b8cf21aac315867d18b209be80b866d01cd09b6185840d1049099e89a901707c2113a130d0c70a9e274422e8a5684b317a412d42398596164a11bc0af01621b8c124422192b233220fac76911961eb446288a5072a1a3c34a41c1a4b230720d5c791257106760fa8ccc82df1e5495c414d8eda1f4a0a2c9250ab5050e25f9215046d04b61608eeb0afd047e31888f88177171c585402b9572152c55d40238c66008c11c8550804702ec1f486330aa20dc4954811f0056008c6438c2f07e6356a05dc6330aa202ec3ab867b052a1dbc1b8873d025a050c0a2826104da0f9c1e4811d0ab215ac2ad41438aa21d5c1b88a89052e43941d892a7125610e2096c6330aa202ec3ab829506e21cf4096816f04da0e3c0a683c9028604742c5416f8aa24aa43bd83bc829b1d5c1b882ff220505162a892a90ef60ef405d412d8c661544544802306e23d1c08fc75704f5039e19880eb04b50376144828b066102ee7a38023804642742a84023804609bc2a883b901ba3c0c3c080bb07261c941b888c9177210e449583ae8177008c137855107722a24781877506e2232439e80bb028619f403088c1202e1c9c48885ec8177008c137855107722a241b880ba81bb008c2a8826f07722a242b680610cfa0dc446480dd0286405c14785c081bb0dc413783b9151215b405dc67d1192486a042c0410c9101d683990a31f8a410c36a90ba80e341c4837905920be31a47c3406f8df201d41708af280470374338873d0aa20dc4011806f049609841368071010a385c05d80e7044102ee05d92d7140a3df45ef8e21123a224c86d8d37086a3bcc87b85cd0f1102ee3ae80bb01ce1c3469440e79c423cdc46c40bb9efa2e7486d87410d9502162a88071004601bc12580dd14fe3d3c1ae868307a22b0c6ed86a3158101c6037826d04c2092c01185510056021470b841304ea1bbc69482750ec6231446188a521ee1bbc69f8d47138a01c46a0408584ea008c037824b0ec202ec0428cc1158642e46ed40bb804601bc06e86330e7a1a0c1568f4f0f22039c3b781b3071e1c0c3078bfd089a01bc2a288fa80df15443198a8906e22324011802b0e7a01bc3ae812d0512099c7108f37115901be06e8683089a008c2a8863315120dc446487611e9e039c05d816d19820abc47d806f096a4b2439392cf025a007c029828b1b2614ec29a80ed0bce32ba073c19d04ea06ac56140bb8c6615441b888c901ba1a0c05d8f6311f502ee2a886331512050c1dd83711192008c39e806f096a16a439387311bbe190a037cac315823a8456440238c6615440b7806f0045021634180dc80df0dc43ae83ac8047039c31980dd0aa2008c0b7826104da01bc04286830d52038c1c7876d0e7a02ec54c8145029a070447e82811ef902ee1b882ff0755021606e802302de039c12585510c661d845fa82a70d06330408f80dd04b20ab43b080dd04c218cc5fa8683198209b4037802b010a02ec1d58a5d125622ec54a84c1062a2a32073c55114fe039a140c55908d9039e2a88e17004609b413080dd0d52039c037868301c60ab437e837280df) (q (ReplayFast.packedGroup 6 0x6de35581b684431db41914205820236820facde911d9070624291f4836f03ac94d41a99d4a29ca0c0ca93099617c20a3c6bb250105069618b22827f110c666413b8d42118a088c30d2265034e29c8089022102ae1f292b8810719b4025406f92223c2a025c67d01a61d8402581c10cf21e5c05587610096034c0e086790f2e04ec62c90170d5618ac2e787610096034c0418b990ed2232c3d686790a7a0cc406b8c0f1a6a436c80a894111a61d0c3608589071609e41f9806e81071d8402580d3038219e40418797015702ac09dc3eb06ca3df2055c1f50ec20d041f88ff708ee04ec4cb40838ec2070433c876d01a6012c3cb8f41027e19e462c862b0d56020a025c67d009501d607b80aa8097034c0a0804b00e3345c0ef83f30301012e0e081a905b219e40a0804b0bfa04fc03886e703a634b46958f830d823eec396907280e30fac35982d90dce17f40e9873b0ede29141b2887d036e405c8918147048a02c40578e57173e15648ca839d02fa179488789b101da0a2c03a826900e21cb413941b787d61acc0db414787d60d9443e8a450ede1acc39d90172246051c488855907de0e7488783c5048a473415180e08353034c33c814104ea1d9446587ad009606a40fa4147828e32aa0d4c3971a2e11dc82a915c8283034c33c804b038204fc12c847706ba050435983eb040a2934110819d1f760ca417d81a91a5508161028f4d202e08e20a0c35d08ee05040ba85e9146217347578f8284b304fc33c804b0382034c01181f50d660fac12c8f4d0e6218bc3168205048a441c0588e63007109661ae83eb202e44d411c91e303ee02c4227842d0852161446b90d884730fac359873b02ea37142f488af048a02c44c641b79e9a18bc49280b10489050652681c3044206747e0916a81cf114c30b404b838219e40258c590046039c33e913523c60a3a073c02303823164025862b0cf21aac33e9017226a0cc48f180d701d6234c2a091df0c2d012e33e81c1027e1aac62c862b0cf2096402582750eca2314415802301060a3c0db81330e360602025c0d30382316433c813f0706008c14082390282074c0c286ab0c5609642c982b9050608e43b488c321ee231441b8275087a173c89a83c50096039c137828f0266051c9068911085a299c82e86b70a320e745b08f8322823ef460a428fa26a0fac31586ab03ee07c40588b9f089e299c82e842d01d214648da426f84de33fa073cc7118ca2fc45a78c7708ba45044f4849d0fce4182025c76911961a9c46288371056170c14780e7056e012c1f98b74856f301c52f8c2881cf039c610428f98f2320452f8c66850730b469685a10ed2231441b882b00962dc2140c62b18b21aac33e8083a02e44d41e280dd066203ac8eb905d056e020c4884141895e050422442598eba05d4507825884df0fcc60941c181a62b247a183f30bf1039e1f98d2481a719f406980e70cf205dc09f876117323b540e083c1053646820bbc07302ee126a133c59700e5039e069813f0ec2039c013925d1731039e7a78679027e034c07382670ec233041ae83d084cf1e541df86170c26142c2a0810d228e0e9c15b414599a20512069c0d30cf2039c1338329027e09bc1df8fca84f70f9465b426f981e34dc88590da81a719b40694177821e0f32069cf4f0f2a04fc13380d302ee10543c0839304b70a746eb40d39e9e1e5489a8267027e05dc137827b1772034c14e825b0c2509ee0bb80231f3204fc79c892b04ce04fc0bb80e7177209ec14e90e484f70fbc7e8847284df0d6c133c177016909868c5825b993a0eaa0bbc3bf027d05167f7899c81a71d740a2817701a508160ba862881cf039c1028f7d0706316433e9135202e1aac33686790c56096c1db80b1173e092435f88ec840b039c7a741c197323b541e0871681cf1e5409f80e7069a0efc1f1841a81cf1aac3b6873b1e4218ac62c8383027e19e433e866d202e0efc06e80e70662099c1a38057056d05167458af125160722025cdd3141a27a40258117040a217209fc145027e3e520d4c2b9061d04fe0a2827b027e006c1f287950cf22f345e89259179504fe0a28f95028a3e24355876d04f61cec790862b18b20e0c0a280230ec206a41f5859304720b2433e866d226a173c0e083db027e0d3c4c392d104c106a613d867918b219f480b91350d5619b4315838f066201840758911253505be80b8fda828b05bc7be867d035209ec1378a4500360fac1b2887d02de0d0c7a687470eca231441b873b0d661dbc3578023202e435449c837b016205142ac83ef073a06d40f48c0f05020db479983de85031d847b6866d1b1e0d3437382830ebe02d42bc82b507aa3b2c03a8a2b0d8228b2137c327035205bc137876104f60fac33c879706c909be3b0827b035231641c1876d0d66008c39d81490cfa0edc3369017226a0ec20d4c327004605bc0d4827b0cda006c3b786af0e8e1d9446288cb105622943d68fb91eaa303c69b8d35123e0c3c13782db017509be48f830f09ba0a3a0d4c16f18b21d8413d8679050219b433e81a904de3fdc1f68f6c84df0d1489a90170d5618ac19880eb2536244413781b524090d161bc8c2c864f05bc7be428184f6096e33c825a84df1d1c3b288c5106e20ac7aa826f0502171c5888c1f197627a429383268503312c5958281068909be46587ad0802) (ReplayFast.packedGroup 6 0x7d422c8171030a074c205928f10aa215c2df916d017e086c3048fa90c120a6c15280e084373e9c867829b054a422c732907683eb2f9c28c83e5082a1bb43bc88830dc6222c1088dcd239e35d20bec3d5069a0d6428a817d132506060b8816f07aa22f20b8c18507aa05c46b187b90b7e102c0e9818103fe08920c0c3d502de418c0c283d5030205c46b187b5244e074c0fa8c8d0436088428c899301323f62110c3d520d1086e0e9818507aa06040b88d630f6a489c0fa8c8d043641847ec85150132264a10dc3d5000e0a7482941f587aa41920d7c6cd0989060603b83d5069a0d640bec2110426323c65a417181f203f4832416f87ca0d341ac809f0a22264c1088cb681bb012c01680dd004605bc8708ca704363a9469e416f981e34d417290da81bb0d3492e404b80960efc193404b8cfa0e0c01180dd00563a0402540dd81ba1aac0b7414f932606ba06ec6790cda1aac315833123ae4972025c3830cfa19ec01683bf0cf219b40258eb700460e0c01586790cda0372025c04b1732060206ece810d5618ac39d875d005a0efc3b68037004a15543a580dd07520a141ba82210a7a0ab43c5824320290376012873b0cf21aac31583830a421d741df80dd006e26341d58431085207d419f40dd8072241489540db8b5a27da016c795077e2fbc6db814f005a0afc92e878106b60d1c06d80dd02e2264c0be8247127e0d020bec9330b31036e04e809f04b61062016c3bf004600ac04e802d013e036c0be8f2523f6106414e8ffa829f0efc3ca8db70642053c165828b17de105405a8781068e03740bc893f01da144457b40dd877e3c948fd8d9901b90c861df8175138e06c20a7c023005e0efc3ca8db70706007c13b802d1d123f2c479814f200e08e4493428b8eba0efc3ca8db705161cd4390873304421e0420a428b877e1e546db82cb0eba3a245f78b05075a05e4146828b08f6219c190868684d709ac04143258496020a17dc3090c190bde055801a8583008c7dc42918732197c32b857111a10a2611e802304ed06de43381b719a5016e02d8dad24220bdc887427b89d244643ff42758cb635b20fac325052e31620d4c4f309b61f320c4c04300f61b8407c90568297336409f8cba819f0aa415780d91c6500ce810814f120a2d6a015c0330cfa0efc067803321ca19ec0d4814b0cf219b413a8cc11f9642343b181531186062487b922124fe0e941a58ef521a617343738d6d07561aac86390af0c9a413c23981dd005607d46d28566829706a41df80cf006619ec205814b0cda19e41448e5705660ab44ab87db03a609ea144c3bf006619ec0d4814b0cf219b47d4804b0a7a191c6b99014850b09ac4f9427b84ea1d8c46190f711961eb41cd81530312488493f83a513760bec16041a9877e00cc33d81a919823f2c0a98ac7203106a633d83bf029619e40c0419b8cf641120c0c27b08e9033e019867d051a00cc067867b19820a341458289077e19e41b5862b0d560c9c19840cf852e012a019c3bf033600cc7e58152806706040cd8365077e1e54342840b1f960eac6db90af06ba00cc0678ac71c5e49fc0d48a18819f0e6c8068ff9019e4042019c795077e36dc1d591d500660afc64e869e831340640c48c1d1df631b20cdc19b05660d720cdc1810d0a12141df8365050a066c0a983ab028b42bc0a2428592fa3ea42059019007e419c72e8285052248a21b2c29d06bb0efc05a4357881219a20c0c1810f2a0f0c1df80b506b60d1c30b861306ae084c6cc868686ab421c280908e850b07f40fd9031215e413a0c0c3c302960efc0c082cb0d0d06061df828d211a1d6c0c0864b08160e6c6cc80b5050a42bc1a691d51016413c26490a486970e9493f86c124410d161e58a08868717342a343418a221852193c34d01690c8e2e69178864338dc076430f8eda1aac79042fb9f6a17fc76e42e5a276324c17d42c185ca1d8c46190f711961eb436782c115b233bc360902f1dba1be4294851f041a26f44dc8d19065a469c8558655249e189413f42fb8d821be4194925c85cb1d143a18d5e85970d6c05a425f86ee097a140c171036109ee1c68d810a9a339212fc25f23f107d653a8a770bae3ef476e86b714f21d6c14041c78e823cea0bbc2cb02ed05763b6815c82831ab41f591ad21b21b8c0e38140838b110c637418186ee1862055c023015505de8c381f4828b04848504141a45a0922055c0ab21b602ac0a08f950b8e0b920a0cbc508023092055c28f015604c61a6802681570a3c055814106b20d1c13d8131028a084424d413184f62a4c0e281810a6604c2055c0ab02ee05020a2c27b028a235a0a0c027051d02ae1aa80ab0a6e3ee496180bb81762c5a071d2c315e902ae055814101c627b47ca84010e8230ac4a48ca88283280c14740ab8d0602aa071c14116e902ae147835b004e405414792710ec20d6c3388027173218f422686a90f26378c1a580e305f602ac7be42fb8e3a3c347988f35056a14fc5d342db8ee61fb2147c023051d0ade1d18238851f08e4141c24b0e1e29ca140c28d04df19dc08f423984de08e47a18ac904e70fcc608426f84de172c56483f3150d09be7a1823984723d3a134c61b1f49091652d8a34847308e40418dda847308e490f8245077e1e546db4245848a29ca12cc3bf13210916961832084732efc2fc84011591))))) (q (q (q (ReplayFast.packedGroup 6 0x29c84584f7043603bc00990811b2247cc23180378ac24232009c05d211204147c680a72116004c01b82ef0c8e0a2201bcf8d010a41d2009c0a7211613dc10d80ef0f661ef48c4867f25f214c432586f30aad000e8298201020e420c03680a7211613dc10d80ef00061ecc3de9247231219fc6c8801314a6420420e85132121000e8298201020e420c03680a7211613dc10d80ef01b23afc001853114a61bcc848808b2102364401b91f30025022e34c85130f4e19642594037a0a604147c6821b0012066a009c21b014e422c083908314a6424427b80ef0a621bcc0828f8d0f4a192c2ab4003a0a604147c6806d014e422c27b821b01de21b443491f3006e1d3c00187df00260614932904908c6157c8574037820e420c06c830d060e4244840869d090200dc7294075a11e022c03a9089086203247f08107026d0326847808b00ea422421880c91f1a042c09bd083061a0c1c09b9090819301d484480c9014e422c27b821b01de3afc7609053042e1ecc3dc87bd110a16fc33f8531222216842ed85dd0abe1b1c93c90910cc642342da924103ae412210bd053007a086c0cd4075814e422c27b821b00ea21b4923830b2106041c0858fe120a63e3401e819b9c96423203ac21b014e422c077852b09be136c7f09085020e420c18680748117029c845908f09ee00347f08105020e420c0458f8d20a6029c845821b01de0474001c06710da21a4923874f000601ea045c21b014e422c077853114a61bcc0cd9090801b0034829407597da4242006c091014e422c84784f70436035c10b855f04861dcc3a78067000200347c6810b2106022c84484df00ea131416c82e105ba1a2483a82d12101022e0338f8d01160a1a121c21b014e422c07787b310d214ac27484df210a4224143908d09463e3401e8e46842f423c1008091014e422c27b821b01de090c3cc85e110d2168429584df042d090e10d80a700ce3e340458611131d086e053908b01b23afc7608485211a1264249848d1f1a4214843810b020a10a45f690831fc2414c14f90910dea18242af830d04ba423c12182010cae086c2ba806920510976053908b211a12647c6810b210612348438493210a2fb4848830d09f2121406c8429053e157c8298609020a3f8404886f501de035442c902900d2063c0fe86d903ea20d426f825ba01a091e11090888487029c845908d0926421424c8f8d00ae1234843842901a2241482986090216184405a893a8437029c84584f7012203bc36c85e109be168410bd111211107d60f088971289079621585130902114484086890c8e302483a41378a264202053c109021a3f847c68137014e223a0b2c2892101052624b8491210a02ee5f69086814f414c0ff87b5244e04347c6905302123f84087908301ae029c80681e107a62574407814920e9029e84687b5244e1ecc8c480bb212204347c681091fc200f4829810f210603bc06a81f5042e421c0f284ab210a455c8478221014e059440782d9043508860e981d72092048c47041e582123f840868f8d0176424484687b90b7e414c37e853d0bfa079410f421ba0ea3ebc840421781764244218920683eb422410b81f5210d085e3d9810d1f1a019c0848fe10122414c087908309f622020fac0bb21221bf40cdc65b0aad04de0868f8d20a604760cc908c8177423405d9085021e420c186810d1f1a019c0848fe1007a024482980ef092e392c3d9811d211e14141008798823b03bc087810d02123f8482980bb210a3e3401e84971c9604743da92272106035c09b904903ae203c0538149a1020b6466941378f66043c841810d1f1a019c0848fe10122414c09b8880828316cc86b41378a0613fc843812d9c76422208ec7bb104e1ed4913924721060c347c6806720ea0f4c3d5816505c2403427181d303ae0ce48449049042e048c7218e410a0a423a05dc10f210604347c6806702123f8401e809120a602ec8438503211a124472588810f650376032900c81772fdc2af849f01b210a489485f5021e420c186810d1f1a04247f0803d0122414c84681990176216481480dd09fe42248848e550b42178c824853d1c7219ac687900c81bb07f407792ba817704347c69053211a06642af810f21060c3403381091fc2024407780d5211e180c2828201106a17840e981d70b4204b482440b1a0a63e34932819305fa4032015c02b01621d840118fb9043604dc96188c5173a20ac958808281630b040cd8b9d208a00ac12980b1105e1a945ef86751a6902c609b8dd90057088405d89e3004641140fa8f4f07ca0efc514904503ea086c462882b026e3ee4506824b077e0d340418b9d0e3604cc7be811d21b63d3c1f28c0f048634dc3568149076e3af401580b102820372121cffb0b7507d605581f4844309e409b83f321b504fe33b813e843741145a090da83eb09ac5ce4137826e30920bbc6ad07d60c0c3fd80b102ed060651a8a9d02722d620bfca230fd905f639d830e82e303e441a416f80a222fc6d6910e819f12140679123055e378401a817f04b902fe159816f07aa0d6c05f84850486142c7e58a3a817f0f541ac835b017e142c7e58542817f02fc0b883d505663dfa05fc17107aa02fc1598fa302df2a4c0be40bf82e205bc1ea8359068e0d6c0fa80bf01c30acc7d6864f053a3e3205fc35b068e0d641ea816f0302) (q (ReplayFast.packedGroup 6 0x3f8442387c50b7e103411586092119066e0e98055210a414c0ff821b014e422c7c680d7008622ac0abd2291fc2041c20690828257046c814405580aa4232064d08320a602d4545405581923e340828fe10006414c06a805503a602ee0eb89012091015609580c91f1a04147f0905303fe029c84588410ffa19fc05d8055085210ac843908909be18d205dc0a7211604ac82981ff0c1203247c681051fc2042c84180bb10e901560828fe100061ca439a80d11d7e3b04023804520ea403409280548257414c00480030e661ca406a8ebf1d8206140c7801d205103268298009014e422c06c812b205242340ab80c9210d01960f0806482af15941a9414d9c324122095c0770012000c0958c9d0366000c00480d50256060c1b89053211a05340e989d4829b07fc053885f2115035e00480030e661ca406a8ebf1d82061400e92648177000c06b82d905c20b7483a9081047e0b3a03ac5a102ad002600180a72116157c0049085017601d47c686e10f661ee43de9189234616fc33f8667210e15dc84690291cd24124104812f029a414a0abcbdd21110536304821f0352074c720908880eb02ec00490850abe000c053908b01de035408280751fc2414c8438577211a40a430481fd03ea40340a687c30f8a46e42df8e69247641240e98900829b029c845884703a6075c6229048817702ec8298075210e15dc09dd08d031e40a203ac009210a04147f08049014e422c274855f0cce214422f922700e902ee2af8009210a029c8458f8d0176421c021846e817715dc2d34009814e422c00484f909ea02ec84840d38046055a004d05300123e340858057016a42340048f8d0216420c206830b03fe05347f080910abe000c10d80a721160354068860901a606140ca818f201a40a42bb82fd210e2414036841d0275034e048855312e6259406988ea801307fc0a68fe10122157c10d80a7211603bc033803d211a18240cc80091c961ecc3dc91a30f3216fc1fa8751043e35e482481d3125640a20a6c0a7211604140838f8d2106414c20681ff039a4232004c609033248e47254003a11a00247c690530332086c70180a72116000c7f0908d00123e3482981990c12041c84180ef0f7216fc72d40c98852128414f40038006414a042c0a709d6422a001c0091f1a00f484680030436029c84586091c9606643da87b90f7a489c2df867f0ea241240649085029a137c042414d8436029c84580ef01aa238c054852b201a13cc12340c980123e34846803d0436392c3de867f0f6a489c053908b0c12000c06a84e9108e06a4471825a80cb08848064009a11a000c10d80a7211603bc06a81051fc2414c3048065210a13a400481d303c2075c8069049044246bc84485a109e60b6c5ee4009820a3f84053908b00ca42142748009210e423482986090216420c001821b01de211c3e287c90b7e19fc29581cf01964244420818f095209d42bb902880cb0024843800301b23afc760842909460a42004c1051fc20244829810b2106423400180a7211603bc0688ebf0192421402b800909be422421591d11fa24a5472a85a12092075c0fd8065115206fc806811302360534814857903423272032c4f500da18243f987f1014619fc0ec87f514260cbc1154009814e422c27a9053020a3f8484680030436035431a886d10d647cc22f922711c6403403a800908c6157c2b290290342019203ac1051fc2414c471900d01de0354054807503a604de0eb85a101bb46bc82440c9a0a604147f080a7211603bc27480490c6a21b443591f31092489c92585d1015240a480681d318b5022e82480859d3a422203ac0ef01aa238c0548eb504b5004e8298107210604147c680a72116421c27a806d043603bc06c80d70086251c03d864b0f661ef492387730cfe004c37986f521221bac34481ff19da3794840869d2111004e053908b2312199c2af9053020e420c27a806d043603bc2968531211217f42f9904901262202001c0a72116423c00186012119000e8478075210e000c7f090530026024403680a7211613dc10d80ef01b20804045874f234e4a8c4348085242614ac7c684df09d2042c84490852106015c25781e48117004c053908b09ee086c0648f8d0216420c1839081011621b443591f308be489c06e9089084a137c9228c75098615a482485a121ae40a206ec0a7211603743d59075047a394a06ec4e90a2610ac842408b8436029c84580ef01b23afc295853109be1bcc04590888193029c84584f7043603bc042886d09d614aa042c03d0436491c0cd401380da029c84584f7043603bc84880132106042c8298f8d010a422421284df0a563674436886b0192117c0d74085a122004c841810b1f1a414c036821b014e422c06a8085026e1f2c4368869248e03244428e5f0da6177c0c292650326157c06e41378026420c829820102163e34053908b09ee086c07780d90d861b1c13d9085019222242ee85a11c91032610d80d523e6491c23485171cbe157c814818503260372042cf8d007a414c04880a72116086c3a787b30335004e048806d014e422c10d830d0dea0814829400380ea421c036908f0436029c84581072106414c0019089012e004c848830d0dea0812009d089020a3e34053908b211e086c04280132109021627b80431011004e844842520a60804083908300da) (ReplayFast.packedGroup 6 0x1fdc8c785a1253204ea032c4f909e64244844820b1e5e420434481bc80b7007484280051fc2414c0f4904903f607b401581d30bfa00340008ebf1d82016c7c6804301f2089c3fc924700f612146fe87031ab9016e0028fe100b200ac0008ebf1d82016c28484a7234a26a42a0405ba10e0074842841f211a01b40028fe120a607a482481fb012607b402c81d30056000475f8ec1234a26a402d88bf05e635d488790752102423c027823522ae214426980030255016e2fe800d0002420c07f82270ff247cc8ab908f0a1612c42a0401d800a3f8482981e9209207ec02c81d30056000475f8ec1003a44fc05189a900b63e3415984ad00aa42348418541205203fc285811b1072423a02dd0870bfa003407c82270ff216fc923805b20ea4a84248908c80b744fc75f8ec118720bbc02d908321020d548bb401d800a3f8482981e9209207ec0e9802b0bfa00348458101044e1fe4923801d00ca3e3419e8e0280cb422c00e908709ea414c01585fd001a074c080908d091a04ba00ec0051fc201640158429003a3e34251861118c619b43f2401d800a3f8482981e9209207ec01585fd001a074c8458101044e1fe49238e03003a422a002c02b03a617f40329085000a3e34829810521160074078800d1cbe022c3dc908f0b7e3ca2082d053000a3e34032908500c200ac84680f103a617f400680010146421c2488e5f020a1ee2051c49f0a1215042fa866b221900ce019908a800b414c002908b0056019484280a3211a074c2fe800d025a421c24684f5025f04bc09dc003205104be0fe923b0aca03543fa412d89463cb2002c065210a12b40028f2d210d0016032908500aa40a40e9800d005617f405184ad20a648ec3fc91b90fea07f403480011f9642340488ec10aca059c7348005209221d40f582d9241a113421586d72112150427d80eb0a1a1e641b08107a1220c34841406580ca028e079905280cb4234051902900ca041c08ed049005617f400684971cbe1ee42df810b8ea2414a032c0a3205204840e9820f20a6019484384890216138c84480031f1a46fc84785b311ad042e024800d01de041e0018f8c80cb414c02481d3005617f4006806501521f14082c5bf03fe089a032c4e909c6422c0329088814701240e9802b0bfa003408285650ac6421c84780a320a648ec3fb92270152138c09640a3a092046c101804903a613b405487bf014606fc2d091110b564222082c02b1f9601240e9800d020e21543e28105108e02a4843908b09c6422488885a100ca4124101883080cb3cbc28481d30056000475f8e3b03d6423c8299173237e01942a0410783a600ac2fe800d0b7e48ec8294105883e122402485fd001a492c2338463248a422c32580cb0a064224848905310ea0b64791908305ba1bc484040ef9cbe03c445140dd804636c206cc30501d901fe7c6800d00fd035e26f8fe081ab46248d18463002e059a068c0010371022e080800d1cbe1ed43dc92270b7e32343a8808a8007048402981a10005032600084e9017706e47f040b1871236c2056c6031922392a053c02313a902262af8563053e14548474075801a1b843de867f0f7217542ce81a90abe01d2042c565010a068481440858ac215948478f49205101d6143908880cb129c7c640558342029201ec4910692397a006c00d20a500ce7c6801d89324232006c00d0275004e2749252801b003480681952119003608e8f8d030a048401187d08013008c0a9400380460552000c0d101aa000c394905300023f840828f8d0026074c0048185032602c4806837100b200ca004c0011fc204147c68067020e420c004908f20a60804053908b0c0a003427b8003043603bc06a8e030f661ee43de85bf0cfe30fc11687cb20920cbc3ef40138002004c7f040018012423c82980a72116181427b821b01de0244042852b10d621a443792270b7e00742dc80a90002011c01e874f20ea3e341529083065602b200ec01d201a414c00680d503a6075c06e401d814e422c004908f20a6181427b821b01de01140f0801d210a015485f80a880ab0034053908b01b2137c7249088801b002400187350b4211cc00681d300060354480400d801a414a00ec4e9217e211a006c009211e029c84580131fc200342dc840d2106042c7c6924121190036004908f0402029c8458605012213dc10d80ef0fea1ff4442867f0bba1f2c29587870de6137c8488c1b21121a74188800d0f3201b48434013814e422c004908f01de04140838f8d2106414c0338605016a103418585b90fea288c30889748013086c053908b20a607fc02a9085003a3e3406b818900861ed49138009108e055a004c00921ea01947f0905300ea41240ea900d00b2000c0928055210a007406b80130436029c7c681890f661dcc0cd908b01a216845ee908908622424503407580aa421410d80a7003a035c7c681890f661dcc0cd80032116035409781cb1c8201d2032c055210a086c053801d01ae3e340c487b30ee6066c8298003211603540eb80652092422409781cb0b422f7200ec19b20a6000c06a81051fc202ec053908b020a3f8402a9085108e1f142df810b2106066c001800920a607fc3998729043603bc06a8ebf1d8202d4064840d01122a44112801d04c240a40b08a7a83370154842905303fe029c84580ef03a6066c08581052106))) (q (ReplayFast.packedGroup 6 0x124000919680c70014806803f001a141c2849089210e12442b0834900f501267c6803b20ea003400086f30e121bf4841909101f60c3496087bb104e480c024833a8077191c255844c8067005c242907505c2420c00987090a79005e83a82e12106028424390910026001400084ab0e120c6c16c8cc900760d8401191ed11d2299c55286bb1551004e06a908301a23e34009801700c6003432380330f8e0b6416e816481ab0a9c00b40d1855a005e00b9075000a403415990830766414a00bc0171f1a00342d8401781aa3e34002900d01a2045481481172092083c00b8013211603dc02280a1001a000424384c700f21ecc3da9189244e323484480d70a1e1444843908f006e1192068c013211600148068045001a423408280c901a203747c6411b99922e3c22682870a4a018c2af80830b3d042e2518b8e81a3004c0688104819312340649086820b422c07b8005201a0114006908909be218a009d08b210a004c077c4932119004e8459085001a001480688470f861e6c07b8c4f002e004a068c4af01a1037627580ee81af121400080c9067a1c2401d40d59f1a41d4006914d2105034e5cf805d085619f422a40d1885634ea064c48508561e2c00080c9211600ec335844c819314742428d3b006502ee2bb82868163001480689450fc2489c27288e2815b0014963900c80cb001480681d5022e00348468065189e3e3403a9084811700042838005201a1fbc0e8808b2106131c1ee408b800a403408b81fb0fde06fc2d08001127e0214848808b014f4444843408b83f6024c036850314410216006831f00ff017c841407588560a52032c005201a07ec87c908b00c203e49208197211e42149219109210e16842488e1880c307ec002900d022e40a40308f8d01f221340cb87ef210a06fc2d0910880c300140d69029201a045c00680a5210a313c3eb91a3200239a4843855f0975017e07f85a480b7455c8358c4e80b30014806800d00020ecc13680499fc20b64469400980920022029c4df089e01747f040498852128414f85150c21011e002900d001a084c108902920a641240ea923a807b074c0b4401d8dc23a140d44009a10a422c84684930bfa003400484a9210a422c8468493050e422426d8cb080133e3437080750f7a19fc0d48251211100160008005008e421401e9087001240a409080492116032462d8f8d021600747f084f709e6026402c8d6b140e423c84481510aee10c4132859a809301240049029008e4214846800518b63e3424b805e809300f48438509001240a40239085211a001401585fd001a1ee42ea804901ae0a7c2af8c5b1f1a125c2cf8005001240a401e9087053e15d40908ebf1d82195c0588238809300f425290868013011c8428005005617f400680010092048c824805300123e34021807f0f7216fc0dc90530ea23f82004c049000a0024046803d210e00040028035010a02ea029c127024a00d401e9087008e42148468ebf1d82121424980648093011c842908d000a012424b80528093001402d90490092014e0298f8c8093414c0239085211a001401585fd001a0004024805480bf001400680a680b7016c847908d0ac6056c0239085000a003482980531f1a06c402180ad02a2017c11c405b800a3112029c05301a501560218e4a80931ee42df8751017500f68468047210a1224002800d000206e47f080552112138c024902918b63e341698e5f007a1ecc2b08773211e3ad48298213026d012602a908909f6000400281b91fc2011c84284e30092107c8468489005617f4006856510fe214442a85bd0baa111c147859e80ab000400281b91fc21164846802b0bfa003402d90290aca01541aa905300c24b348244061a3d21d4202dd08d008e42142448005001a316c7c68e5f0f6646248ab908f247e047202ac005211a011c8428489005617f4006856510fe215489385d51cd2167c824823902460372023d08d000a00ac2fe800d0116421c02d908b12f63f840689089008e046c7c68e5f007a1ee42b085650b7e423c814821320a61d440ac9048808f022c843800500b6422c4bd8fe100c2423401585fd001a12447c68055055a0acc814802320a641d484181fd008e0b8443a81d71cde4122068c05b211610ac255920c80b7022c843908d000a003400084f5091a016c4368869248e06e47f08e5f1f1a000c81490530aca07f406a405b8116421c06b908d091a13d40308005005617f4006811b1f1a016c0688fe12112397c22a87b90b7e175432382390b3e15848478e550209046e06b80050012023490640d7800a008c94f40d1805617f407e805b01ae14aa053ce5f01a23f82045c08b000a029a085c00d211a126472f87bd0cfe1ee42df80f1000a00ac2fe852b09ee13cc84790891c82041608590488117001400080bb08521284042c1212052048c82482030226423401585fd001a02240b391b90ff2042a032d08b0a12195a02dc001000a06e200ec005005617f400680c90dc23a143e64005a11a3b0475f802b000a3f840008059234a26a4006801d210a016c845905303d241240fd85fd03a6040411387f9248e1b847c687fd0cfe47cc3fa84930116019484386670abe0212032c065222214ac26d90888117003400e908500b6422c0028fe120a607a482481fb005617f40e98101044e1fe492386e11f1a) (q (ReplayFast.packedGroup 6 0x11c1088fe10c124124175908b03aa065c89f908480170054848807f0016017c18580488017423c0049089000a01a4005806d2052421c051908b00263f84068908509b602da051c06d0192421a03fd08f0a323afc760810101e603fc8458fe121061c040b78da880bf423c00a90910a3207fc0049089012e00148068001254620843cc9227104e1fd40198fe10132014402f81d303aa02cc82482d9042203b418f81a72105017e0ff80092112025c3cc87f5001a017c024403383fe0014806800d03c2004c4ae805f044a0b64841840b1e4500560ff908d211e00248448097000a403400686b70632005484280a31fc2011407981e1002600cc02b8f8d014a06b4921908700da10948f0898101c21fd403f405780ce035a019c005201a028c7f081e101e60054842831903fe423484780092112025c24280331f1a019c24891a7210e213442c9028806712140518fe10026001480681e101e6005484283190d6e07fc84780092112025c006800100ae023c0d69243210e01b49518835244e17f4156803312b9028e00a9085211a423c0008ebf1d82034c24280a31f1a01d4845850b227e03544bd40a380ba000424c84912116028c84340d3863207fc84680092112025c002900d01a63e34033803f01f2035e8ac8e4a81a700548428319211a423c00280011d7e3b04068908700da034c845850b227e25ec25680d587d63a3c887853e81a707fc0049089012e003400081010c12008441a40d18946216417a4015863207fc84680092112025c002900d001a022c7c6801500d2002c0369029210e030c7f080a7016e136c84580c9894e262205bc00921121084002900d009a0034222884510961dcc05b84c3027a16840e981d51dd64122061c4e30c1500560049089012e42340ff831901163e34002900d002a122484380a71fc203cc27189532545029e242908d211e001472b82b32412420c05a857710e2103433a81c0802b00248448097211a07fc18c808b1f1a0054050c0ff009100560049089012e07fc18c808b1f1a1084002900d009a00348d392a313021e6c42492130fea11142718fe100a205a426c81d305b2017c6279083002a35d434590808117019c24b80f922b2015203ad08d000a1214249848d1cae4214843806590b206b2030cd752101004e002900d03c2004a02dc16913521362004c0651fc201d4028805b0012042c84240098116074c02d84310a1e00248248061211e081c002900d022e003462783d90fad022e0328fe100ea0144000919280b701947f0807500a200048c98061211e42348438005201a0024824811700ca3f8400681d300b6034c842407580c2423c25a80d680c300148068075210a1444004904900ca3f848468061004a01442418f8d0b42125c70c905280c301d484280651fc200048c981d320a60014806908d0012412408b800d189e1e6c0fd91752116022c109806080eb01940698fe08043074c4bc400980ca3f840008009211e01d40e98e410042464a03ac07521164234004908f0a2216cc7249085000a403400680a12052045462787d72312492c05340a180120504847400980ea422c0328fe1211a12d4002900d001a180400480a120a608040618101044e1fe48dc879d031640a4107812901ba421406480d1013e000407680d5090103760808601001a080411387f90f3a1e6c3fa809f096a0014806800109264144005800f01a203643a740a180ca3f8425a8075211600f4004cf8d01fa002203ac0651fc212d403a908f0142074c0b480d79f1a002407c9052814302842da80651fc201d4847908d01ae47140b4897b20a63e348df908481af00040328fe1127e035c8c980210391035e05080651fc201d48478507211a027c25a918720a60804061848101aa3e3407c800881ab1a24182805109b200e416c82c9046248b484082c322fe0212061c603001a10742158431210a421c24485610185028603a908f0a0e42340068e492222120c8429087083a414c244837e80eb16cc1088e55006a235a032c005201a011482980f303c201d484780652092050481481870bfa17da032d05300ea423c002900d03c2004c846811703f60184109808b0f36414403290850fee44248c7815e81171fe40454075896a0354002900d211a00340008ebf01e608040f086030026089c03a87f9210a47cc8ab9087094e028206acf8d01e20022050c4310a1e0a1c88885410a7e3a6c7d881aa80f33e34024c2b3210500268469089013e00148068f8d007e019c00680010092422c24c860109ee01ec3d987b92312468c3c285d5031640a406880a1210a455c2ce90870abe3cbc88892790d121684325865b00f2424407683050db6176400489bd0f3103463009089001a143c84385610b3902868468049211618047c6849909ee0034002900d007e01ec3de867f0a561ecc8d1818b20521ee42ea89cf0de6027c03380011c92168403c80ed060a1f7c82481290142113480b811b126a421c04185610b3d02867c6908d21161264002900d001a00fc03d87b3110a180427b84a1210e158410685da80f30014806820f029a414a024c005201a3e3401f800d0002141c024853f090a01ec3d9918909560004846908522ae47bc84340498bfa4234002900d1f1a00fc00680790f661ee48c485d50092421424b91570b3a421c2af8e6c8093) (ReplayFast.packedGroup 6 0x34000800b040200448458013020218147f0801d210a25e40e982270ff200cc008908b003a42140028017001242242148052800b0044005908b0c0a17340028611134d00160058011211618140808009211213f41008097000a4034006802103c620d2010c01100263f8400e908500ba005c0109029006220ec019c0112116421c019848d211900ce0049089084a47cc008908b006e1192018c01100263f8400e908500ba0264005908b0c0a040410085cd00124224002900d001a00043fc886d044e08b488f81d303aa0cbc059904921060bac17981291dd601bc735839c80430044005908b0c0a04041008005201a003401090830066424401891b90ff2239a018c005201a045400e9085002e002c0068030806700440098fe1003a421402e831300c10086002900d022a007484280170016004484586050202002484484fd0402025c006811121220084297886d237200c64a287cf0abe328c8434021800a403408a801d210a002c008908b0c0a0404100800d065e08b45f687f9210e46e43e7401d8022004c7f0800b21161814004908909fa080400684db003a3e3407781010a5621bc2df803d044d005e0058011211618140808009211213f4002900d090a005c842804d0842136c295886d1092111200bc017210e121400880131fc2002c8458605040200148068001094642347c680210029005e242801100263f84005908b04020024844800d0002109400b9085211a158423288550b7e0084420401780124224212800b0022422c302810109fa136c295886d006e47cc2324011a11a0044842800921120014806800b0062412401f809709fa080400b808b1f1a011c01985a121ad00fe0049089012e0044842800b09fa080400b808b1f1a10840068485094e0dfc84340338012422404b8011210a002c27e8201002e42340458f8d0c060034024887b0066121401f859c80674234024887b000a403400490890016004484280312092025c27e8201002e022c7c68603084200340008ebf1d82011c02887d90b3a221c244845f210e130c28484e30065014610785cd00123afc760855f0ac22ffc843850910860aa42198c33073a4612024c0092112025c0089085001613f4100801701163e3421080011d7e3b048c48773110a455c26187d9210e138c01f850900671c1c2a0805b1fc100c608b81d50b5a414442d88a8802f0044842800b0b9a00248448001060a005c2af80331f1a00fc01b90870a12210c1548031086603b484680470cea083c82482bb0b5a32fc6974037806e002a01fc4a7007d00ce00b800b0066129401fc037210d00ce0088077007d005e0608011002e3e34019803f9f1a4214002800d211a06cc24b8a34806700148068011210a0134005800d090a01ec3dc85d5211a180c2ce40178012422400890850842002c0068017090a129c843837f2119005e00b90290616420c1828011210a002c2e68009000a403401981172092026c107840921ae421c4968cbd09124232019c311002e40a41859083013a00cc18c909080670024844800b09fa001480689331bce083c2fe904903aa036a00bc0c700124224008908508420014806804d0016080404b800d022a251441e80171f1a02c47f080330616420a019c051054a41d411a8060802f449c3dc80ac802300fc8148005201a002c019894523721fe4008800d0092030491d85fd002e12140049089000202c47f0913f0a7a14fc1a8850d020d0126005803f205200cc002900d022a002484484fd0402025c0068c35109e03e403c40338abe15a4019403f802200fc7c680492092026c107908d01f2019c0049089001613f41008097001a0004301806301b205c2024cf8d000a40340049089160e002a01fc00b211a180c10082ad056641d402c908280672fdc8434017a11a00440058201000a40340068603002a3e3400b80a1044d005e3fb9227002e0014806800b0402004430180151f1a44fc16c800d056609b48414017800a403400582010022180c00a8f8d014a06b47f0803303de026c10782ad000a40344ae801120ea005c1e98933210500ce256844d055a19ec0418aa6802b00fc7259249043d0046002900d03a607844bd8fe0801700248448005201a423c846800b09f613cc27f90872116424401980151f1a00fc72587b323460044842849f10b210a481480891289004684780092112002c27d908709e6422c27f909100664234002900d002a3e3401f8e4b0f7216fc3da85bd0f66204406584f10002108422284e3097212dc7f08e1901324124108801101da24cc84080852106074c6048f4b20e9005684780092112002c27d908709e6422c27f9091000a129c00a9085008e15dc13a4047800a40340049089001a40a40d681151cae030c7f04033a11a0014000848502923e3413a89f10aee00940d6808e802b0194052400ba11a423c00a9091001605247c680332116004c03a8fe080670054848908d001605247c6807f090a07fc84780092112025c00280010066421405281ad04262164008908721020c440368821104e0ab415990751b6a420a019c0152122423400581491f1a121484780092112122484380a704ea3f842af8577016240a2005c015212207fc846908f0012422404b8005201a00040058f8d007e03e472580570f6a1ee41858311244e16fc84180110066)))) (q (q (ReplayFast.packedGroup 6 0x672014c17521fa0692012cc2701c62d1a005c24b004a207445b801d07064b0c37982d900160ae417182e7065a0cd4048851d008a3adc01481b6808b012c1258e81038e1d94462882b07020e14389836903ce01140434091809609c413186ab0496009445b86f70d6e19b404882491f09024601288b71d02071c3b288c5105628345fd8fb51805021e0258e81038e1d9446586cf07361bd427580a90f861efc927827f0ca619b46528977010e3aba005c24b004a207445b801d00960e0c961839b246e219c35b86f90dee0cb419a851d00523adc74081c70eca23144158381070a0da400582e709d6079c02280a90f86493c13f86470121002e1258025103a22dc00e92c310ce48dc35b86f70a3a00a437c832d0015024633e804713e20ab414b80e4805310c4215867d05560ab414c80468017012c1c1868904960e6c75b8e81038e1d94462882b141a0e041b482c7102e4b14601800b1d5d00961af88c70051003e00780248067003c019408f801e05c2024c00f0091022e007851a8113003c41a4087801e288a042c00f02c501fe007925080f7003c8af4079801e235203bc00f109d01d600786c480e7003c6be4071801e134a037c00f104101ae00784d480c7018c786406596b2110c5b040638032384201cc65b0d0d00a67058380801f00a40078b4113b900a64628023106e253c73c8920802b1d6c39e918d086e00e2007c015001e172c4d6400f802a003c4854015801e018c00a800f07e623fc2e5894a802b240c2e58968801f276401581d3017a003c0628093012e02542fe878d00ca45941f5802908ae3c4403782f100e2412c0f4901320b601ac8548617090a065400a82271f2e1fe4256879b20a2429a038d1650f1a01cc8b2802907d63c4417884571ca216cc04a809300e219cc3738477209901c60ed927c80df45940378fd31fca01c47f2878d00e501be048809700de0fac8b280291e220bb47f382d90bfa074c3968fdc80df0fac03781f280e74ccc7bc406fa2ca01bc038c5b31ca101be77c8f1511ad00a639191d30ede01bc16b802901d6482a037c72322c2025c04a8e2b1dbe1f048a48ee480cb008c032406b8f1a49f407387e280cb24840498095121e253c41482530cf6270a031c01113b1017e0118b5080af05b42ae403597323c32018ce111c261e0a008c3d700210096035929280231a040118025078600c402f8035004a0f0c0188b4300de1e3c6dd8b3d00561a1459c845d002201c446e4031804a015c0188a1680af009403780570cea1e3c6dd83c30d0a018c5bc806516bd018e1e1878f1b7619d402b806f006a1a14031807300ca00ac0128fcb1d2d01ce03786c10c3600943c78dbb197a1e8c5b140638d0a0614012806f00ae1e3c33a8dbb078619ec5bb8063198501960c2806382c211742c780cf207a49cc80f4035809a00960128681006300ac0188034804b0094340878f0d0a36ec1e18063179a45f46648a4f0b1e15ba031c78f06fa015c80c896f02a5009601286850b6d00d63c78dbb0786166c03140258d0a19d43c78dbb00ca009401a82231bc235b47678fad092e430a01ac02b1f9623ea012c06500de0df43608ccd00ae1e3c33a8dbb0786088c1578de1055200d40128d7101d23b240aa403180e600c4031406f805619d47e58ac080c71e3c30940578056015c099806e80af015c3c782c50e5204cc542867500c2488202bc78f1b76015c2c1806280e3173428e8af680af00ac3c7867b0d0a1a04162872902662a147e5806f074a06047178057134249fa037c78f0d0a1a040d9808704cd019615980b480c701841e18bbe80c33f2c015405f8cf62cfa026c02316e10036015805f1682230c87b88cb0f5a231444a800d009a347c68d8ce90232453c6908537197901362c6802b00be2d0446190f711961b3c3b0806300ca01340378061199101be01585370ce23312032c4230a6e3542031c02b00be2d0446190f711961eb400687610de604646a084230cee11dc6a4861b00c5017e006802b1a8e077c69285370e8a35646aa8cf90eca231465086771a9d003602f800d1702020c12580651a4a1d1491791a880cb020c125800d00be2e0433c8b41118a20ac037806516e22834616406f96de2834615406580562d0446190f711961eb408c400d80561d848b18fe3183a1d040328bb50cf23f2435d800d0599019660e8b4111961eb446288a50e821d8466091630c3a32a427081471ea2174c3378dd080bf017c0328aa10b1a2b342e58cfc80cb017c032861d03be004c74a406580be00ac0ef82190e8219e41cb806500361e54039851d0646184a032c1df043219e41cb8761198241ec194925d00e1017e02f867d1bb5018e3a28b411d5e232c2b08f6e80c319dc6a5405f84722b0c564824b1eb501764a88b6e80b7008c5b6405987d60572019cb410d7641ec46585c91d5e0c2c2e587ad00661bda02bce2f090a110c1228aab02722d8202ac50915d9014e24b805480a31ab411b404d8e920be2024c0412575011e01e8cc2807f010431082fa807b19ec6668ccb0106092c4918c06806f0c944914033820613dc0bf40318a16485a010c765118a232c3cf87ad003b43a41179054802f2b1c1478e2e8027092c11c40118d8209a445986f6801b01cc24d851d0685002e1068404801300b45b740058e860d8c3294001a0a6) (q (ReplayFast.packedGroup 6 0xd4411924f00d635ec70381130736368c0d188a0806b0c2c0d3809105b24ab46cd4033802e1dfc3bb841700661cec39c8687090a03ec03e87b32322005c3bf8777082e00d473f82a11cea00fc703839b1c46068c401401980323acc6e78e91061610341d98e2503260c5c01c8df68033005c3bf8777082e00ec00c8dab143601ca01dc0170efe1ddc20b8033806a39c200cc0fb0032157c00b877f0eee105c01a8e831d0e159420f8e7f1c460a8410980331ce900e60e982d9017100d62068072806700fc03c839b0226060a018c02f1c0a38046cf8e1b061607fc2068199062e087416c82e103a602e4303400f802e1dfc3bb8417094a12140038eed1dde36e477b8e7b1d3e107c07c805303fe1ecc8c491911dd20a8475d82331af6381c72c800f073638b423088030032068c706402f806237040278dae803f1cec39c84ab0d0d001e155800700763bfa003cdbd003e0a5c0008007094a002c24b8f0c800f005c77480fb1e261cec38e87190e7211047808485000d007e00b8297003e1c64390873d1dd236f40008f0101f6010c184848b083e002c91a86770f661ed4786918922ae3c3c1d6802f0f4e3b5c40688e50742044c718821302f6060c0c2855f00c636c40e988df1cfd00be7868dbd0916010c00b8ee901f63c1427d895f00fe157c0fc856510ee38c200fc73b0e72129401c4017807a005c39d844d05623bfc00b800b003e35a415884951e11007e1588f010562005c005848f1e12005c00f802e8063010c0208ea6805f1c24235928b1265007e38f8a26802f1dfc3be8017003e0a9c180401f8562005c04e877d0e3a027c20c8099003e00bc194873b0e721cf413b8ed71bda3a8c3418677068a0b7c3468913123e245200bc033002e011c01a82b10061011e0468016806b0d1c158829d006a011c0254035802e02341588033006300ac3bb86130b360a046064017802e1214158829d05660a9c73f80011b7a3a8c07c82330cca1ecc8c880330efe1ddc3be8093006200d4040409380661dfc09981f1215e02063d48e30807b0ac41598dbc802f1cf40a9877f0eee1df400b82b10061005e39d87390e7a005a01ac77f0e7a0512019c29d056602541a380330cee002c01a80df01d211e404082b1007900d604a80351bc6264a01ac0330cee002c159809b012a00d40c283d501263f5c0508f08806b00cc33b85eb0e720ac401a40a380323812050c2a70c9636f40008ea301fa123c10a8f010f66196c8c88e651e250256225809502f200cc390828d0769025638c8721012a0c745f44095812a026e3388032812b00cc1468677012a025e268802a812b043c04080df0a81020638e871912660d5a019c09505620a74019804b8e321c8439c83ad162900ce39c873b00960a9c04a8033053a0ac43438081008f1c7438c87210efa011a04ac7390e76012c15886870abe1dfc39e8347012a018c0a9802b220e4b6204ac0950e721cec025834705660a7415882a70d0e1c6438f81731bc6053c238857b017e08e204ac04b054e0ac41a3834d0e761ce4343873d1d46249c04040938efe0afa040d2d90055012e159804a80cb157c001806280970ac439d8dbd0e121a0c784800b092a1f72023d1d7075a006a01ecdbd1e12123c78040338efe1df4180827c801700ac4f683c70015007608180808017332c0058023003a330c17b8029118a22540198b6f00ca3872019cccb001600746618033056e1c3c9618b090e82092c66182f70052232c3d688c5114a22546638e1d196249a42708cc913fe1a4a019ccc305ee00a4462889519c6052c70e401d9996002c015803d0cf23324011891b16de0074538803316bd00760118b6f0cf2332400e879507ca0bfa00ec02304d62b7c5b7867919922d34199891f0cda2d72005c02b13da00b4666800b00390116016802a803b301c1f980448017332c0118093008e002c33c8cc8801700a446587ad118a1e7c00580830496007402540478c7a011c665802304d62b7a025c04b1699024e4db8ccb00462ecc04988c510560254041824b1eaa266204acbb30106092c7aa8b4d16ae05f474940938dca332a048c0f505c20ce2045c64f0001021e15582d48027004c506407380e6320433680459e8600ac63f8c6f0896021c643802911961eb446288a5008a01cc6408c85011631e43a280230122320c6549269027d02466448b5100be0fac0228c850896021c643802911961eb44628837105601cc6408bf312461c6c12581331bfe0ae452a89e8811731fc0118045190a31bc2258087190e00a446190f711961eb446287a1106e20ac44a805f05b201cc640896b16a23e141fb8e8b11b23f546448bf3145e070c0da84b518ce0c54491871b026a022c4f48deb0a4610fc72284ee810f01cc33a8c8080bf01cc6408675010e31fc57f8c872586017a043c0730cda3202039c073010e321a037c10309ee01ba039cbf3191201cc63f8023006e2d42043c0730cf631fa039cc89089601146428005190e021c3428c66800b1b0430d839b0052001477a92551ed2232c17d86cf0f5a493c2038fb509ea040c03940878c36011464286c10f4631ba022c68318ce1a04643867918fe19c464081c5126d00a65a080290eca1d14692400b8016020a014c7650e862d046a78b41008a1da45a087611ffe00a47fe40459f061da45a083f71faa) (ReplayFast.packedGroup 6 0xc600086ad051a1d6c01488cb0f5a0ca41a786f9130e1adc137402f805223144158003051e0004015813100e6007c387869504960fac6e285c30016005c46587ad0e360fcc099802f1bfe002417581f6805f00a446288951aaa04fc70e400987d637fc0bb8be10011007e000828f005604c40174017851e000400b801d826200aa00bc073002e30a41f98d4e802f0a3c00083eb00522314001802b1b8a170c00588cb0f5a225449b8bdf09ce092c34a80051eb21bec6aa83290d5a0c0c3fd8177015e002616485e71815000e0118029118a225400b824b12a20024000882b00561e44039801d000646a41f98c2a803b0a0c00bc009002e002c03985c304e633e200bc00104720fac358801f0055004e5b08a0d1821002612c8001800200c40558017001200ac01183bf00522314415802d18d62dbc0098afa8013008c00b8031015600a4462802b081e002200bc02b000200c41ad80ab077e00a4462889512a2092c1148238800300e458f80390076005c59a800115f5005e0188039015600a446587ad002e1bdc35d8b22802f00e401e8b230003007401880ab005223144158a0d04ae00e438d803b077e20dc44a88c3073618f43a08037007e000400b403f8e8200a446288a51186187435d903f1b4a446c2e685a30a9212d41ce800a807b00ec01880ab007200a446288a5112a102c57e8afb12a2486448b907a80030a34000814313d2045c042403b80620114055401d806202ac1df802300722b940028ae3051a000456e801d008a2dba00ec0ab0052232c3d688c5114a0e6c205901b2432007483d4039806202ac01488c5114a20dc44a802b081e00e401d8023077e00b45b7805d1c3a1aec35e86b904aa09344948b7f051a00045a58e6513820af440384e10842117c03884c306de06ec1ef403b806202ac01488c5081e013201cc031015600a4462840f009a00c401180ab0052232c3d686f90dee040c462840f0056229444a840b005a2dbc02e89db256500de30f88011b4900d683d903f2036486419b820d09ee1faa018c03115ea00c432e8072806300c4207802e806718f400640318c7a2314014800c805f008c5ba807307e62d1a001c00300b1007e00181aa8033000c8c6401796622ccc5968005166900562138bd0801b003411d819e801b0034039400f80462daa006c0ab1a8e02ac7ae8bc68017002c008800c8017002c006cf851f060fcc611400b801a003c3138015069a009c0054015801a003c61e802316f63e047c1800b07ca2c9c00b8d67002a003c0068019005a2f6200cc00d001e0e5461e4017801a003c7ce4015802a35ba007cf81001602ac1df8060801b002c006817d005500360078f81001609ac31e80231f060f9433c8b7d165235dc00680159682231441b8efb1e560d9a007c02b1f023e0c005802307ca1e5492c8b6f006e3102006cc430cf230f2005cceb0b962aea003c0030eda3c5c896921f06e218c43ad839f002a1cdc2ad841900ae0ba49724003800e003c00180070016023400c800d0e321ce438f82b5095219dc1518f131e02160400b400f800e002c0468019001a1ce4007855f056a12a433b82a31e263c0400bc08b0c81003e00382b500c5002e00b800b00321cec0078f0109121f72007c007005e3c24006801f0016006439d87190e721df40078eff055a0a8c01880391bc100c675180070546000411981850abe01940b58e30805f002c00c848d09263c040078efe803f006400387770e722e64660855f0b0e018a00cc007056a3c3200bc2b5000d003600382b5001a00aa007c0070e764b7a006c4d1000e12c42868007021a150437e8f091e1a003c0068f00801f001c5f684a91dfe124c005400d891a1a0c0054007801a1a0c003400d8032001c017800d0ce221c2006c019000e007c007800b001a125c39d802b000e005c2268e3500323a0c0fe80310dfa3c9c186819101f6145438c855f0bc64a3478d84ff00ea012476182971d4d005e00b87770efa1c2c5f686e8801b00cc6d1800f00160064003873b0e7211346e08489079e370c43880bb0aee1b7400640338066003c0058019000e1cec38c87390efa4b846e084891b861bf401a8bfd097a00e608f800d079d00d600b8db9000e00cc007815b0dfa375418680690032142c38c855f005617f42f585e31b564a3407f818f03fa371c27f80770482022408980351b4d00ce007800b000e005c3bb877d0e16372c24684931b862fb46e0400f9b9e1cec01980171dee002c24a800f1e89007e3388bfc801f03ec00c800f0a2a019c0038719003e3a4437e855f0aee3d4c71f830d031a07f401585fd0bd6178c9468f3d09fe090403b808f1cce044c01ac1d30395007e3388de0800f001c04b400f80161cec00f8034800f003c33b8007005f1cec005802f1b9e00d6798848b0067113478f402f80161cec00f8dc309124b6a00fc00b0e76125c43c4007800e1cec28484a50016007c6d78eb3092e3a9c75584291a1e157c051401f801e1cec252800b0cc21424325801f0a821134084802f0063005c6dc84971dd900be01784971b6603346cd402f9d8603346f7401f802e003c330864b1dee3b340668df702120152007c00f003300ac3bb8612801f007c003802f0e761ce43438485094a003c00b8019006200cc6e08dab1b8636bc50d806d083e36f41508db30466))) (q (ReplayFast.packedGroup 4 0x1400081311bb5001600380230012001401488c510560c948d44005800e020c1258009002a0012004c00900e6001c04380828013001c33c8009000e19b423b83f3185a0ff41fd8eaf1682232c3d686cf118a2294205801b07361d0482a8c950dee243458d8b1d00de188c8e488910d2100260038679000e020c12580050e82248c57a80211859001e000800718fe351c01183f30049001e0008d4716320014613802b001a00a401683bf1df623146a0883706ce07747e58abe800b0a4c0118b750056008c003826b15c200145b8800916de41ec1948333004e01ca004c023000a2dc4003826b15c205f402f833324aa19b402d4007804600045b54005800219e4007400380022e146a340018066000c01488cb0f5a2314452800105b2002467a899f19f230440028cf320f640fc80d9219060e0fcc0054005800a1adc00b4005800248b400086ad0012000c67a8c1119f2001467889a30052231441583f300e6007411c80070496004a00bc0010012000c67a8c1119f2267c01488c321ee232c3d682d907e63b1c37b8fbb0616002e106807a8013000414783eb000600a446587ad118a229416c80170eb6170c005802b0ede04c46e28073003e1c3c1258695049e00bc4a68c31006a30ac3188dff04be0b2401880091cc205dc00c85e700a1) (q (ReplayFast.packedGroup 1 0xe002800707e6000a000c0110012009c000400980220ac47e5800180023d1a003c001190d00160008d5a800730bc000c00104d60012000c0030056) (ReplayFast.packedGroup 0 0xc000844a8007000c1e3802a8007000c000c0010055)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40293 : (runProg 6 (evenMask 217) (s40293,get4 s40293 0) p40293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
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
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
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
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h31 h42 h46 h64 h80 h84 h93 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s40293 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R (R Z7078 u80 80) u108 108),(R u1 Z3 1)⟩,⟨(R u7 Z714 7),Z4702,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u31 Z1566 31),(R Z5519 u93 93),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨Z2459,(R Z6110 u80 80),Z2459,Z2459⟩⟩,⟨⟨(R Z166 u20 20),Z3729,(R Z7568 u28 28),(R Z166 u20 20)⟩,⟨(R Z940 u20 20),Z4962,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1816,(R (R Z5612 u42 42) u106 106),Z1816,Z1816⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z6312 u28 28) u80 80),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4069,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1127,Z5239,Z1127,Z1127⟩,⟨(R u7 Z1995 7),(R Z5726 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2914,(R Z6542 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z544,(R Z4465 u127 127),Z544,Z544⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5416 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2239 u108 108),Z5850,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u126 Z3208 126),(R Z6785 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3546,(R (R Z7192 u28 28) u80 80),(R u65 Z21 65)⟩,⟨Z775,(R Z4812 u127 127),Z775,Z775⟩,⟨(R u1 Z1666 1),(R (R (R Z5542 u42 42) u93 93) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2516 57),Z6172,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z247,Z3789,(R Z7627 u108 108),Z247⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4995,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u116 Z1847 116),Z5644,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2767,Z6360,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4275 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),(R (R Z5275 u42 42) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,(R (R Z5758 u42 42) u106 106),Z2041,Z2041⟩,⟨(R u121 Z2953 121),(R Z6616 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z574,(R (R (R Z4514 u42 42) u102 102) u106 106),Z574,Z574⟩,⟨(R u31 Z1358 31),(R (R Z5433 u42 42) u106 106),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2295,Z5960,Z2295,Z2295⟩,⟨Z3322,(R Z6840 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R Z7283 u108 108),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R Z4856 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1718,(R Z5562 u93 93),Z1718,Z1718⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6220 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),Z3854,(R (R Z7744 u28 28) u108 108),(R u7 Z305 7)⟩,⟨Z1044,(R (R Z5016 u42 42) u106 106),Z1044,Z1044⟩,⟨Z1888,(R (R Z5665 u42 42) u106 106),Z1888,Z1888⟩,⟨Z2830,(R Z6412 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z467,Z4356,Z467,Z467⟩,⟨(R u84 Z1209 84),Z5323,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2079 u102 102),(R (R Z5775 u42 42) u106 106),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z3019 57),Z6664,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z623,(R (R Z4566 u42 42) u106 106),Z623,Z623⟩,⟨Z1426,(R (R Z5464 u42 42) u106 106),Z1426,Z1426⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5998,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3373,Z6875,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R (R Z7446 u28 28) u80 80),(R u65 Z70 65)⟩,⟨(R u84 Z892 84),Z4886,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1782,(R (R Z5585 u93 93) u127 127),Z1782,Z1782⟩,⟨(R u116 Z2649 116),Z6270,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3895,(R Z7829 u108 108),(R u71 Z327 71)⟩,⟨Z1088,(R (R Z5198 u42 42) u106 106),Z1088,Z1088⟩,⟨(R u46 Z1929 46),Z5702,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2855,Z6476,Z2855,Z2855⟩⟩,⟨⟨Z503,(R Z4412 u93 93),Z503,Z503⟩,⟨Z1232,(R (R (R Z5363 u42 42) u102 102) u106 106),Z1232,Z1232⟩,⟨Z2194,Z5800,Z2194,Z2194⟩,⟨Z3071,(R Z6727 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z663,Z4594,Z663,Z663⟩,⟨(R u126 Z1539 126),(R Z5498 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2427,(R Z6042 u80 80),Z2427,Z2427⟩,⟨Z3424,(R Z6961 u28 28),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3501,Z7088,(R u1 Z7 1)⟩,⟨(R u31 (R u7 Z722 7) 31),Z4716,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u31 Z1578 31),(R Z5524 u93 93),(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨Z2472,Z6120,Z2472,Z2472⟩⟩,⟨⟨Z185,Z3753,(R Z7591 u28 28),Z185⟩,⟨(R u84 Z945 84),(R Z4971 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1820,(R (R (R Z5616 u42 42) u106 106) u127 127),Z1820,Z1820⟩,⟨Z2719,(R Z6324 u80 80),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z364 71),Z4114,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),(R (R Z5248 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),(R (R Z5731 u102 102) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z2923 116),(R Z6550 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z548,(R (R Z4473 u42 42) u106 106),Z548,Z548⟩,⟨Z1322,(R (R (R Z5421 u42 42) u93 93) u106 106),Z1322,Z1322⟩,⟨Z2248,(R Z5861 u127 127),Z2248,Z2248⟩,⟨(R (R Z3232 u61 61) u64 64),Z6799,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3563,(R Z7217 u28 28),(R u65 Z26 65)⟩,⟨Z781,(R Z4818 u93 93),Z781,Z781⟩,⟨(R u65 Z1689 65),(R (R (R Z5546 u42 42) u93 93) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z6184,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z269,Z3806,(R Z7674 u108 108),Z269⟩,⟨(R u84 Z1010 84),(R Z5001 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u116 Z1854 116),Z5648,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u126 Z2800 126),Z6372,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4309 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,Z5289,Z1182,Z1182⟩,⟨Z2049,(R (R Z5762 u42 42) u106 106),Z2049,Z2049⟩,⟨(R u121 Z2957 121),Z6628,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4542 u102 102),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1381,Z5438,Z1381,Z1381⟩,⟨(R u46 Z2302 46),Z5968,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3327,(R (R Z6844 u28 28) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R Z7322 u28 28),(R u1 Z42 1)⟩,⟨Z859,(R (R Z4862 u42 42) u106 106),Z859,Z859⟩,⟨Z1741,(R Z5567 u93 93),Z1741,Z1741⟩,⟨Z2611,(R Z6236 u80 80),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z314 7),Z3861,(R Z7751 u28 28),(R u7 Z314 7)⟩,⟨Z1053,(R (R (R Z5020 u42 42) u106 106) u127 127),Z1053,Z1053⟩,⟨Z1897,(R (R Z5669 u42 42) u106 106),Z1897,Z1897⟩,⟨Z2836,Z6428,Z2836,Z2836⟩⟩,⟨⟨Z478,(R Z4374 u93 93),Z478,Z478⟩,⟨(R u84 Z1215 84),(R Z5337 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2083,(R (R Z5779 u42 42) u106 106),Z2083,Z2083⟩,⟨(R u57 Z3029 57),Z6678,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4570 u42 42) u106 106),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1430,(R (R Z5468 u42 42) u106 106),Z1430,Z1430⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6008,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3380,Z6887,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3689,(R (R Z7452 u28 28) u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z901 84),(R Z4926 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1790,Z5593,Z1790,Z1790⟩,⟨Z2665,(R Z6280 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z331 71),Z3974,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1103,Z5209,Z1103,Z1103⟩,⟨Z1937,(R (R (R Z5708 u42 42) u102 102) u106 106),Z1937,Z1937⟩,⟨(R Z2873 u127 127),(R Z6494 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z517,(R Z4427 u102 102),Z517,Z517⟩,⟨(R u57 Z1244 57),(R (R Z5375 u42 42) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2207,Z5818,Z2207,Z2207⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6740,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z683,Z4624,Z683,Z683⟩,⟨(R u126 Z1545 126),(R Z5505 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2432,Z6056,Z2432,Z2432⟩,⟨Z3437,(R (R Z6997 u28 28) u108 108),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3517,(R Z7108 u28 28),(R u1 Z13 1)⟩,⟨(R u71 Z746 71),(R Z4730 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1653 u80 80) u95 95),(R (R (R (R Z5532 u42 42) u93 93) u102 102) u106 106),(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z6130 u28 28),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3763,(R Z7596 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z997 84),Z4982,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1827,Z5628,Z1827,Z1827⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6334 u80 80) u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z386 u80 80),Z4234,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R Z5267 u102 102) u127 127),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u71 Z2018 71),(R (R Z5737 u102 102) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),(R Z6560 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z555,Z4486,Z555,Z555⟩,⟨Z1336,(R Z5425 u93 93),Z1336,Z1336⟩,⟨Z2252,(R Z5868 u127 127),Z2252,Z2252⟩,⟨(R u126 Z3304 126),Z6811,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3570,(R (R Z7253 u28 28) u108 108),(R u65 Z30 65)⟩,⟨Z811,Z4830,Z811,Z811⟩,⟨(R u65 Z1698 65),(R (R (R (R Z5550 u42 42) u93 93) u106 106) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2544 121),(R Z6194 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z290,Z3825,Z7713,Z290⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5007 u102 102),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u116 Z1863 116),(R (R (R Z5653 u42 42) u102 102) u106 106),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 Z2813 126),Z6384,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4319,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1196,Z5303,Z1196,Z1196⟩,⟨Z2055,(R (R (R Z5767 u42 42) u106 106) u127 127),Z2055,Z2055⟩,⟨(R u121 Z2961 121),(R Z6638 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z4554 u42 42) u106 106),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1391,(R Z5442 u127 127),Z1391,Z1391⟩,⟨Z2334,Z5976,Z2334,Z2334⟩,⟨Z3341,Z6858,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R Z7373 u108 108),(R u65 Z62 65)⟩,⟨Z881,(R (R Z4866 u42 42) u106 106),Z881,Z881⟩,⟨(R Z1761 u102 102),(R (R Z5576 u93 93) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2634 u52 52),Z6244,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z318 71),Z3866,(R (R Z7763 u28 28) u108 108),(R u71 Z318 71)⟩,⟨Z1072,Z5031,Z1072,Z1072⟩,⟨(R Z1919 u102 102),Z5678,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2842,Z6440,Z2842,Z2842⟩⟩,⟨⟨(R Z488 u106 106),(R (R (R Z4384 u42 42) u93 93) u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u84 Z1221 84),(R (R Z5342 u42 42) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2105 u42 42),(R (R Z5783 u42 42) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u57 Z3033 57),(R Z6692 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4578 u42 42) u106 106),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u84 Z1434 84),(R (R (R Z5472 u42 42) u106 106) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2404,(R Z6016 u108 108),Z2404,Z2404⟩,⟨Z3386,Z6910,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3696,(R (R Z7479 u80 80) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z906 84),Z4940,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1796,(R Z5599 u102 102),Z1796,Z1796⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6294 u80 80),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4010 u42 42) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1112,(R Z5222 u93 93),Z1112,Z1112⟩,⟨Z1977,(R (R (R Z5712 u42 42) u102 102) u106 106),Z1977,Z1977⟩,⟨(R Z2877 u127 127),Z6508,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z525,Z4437,Z525,Z525⟩,⟨(R u121 Z1265 121),(R (R Z5379 u42 42) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2226,Z5828,Z2226,Z2226⟩,⟨(R u126 Z3195 126),Z6753,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4666,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u31 Z1556 31),(R (R Z5510 u93 93) u102 102),(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨(R Z2448 u127 127),Z6076,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3446,Z7040,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3524,(R (R Z7133 u28 28) u108 108),(R u1 Z17 1)⟩,⟨Z764,(R Z4799 u93 93),Z764,Z764⟩,⟨(R (R Z1657 u80 80) u95 95),(R (R Z5537 u93 93) u102 102),(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,⟨Z2507,Z6152,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3780,Z7613,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1001 84),(R Z4990 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1836,Z5639,Z1836,Z1836⟩,⟨Z2757,(R Z6348 u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z396 1),Z4248,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R Z5271 u42 42) u106 106),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u71 Z2023 71),(R (R Z5754 u42 42) u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2949 121),Z6604,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z564,Z4502,Z564,Z564⟩,⟨Z1340,(R Z5429 u93 93),Z1340,Z1340⟩,⟨Z2262,(R Z5872 u127 127),Z2262,Z2262⟩,⟨Z3317,Z6831,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3609,(R Z7268 u108 108),(R u65 Z34 65)⟩,⟨(R u1 Z830 1),Z4842,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1704 65),(R (R Z5558 u93 93) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),Z6208,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z297 u102 102),Z3829,(R Z7727 u108 108),(R Z297 u102 102)⟩,⟨Z1023,(R (R Z5012 u42 42) u106 106),Z1023,Z1023⟩,⟨Z1874,(R Z5661 u102 102),Z1874,Z1874⟩,⟨Z2826,Z6404,Z2826,Z2826⟩⟩,⟨⟨Z452,(R (R Z4330 u42 42) u106 106),Z452,Z452⟩,⟨(R Z1203 u20 20),Z5315,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2074,(R (R Z5771 u42 42) u106 106),Z2074,Z2074⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6654,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z615,(R (R Z4561 u42 42) u106 106),Z615,Z615⟩,⟨(R u84 Z1422 84),(R Z5455 u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2344 u110 110),Z5986,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3355,(R Z6865 u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R (R Z7419 u80 80) u108 108),(R u65 Z66 65)⟩,⟨(R Z885 u20 20),Z4874,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1765,(R (R Z5580 u93 93) u127 127),Z1765,Z1765⟩,⟨(R u116 Z2644 116),(R Z6256 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3881,(R Z7808 u108 108),(R u71 Z322 71)⟩,⟨Z1076,(R Z5041 u127 127),Z1076,Z1076⟩,⟨Z1923,(R Z5697 u127 127),Z1923,Z1923⟩,⟨Z2850,(R Z6456 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R Z492 u106 106),(R Z4402 u93 93),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u84 Z1225 84),(R (R Z5353 u42 42) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2126 121),(R (R (R Z5787 u42 42) u106 106) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3058 121),Z6713,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4583 u42 42) u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u84 Z1440 84),Z5482,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2420,Z6032,Z2420,Z2420⟩,⟨Z3413,(R (R Z6936 u28 28) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3716,(R (R Z7527 u28 28) u108 108),(R Z162 u20 20)⟩,⟨Z917,Z4947,Z917,Z917⟩,⟨Z1808,(R (R Z5608 u42 42) u106 106),Z1808,Z1808⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6304 u80 80),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4038,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1123,(R Z5229 u93 93),Z1123,Z1123⟩,⟨(R u7 Z1987 7),(R (R (R (R Z5716 u42 42) u102 102) u106 106) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6520 u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z538,Z4453,Z538,Z538⟩,⟨(R u121 Z1277 121),(R Z5389 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2234,(R Z5834 u127 127),Z2234,Z2234⟩,⟨(R u126 Z3201 126),Z6759,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z705,Z4688,Z705,Z705⟩,⟨(R u31 Z1560 31),(R Z5515 u93 93),(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨(R Z2452 u127 127),Z6092,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3471,(R Z7058 u28 28),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,Z7082,(R u1 Z4 1)⟩,⟨(R u7 Z716 7),(R Z4706 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u31 Z1568 31),(R (R Z5520 u93 93) u127 127),(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨Z2461,(R Z6112 u80 80),Z2461,Z2461⟩⟩,⟨⟨(R u84 Z181 84),Z3732,(R Z7578 u28 28),(R u84 Z181 84)⟩,⟨(R Z941 u20 20),(R Z4965 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1817,(R (R Z5613 u42 42) u106 106),Z1817,Z1817⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6318 u80 80),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4071,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1128,Z5241,Z1128,Z1128⟩,⟨(R u7 Z1996 7),(R Z5727 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z2916 116),(R Z6544 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z545,(R Z4466 u127 127),Z545,Z545⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5418 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2240 u108 108),(R Z5856 u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6786 u80 80),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3547,(R Z7195 u80 80),(R u65 Z22 65)⟩,⟨Z777,(R Z4813 u93 93),Z777,Z777⟩,⟨(R u1 Z1668 1),(R (R (R Z5543 u42 42) u93 93) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2518 57),(R Z6174 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z259,Z3801,(R Z7629 u108 108),Z259⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4996,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1848,Z5645,Z1848,Z1848⟩,⟨Z2769,(R Z6362 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4276 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5276 u42 42) u106 106) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2042,(R (R Z5759 u42 42) u106 106),Z2042,Z2042⟩,⟨(R u121 Z2954 121),Z6618,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z575,(R (R (R Z4516 u42 42) u102 102) u106 106),Z575,Z575⟩,⟨(R u31 Z1360 31),Z5434,(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨(R u46 Z2297 46),Z5962,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3323,(R Z6841 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R Z7289 u108 108),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R (R Z4859 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,(R Z5563 u93 93),Z1724,Z1724⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6224,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),Z3858,(R Z7747 u28 28),(R u7 Z306 7)⟩,⟨Z1046,(R (R Z5017 u42 42) u106 106),Z1046,Z1046⟩,⟨Z1893,(R (R Z5666 u42 42) u106 106),Z1893,Z1893⟩,⟨Z2832,Z6418,Z2832,Z2832⟩⟩,⟨⟨Z469,Z4362,Z469,Z469⟩,⟨Z1210,(R Z5326 u127 127),Z1210,Z1210⟩,⟨(R Z2080 u102 102),(R (R Z5776 u42 42) u106 106),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z3020 57),Z6672,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z625,(R (R Z4567 u42 42) u106 106),Z625,Z625⟩,⟨Z1427,(R (R Z5465 u42 42) u106 106),Z1427,Z1427⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6002,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3375,(R Z6878 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3663,(R (R Z7447 u28 28) u80 80),(R u65 Z71 65)⟩,⟨(R u84 Z894 84),Z4887,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1787,(R (R Z5586 u93 93) u127 127),Z1787,Z1787⟩,⟨Z2651,Z6272,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z328 71),Z3923,(R Z7843 u108 108),(R u71 Z328 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5203,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1931,(R Z5704 u127 127),Z1931,Z1931⟩,⟨Z2863,(R Z6480 u108 108),Z2863,Z2863⟩⟩,⟨⟨Z509,(R Z4416 u93 93),Z509,Z509⟩,⟨Z1235,(R Z5364 u102 102),Z1235,Z1235⟩,⟨Z2196,(R Z5801 u127 127),Z2196,Z2196⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6734,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z665 46),Z4595,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u126 Z1541 126),Z5500,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2428,(R Z6044 u80 80),Z2428,Z2428⟩,⟨Z3425,Z6964,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3503,(R Z7091 u108 108),(R u1 Z9 1)⟩,⟨(R u7 Z723 7),(R Z4718 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,(R Z5525 u93 93),Z1606,Z1606⟩,⟨(R Z2479 u64 64),Z6124,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u84 Z186 84),Z3754,(R Z7592 u28 28),(R u84 Z186 84)⟩,⟨(R u84 Z948 84),Z4979,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1822,(R Z5624 u127 127),Z1822,Z1822⟩,⟨Z2735,(R Z6328 u80 80),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z366 71),(R Z4119 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R (R Z5258 u42 42) u102 102) u106 106),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u71 Z2012 71),(R Z5732 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2928,(R Z6552 u28 28),Z2928,Z2928⟩⟩,⟨⟨Z550,(R (R Z4474 u42 42) u106 106),Z550,Z550⟩,⟨Z1326,(R Z5422 u93 93),Z1326,Z1326⟩,⟨Z2249,Z5864,Z2249,Z2249⟩,⟨(R u126 Z3301 126),(R Z6802 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3564,(R Z7223 u108 108),(R u65 Z27 65)⟩,⟨Z782,(R Z4821 u93 93),Z782,Z782⟩,⟨(R u65 Z1692 65),(R (R (R Z5547 u42 42) u93 93) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2538 121),Z6188,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z270,Z3818,(R (R Z7693 u28 28) u108 108),Z270⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R (R Z5002 u42 42) u102 102) u106 106),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 Z1856 116),(R Z5649 u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u126 Z2803 126),Z6374,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4313 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1184,(R Z5297 u127 127),Z1184,Z1184⟩,⟨Z2052,(R (R Z5763 u42 42) u106 106),Z2052,Z2052⟩,⟨(R u121 Z2958 121),Z6632,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4544 u102 102),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R Z1388 u95 95),Z5439,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u46 Z2304 46),(R Z5970 u80 80),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3328,(R Z6845 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,Z7337,(R u1 Z43 1)⟩,⟨Z864,(R (R Z4863 u42 42) u106 106),Z864,Z864⟩,⟨Z1754,(R (R Z5571 u93 93) u127 127),Z1754,Z1754⟩,⟨Z2613,Z6238,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z315 7),Z3862,(R Z7753 u28 28),(R u7 Z315 7)⟩,⟨Z1056,Z5021,Z1056,Z1056⟩,⟨Z1908,(R (R Z5670 u42 42) u106 106),Z1908,Z1908⟩,⟨Z2837,Z6432,Z2837,Z2837⟩⟩,⟨⟨Z480,(R (R Z4379 u93 93) u102 102),Z480,Z480⟩,⟨Z1217,(R (R Z5339 u93 93) u127 127),Z1217,Z1217⟩,⟨(R u57 Z2095 57),(R (R Z5780 u42 42) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3030 57),Z6680,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z647,(R (R Z4571 u42 42) u106 106),Z647,Z647⟩,⟨(R u84 Z1431 84),(R (R Z5469 u42 42) u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6010,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3382,Z6890,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3690,(R Z7461 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z903 84),(R (R Z4927 u42 42) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1791,Z5594,Z1791,Z1791⟩,⟨(R u116 Z2693 116),Z6284,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3997,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1105,(R (R Z5212 u42 42) u106 106),Z1105,Z1105⟩,⟨(R u46 Z1939 46),(R (R (R Z5709 u42 42) u102 102) u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2874,(R Z6496 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z518,(R (R Z4429 u42 42) u106 106),Z518,Z518⟩,⟨(R u57 Z1245 57),(R (R Z5376 u42 42) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2210,Z5819,Z2210,Z2210⟩,⟨(R Z3120 u108 108),Z6741,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z684,Z4630,Z684,Z684⟩,⟨(R u126 Z1546 126),(R Z5507 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2434,Z6060,Z2434,Z2434⟩,⟨Z3441,(R Z7018 u108 108),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3519,Z7112,(R u1 Z14 1)⟩,⟨(R u71 Z749 71),(R (R Z4741 u42 42) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1654 u95 95),(R (R Z5533 u93 93) u102 102),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z6132 u28 28),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3775,Z7605,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),Z4983,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1829,Z5629,Z1829,Z1829⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6336 u80 80) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z387,Z4236,Z387,Z387⟩,⟨(R u7 Z1145 7),(R (R Z5268 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),(R (R Z5742 u102 102) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),(R Z6566 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z557,Z4490,Z557,Z557⟩,⟨Z1337,(R Z5426 u93 93),Z1337,Z1337⟩,⟨Z2259,Z5869,Z2259,Z2259⟩,⟨(R u126 Z3305 126),Z6813,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R Z7254 u28 28),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R Z4837 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R Z5551 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),(R Z6196 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z294,Z3826,(R Z7714 u108 108),Z294⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5009 u102 102),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1866 u108 108),(R Z5655 u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 Z2816 126),(R Z6386 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z440,Z4322,Z440,Z440⟩,⟨Z1197,Z5307,Z1197,Z1197⟩,⟨Z2061,(R (R Z5768 u42 42) u106 106),Z2061,Z2061⟩,⟨(R u121 Z2962 121),(R Z6640 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z4555 u42 42) u106 106),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R Z1392 u95 95),(R (R Z5444 u42 42) u106 106),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2336,Z5978,Z2336,Z2336⟩,⟨Z3351,(R Z6859 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R (R Z7413 u28 28) u80 80),(R u65 Z63 65)⟩,⟨Z882,(R (R (R Z4867 u42 42) u106 106) u127 127),Z882,Z882⟩,⟨(R Z1762 u106 106),(R Z5577 u93 93),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2635 u52 52),Z6248,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z319 71),Z3868,(R (R Z7765 u28 28) u108 108),(R u71 Z319 71)⟩,⟨(R Z1073 u93 93),Z5033,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z1920 u102 102),(R Z5686 u127 127),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2843,Z6448,Z2843,Z2843⟩⟩,⟨⟨(R Z489 u106 106),(R Z4388 u93 93),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1222,Z5348,Z1222,Z1222⟩,⟨(R u121 Z2121 121),(R (R Z5784 u42 42) u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3046 121),(R Z6698 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z652,(R (R Z4579 u42 42) u106 106),Z652,Z652⟩,⟨(R u84 Z1435 84),Z5473,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2407,Z6020,Z2407,Z2407⟩,⟨Z3388,Z6920,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3699,(R (R Z7485 u80 80) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z908,(R (R Z4942 u42 42) u106 106),Z908,Z908⟩,⟨Z1797,(R Z5600 u102 102),Z1797,Z1797⟩,⟨(R u116 Z2700 116),(R Z6296 u80 80),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4012 u42 42) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1114,(R (R Z5224 u93 93) u102 102),Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R (R (R Z5713 u42 42) u102 102) u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2878,Z6512,Z2878,Z2878⟩⟩,⟨⟨Z526,Z4441,Z526,Z526⟩,⟨(R u121 Z1270 121),(R (R Z5380 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2228,Z5829,Z2228,Z2228⟩,⟨(R u126 Z3197 126),(R Z6754 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z4674,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u31 Z1557 31),(R (R (R Z5511 u42 42) u93 93) u106 106),(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨Z2449,Z6080,Z2449,Z2449⟩,⟨Z3449,(R Z7043 u28 28),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,Z7145,(R u1 Z18 1)⟩,⟨Z770,Z4800,Z770,Z770⟩,⟨(R Z1658 u80 80),(R (R Z5538 u93 93) u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2509 57),(R Z6154 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3783,(R Z7614 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1002 84),(R Z4991 u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1839 u52 52),Z5640,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2758,Z6352,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z398 1),Z4265,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),(R (R Z5272 u42 42) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2024,(R (R Z5755 u42 42) u106 106),Z2024,Z2024⟩,⟨(R u121 Z2950 121),Z6606,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z569 u28 28),Z4506,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1341,(R (R Z5430 u93 93) u127 127),Z1341,Z1341⟩,⟨(R Z2263 u42 42),Z5954,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3318,Z6832,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3610,Z7273,Z35⟩,⟨(R u65 Z840 65),Z4847,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,(R Z5559 u93 93),Z1706,Z1706⟩,⟨Z2556,Z6212,Z2556,Z2556⟩⟩,⟨⟨(R Z298 u102 102),Z3830,(R Z7729 u108 108),(R Z298 u102 102)⟩,⟨Z1027,(R (R Z5013 u42 42) u106 106),Z1027,Z1027⟩,⟨Z1876,(R (R Z5662 u102 102) u127 127),Z1876,Z1876⟩,⟨Z2827,Z6406,Z2827,Z2827⟩⟩,⟨⟨Z454,(R (R Z4332 u42 42) u106 106),Z454,Z454⟩,⟨(R Z1205 u20 20),(R (R Z5317 u42 42) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2076,(R (R Z5772 u42 42) u106 106),Z2076,Z2076⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6656,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z618,(R (R Z4562 u42 42) u106 106),Z618,Z618⟩,⟨Z1423,(R Z5456 u102 102),Z1423,Z1423⟩,⟨(R Z2345 u110 110),Z5988,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3357,Z6866,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3653,(R Z7428 u80 80),(R u65 Z67 65)⟩,⟨(R Z887 u20 20),(R Z4875 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1771,(R Z5581 u93 93),Z1771,Z1771⟩,⟨(R u116 Z2645 116),Z6262,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3883,(R Z7814 u108 108),(R u71 Z324 71)⟩,⟨Z1077,(R Z5046 u127 127),Z1077,Z1077⟩,⟨Z1925,Z5698,Z1925,Z1925⟩,⟨Z2851,Z6464,Z2851,Z2851⟩⟩,⟨⟨Z493,(R Z4405 u93 93),Z493,Z493⟩,⟨(R u84 Z1226 84),Z5356,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2128 121),(R (R (R Z5788 u42 42) u106 106) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),(R Z6716 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z657,(R (R (R Z4586 u42 42) u106 106) u127 127),Z657,Z657⟩,⟨Z1443,Z5483,Z1443,Z1443⟩,⟨Z2423,Z6036,Z2423,Z2423⟩,⟨Z3415,(R Z6939 u80 80),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z163,Z3725,Z7547,Z163⟩,⟨Z932,Z4953,Z932,Z932⟩,⟨Z1813,(R (R Z5609 u42 42) u106 106),Z1813,Z1813⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6306 u80 80),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4042,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1124,(R Z5231 u93 93),Z1124,Z1124⟩,⟨(R u7 Z1990 7),(R Z5717 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6524,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z540,Z4455,Z540,Z540⟩,⟨(R Z1282 u93 93),Z5391,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2236 u108 108),(R Z5836 u127 127),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 Z3203 126),(R Z6760 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4694,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u31 Z1562 31),(R Z5516 u93 93),(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨(R Z2453 u127 127),Z6100,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3472,(R Z7064 u108 108),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,Z7084,(R u1 Z5 1)⟩,⟨(R u31 (R u7 Z719 7) 31),(R Z4707 u127 127),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u31 Z1574 31),(R (R Z5521 u93 93) u102 102),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2463,Z6114,Z2463,Z2463⟩⟩,⟨⟨(R u84 Z183 84),Z3750,(R Z7589 u28 28),(R u84 Z183 84)⟩,⟨(R Z942 u20 20),(R (R Z4968 u93 93) u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1818,(R (R Z5614 u42 42) u106 106),Z1818,Z1818⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6320 u80 80),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4082 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1129,Z5243,Z1129,Z1129⟩,⟨(R u7 Z1997 7),(R Z5728 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2917 116),(R Z6546 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z546,(R Z4467 u127 127),Z546,Z546⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5419 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2241,Z5857,Z2241,Z2241⟩,⟨(R u31 Z3229 31),(R Z6788 u80 80),(R u31 Z3229 31),(R u31 Z3229 31)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3548,(R (R Z7198 u80 80) u108 108),(R u65 Z23 65)⟩,⟨Z779,(R (R (R Z4816 u42 42) u93 93) u106 106),Z779,Z779⟩,⟨(R u1 Z1672 1),(R (R (R Z5544 u42 42) u93 93) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),(R Z6176 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z267,Z3803,(R (R Z7648 u28 28) u108 108),Z267⟩,⟨(R u84 Z1008 84),Z4998,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 Z1850 116),(R Z5646 u127 127),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2770,(R Z6364 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z421 65),Z4306,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),Z5285,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2044,(R (R (R Z5760 u42 42) u106 106) u127 127),Z2044,Z2044⟩,⟨(R u121 Z2955 121),Z6620,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z580,(R Z4524 u102 102),Z580,Z580⟩,⟨(R Z1365 u28 28),Z5435,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2299 46),Z5964,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3325,(R Z6842 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R Z7300 u80 80),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R (R Z4860 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1734 u42 42),(R (R Z5565 u93 93) u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6232,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z308 7),Z3859,(R Z7749 u28 28),(R u7 Z308 7)⟩,⟨Z1047,(R (R Z5018 u42 42) u106 106),Z1047,Z1047⟩,⟨Z1894,(R (R Z5667 u42 42) u106 106),Z1894,Z1894⟩,⟨Z2833,Z6422,Z2833,Z2833⟩⟩,⟨⟨Z472,(R Z4367 u127 127),Z472,Z472⟩,⟨Z1212,(R Z5327 u93 93),Z1212,Z1212⟩,⟨Z2081,(R (R Z5777 u42 42) u106 106),Z2081,Z2081⟩,⟨(R u57 Z3021 57),(R Z6674 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z629,(R (R Z4568 u42 42) u106 106),Z629,Z629⟩,⟨(R u84 Z1428 84),(R (R Z5466 u42 42) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6004,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3376,(R Z6880 u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z88,Z3665,(R (R Z7448 u28 28) u80 80),Z88⟩,⟨Z895,(R Z4888 u127 127),Z895,Z895⟩,⟨Z1788,(R Z5587 u102 102),Z1788,Z1788⟩,⟨Z2656,Z6276,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z329 71),Z3939,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5207 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u46 Z1933 46),Z5705,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2864,Z6484,Z2864,Z2864⟩⟩,⟨⟨Z514,Z4421,Z514,Z514⟩,⟨(R u57 Z1239 57),(R (R Z5372 u102 102) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,(R Z5810 u127 127),Z2198,Z2198⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6735,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z667 46),Z4603,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u126 Z1542 126),(R Z5502 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2429,Z6048,Z2429,Z2429⟩,⟨Z3427,Z6976,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3505,(R Z7097 u28 28),(R u1 Z11 1)⟩,⟨(R u31 (R u7 Z725 7) 31),(R Z4720 u127 127),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u31 Z1614 31),(R Z5529 u93 93),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2488,Z6126,Z2488,Z2488⟩⟩,⟨⟨(R u84 Z187 84),Z3756,(R (R Z7593 u28 28) u108 108),(R u84 Z187 84)⟩,⟨(R u84 Z952 84),(R Z4980 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1823,Z5625,Z1823,Z1823⟩,⟨Z2738,(R Z6330 u80 80),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4213 u42 42) u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),(R Z5260 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),(R Z5734 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),(R (R Z6554 u28 28) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z551,Z4478,Z551,Z551⟩,⟨Z1328,(R Z5423 u93 93),Z1328,Z1328⟩,⟨Z2250,(R Z5865 u127 127),Z2250,Z2250⟩,⟨(R u126 Z3302 126),(R Z6808 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3566,(R Z7244 u108 108),(R u65 Z28 65)⟩,⟨Z783,(R (R Z4825 u93 93) u127 127),Z783,Z783⟩,⟨(R u65 Z1694 65),(R (R (R Z5548 u42 42) u93 93) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z6190,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z271,Z3823,Z7705,Z271⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5003 u102 102),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1857,(R Z5651 u127 127),Z1857,Z1857⟩,⟨(R u126 Z2807 126),Z6376,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4316 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1186,Z5299,Z1186,Z1186⟩,⟨Z2053,(R (R Z5765 u42 42) u106 106),Z2053,Z2053⟩,⟨(R u121 Z2959 121),Z6634,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z4551 u102 102) u127 127),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R Z1389 u95 95),Z5440,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2310,(R Z5972 u80 80),Z2310,Z2310⟩,⟨Z3335,(R Z6847 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,Z7342,(R u1 Z44 1)⟩,⟨Z871,(R (R Z4864 u42 42) u106 106),Z871,Z871⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5572 u93 93),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2629,Z6240,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z316 7),Z3863,(R (R Z7759 u28 28) u108 108),(R u7 Z316 7)⟩,⟨Z1062,Z5025,Z1062,Z1062⟩,⟨Z1911,(R (R (R Z5671 u42 42) u106 106) u127 127),Z1911,Z1911⟩,⟨Z2838,(R Z6434 u108 108),Z2838,Z2838⟩⟩,⟨⟨Z483,(R (R (R Z4381 u42 42) u93 93) u106 106),Z483,Z483⟩,⟨(R u84 Z1219 84),Z5340,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2097 57),(R (R Z5781 u42 42) u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3031 57),Z6688,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4572 u42 42) u106 106),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1432,(R (R Z5470 u42 42) u106 106),Z1432,Z1432⟩,⟨Z2401,Z6012,Z2401,Z2401⟩,⟨Z3384,(R Z6891 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3691,(R (R Z7464 u80 80) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z904 84),Z4929,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1792,(R Z5597 u127 127),Z1792,Z1792⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6290,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4002,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1106,Z5218,Z1106,Z1106⟩,⟨(R u46 Z1942 46),(R (R (R Z5710 u42 42) u102 102) u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R Z2875 u127 127),Z6502,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z519,(R (R Z4430 u42 42) u106 106),Z519,Z519⟩,⟨(R u57 Z1248 57),(R (R Z5377 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,(R Z5822 u127 127),Z2212,Z2212⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6744 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z695,(R Z4646 u127 127),Z695,Z695⟩,⟨(R u31 Z1554 31),(R Z5508 u127 127),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2438,(R Z6062 u28 28),Z2438,Z2438⟩,⟨Z3443,(R Z7027 u108 108),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3521,(R Z7129 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z754 u80 80) u95 95),(R (R Z4774 u42 42) u106 106),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨(R (R Z1655 u80 80) u95 95),(R (R Z5534 u93 93) u102 102),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6144,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3776,Z7607,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z999 84),Z4985,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1831,(R Z5631 u127 127),Z1831,Z1831⟩,⟨Z2746,(R Z6338 u80 80),Z2746,Z2746⟩⟩,⟨⟨(R u1 Z389 1),Z4240,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z5269 u42 42) u106 106),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u71 Z2021 71),(R Z5750 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2947 57),(R Z6568 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z559,Z4494,Z559,Z559⟩,⟨Z1338,(R Z5427 u93 93),Z1338,Z1338⟩,⟨Z2260,(R Z5870 u127 127),Z2260,Z2260⟩,⟨(R u126 Z3306 126),(R Z6814 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R Z7256 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R (R Z4839 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),(R Z5552 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z6202,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z295 u102 102),Z3827,Z7715,(R Z295 u102 102)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5010 u102 102),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1871,(R Z5656 u102 102),Z1871,Z1871⟩,⟨(R Z2821 u102 102),Z6392,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z443,(R Z4326 u102 102),Z443,Z443⟩,⟨Z1198,(R Z5309 u127 127),Z1198,Z1198⟩,⟨Z2064,(R (R Z5769 u42 42) u106 106),Z2064,Z2064⟩,⟨(R u121 Z2963 121),Z6644,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z599,(R (R Z4556 u42 42) u106 106),Z599,Z599⟩,⟨(R Z1393 u95 95),(R Z5453 u127 127),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2339,Z5980,Z2339,Z2339⟩,⟨Z3352,Z6862,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,(R Z7416 u80 80),(R u65 Z64 65)⟩,⟨Z883,Z4868,Z883,Z883⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5578 u93 93),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2638 u52 52),Z6250,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z320 71),Z3875,Z7798,(R u71 Z320 71)⟩,⟨(R Z1074 u93 93),(R Z5035 u127 127),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z1921 u102 102),Z5691,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2848,Z6452,Z2848,Z2848⟩⟩,⟨⟨(R Z490 u106 106),(R Z4390 u93 93),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1223,(R Z5351 u127 127),Z1223,Z1223⟩,⟨(R u121 Z2123 121),(R (R (R Z5785 u42 42) u106 106) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3047 121),(R Z6700 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z653,(R (R Z4581 u42 42) u106 106),Z653,Z653⟩,⟨(R u84 Z1437 84),Z5476,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2409,Z6026,Z2409,Z2409⟩,⟨Z3390,Z6925,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3703,(R Z7491 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z910,Z4943,Z910,Z910⟩,⟨Z1799,(R Z5601 u102 102),Z1799,Z1799⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6298 u80 80),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4014,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1118,(R (R (R Z5225 u42 42) u93 93) u106 106),Z1118,Z1118⟩,⟨(R u7 Z1984 7),(R (R (R Z5714 u42 42) u102 102) u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2888,Z6516,Z2888,Z2888⟩⟩,⟨⟨Z529,Z4443,Z529,Z529⟩,⟨(R u121 Z1271 121),(R (R (R Z5381 u42 42) u106 106) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,(R Z5831 u127 127),Z2230,Z2230⟩,⟨(R u126 Z3199 126),Z6756,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z703 u110 110),Z4684,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u31 Z1558 31),(R Z5513 u93 93),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R Z2450 u127 127),Z6084,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3469,Z7046,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3530,(R Z7148 u108 108),(R u65 Z19 65)⟩,⟨Z771,(R (R Z4803 u42 42) u106 106),Z771,Z771⟩,⟨Z1659,(R (R Z5539 u93 93) u102 102),Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z6160,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3784,Z7615,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z4992 u42 42) u106 106),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1842 u52 52),(R Z5642 u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2761,Z6356,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z404 1),(R Z4270 u102 102),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1161 71),(R (R Z5273 u42 42) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,(R (R Z5756 u42 42) u106 106),Z2030,Z2030⟩,⟨(R u121 Z2951 121),Z6610,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4510 u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u31 Z1353 31),Z5431,(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R Z2264 u42 42),Z5956,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3319,Z6834,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R Z7274 u108 108),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4849 u42 42) u102 102) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R Z5560 u93 93),Z1712,Z1712⟩,⟨Z2560,Z6216,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z302 7),Z3833,(R Z7741 u28 28),(R u7 Z302 7)⟩,⟨Z1032,(R (R Z5014 u42 42) u106 106),Z1032,Z1032⟩,⟨Z1879,(R (R Z5663 u42 42) u106 106),Z1879,Z1879⟩,⟨Z2828,Z6408,Z2828,Z2828⟩⟩,⟨⟨(R Z462 u42 42),Z4340,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1206,Z5318,Z1206,Z1206⟩,⟨(R Z2077 u102 102),(R (R (R Z5773 u42 42) u106 106) u127 127),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6658 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z620,(R (R Z4563 u42 42) u106 106),Z620,Z620⟩,⟨Z1424,(R Z5460 u102 102),Z1424,Z1424⟩,⟨(R Z2346 u110 110),(R Z5990 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3359,(R Z6870 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,(R Z7437 u80 80),(R u65 Z68 65)⟩,⟨(R Z888 u20 20),Z4876,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1773,(R Z5582 u93 93),Z1773,Z1773⟩,⟨(R u116 Z2646 116),Z6264,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3884,(R Z7823 u108 108),(R u71 Z325 71)⟩,⟨Z1079,(R Z5194 u93 93),Z1079,Z1079⟩,⟨(R u46 Z1926 46),Z5699,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2852,Z6468,Z2852,Z2852⟩⟩,⟨⟨Z497,(R Z4407 u93 93),Z497,Z497⟩,⟨(R u84 Z1227 84),Z5358,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2131 u106 106),(R Z5795 u127 127),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3060 121),Z6723,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u46 Z659 46),(R (R (R Z4587 u42 42) u106 106) u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u31 Z1461 31),Z5484,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2425,Z6038,Z2425,Z2425⟩,⟨Z3417,(R Z6940 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3726,(R Z7548 u108 108),(R Z164 u20 20)⟩,⟨Z935,(R (R Z4956 u42 42) u106 106),Z935,Z935⟩,⟨Z1814,(R (R Z5610 u42 42) u106 106),Z1814,Z1814⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6308 u80 80),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4058,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1125,(R (R Z5234 u93 93) u127 127),Z1125,Z1125⟩,⟨(R u7 Z1992 7),(R Z5721 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2910 116),Z6532,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z541,Z4458,Z541,Z541⟩,⟨Z1288,Z5394,Z1288,Z1288⟩,⟨(R Z2237 u108 108),(R Z5837 u127 127),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 Z3204 126),Z6761,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4696,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u31 Z1563 31),(R Z5517 u93 93),(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨Z2454,Z6104,Z2454,Z2454⟩,⟨Z3475,(R (R Z7072 u28 28) u80 80),Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3500,(R Z7085 u28 28),(R u1 Z6 1)⟩,⟨(R u7 Z720 7),Z4712,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u31 Z1577 31),(R (R (R Z5522 u42 42) u93 93) u106 106),(R u31 Z1577 31),(R u31 Z1577 31)⟩,⟨(R u46 Z2467 46),Z6116,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u84 Z184 84),Z3752,(R Z7590 u28 28),(R u84 Z184 84)⟩,⟨Z943,(R (R (R Z4969 u42 42) u93 93) u106 106),Z943,Z943⟩,⟨Z1819,(R (R Z5615 u42 42) u106 106),Z1819,Z1819⟩,⟨(R u116 Z2713 116),(R Z6322 u80 80),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4084 u42 42) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R Z5246 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),(R Z5729 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 Z2921 116),(R Z6548 u28 28),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z547,(R Z4470 u102 102),Z547,Z547⟩,⟨Z1317,(R (R Z5420 u93 93) u102 102),Z1317,Z1317⟩,⟨Z2247,(R Z5859 u127 127),Z2247,Z2247⟩,⟨(R u31 Z3231 31),(R (R Z6789 u80 80) u108 108),(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3550,(R Z7211 u108 108),(R u65 Z25 65)⟩,⟨Z780,(R Z4817 u93 93),Z780,Z780⟩,⟨(R u1 Z1674 1),(R (R (R Z5545 u42 42) u93 93) u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2524 57),Z6180,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z268,Z3805,Z7661,Z268⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5000,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1851,Z5647,Z1851,Z1851⟩,⟨Z2771,Z6370,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z422 65),Z4308,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1177 u95 95),Z5286,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2047,(R (R Z5761 u42 42) u106 106),Z2047,Z2047⟩,⟨(R u121 Z2956 121),Z6626,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z586,(R Z4525 u102 102),Z586,Z586⟩,⟨Z1375,Z5437,Z1375,Z1375⟩,⟨(R u46 Z2300 46),Z5966,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3326,(R Z6843 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R (R Z7303 u80 80) u108 108),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R (R Z4861 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1735,(R Z5566 u93 93),Z1735,Z1735⟩,⟨(R u116 Z2602 116),(R Z6234 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z312 7),Z3860,(R (R Z7750 u28 28) u108 108),(R u7 Z312 7)⟩,⟨Z1049,(R (R Z5019 u42 42) u106 106),Z1049,Z1049⟩,⟨Z1895,(R (R Z5668 u42 42) u106 106),Z1895,Z1895⟩,⟨Z2834,Z6424,Z2834,Z2834⟩⟩,⟨⟨Z477,(R Z4371 u93 93),Z477,Z477⟩,⟨(R u84 Z1213 84),(R (R (R Z5330 u42 42) u93 93) u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2082 u102 102),(R (R (R Z5778 u42 42) u106 106) u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z3022 57),(R Z6676 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z632,(R (R Z4569 u42 42) u106 106),Z632,Z632⟩,⟨(R u84 Z1429 84),(R (R Z5467 u42 42) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6006,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3378,(R Z6886 u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3672,(R (R (R Z7449 u28 28) u80 80) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z899,(R Z4923 u93 93),Z899,Z899⟩,⟨Z1789,(R (R Z5588 u42 42) u106 106),Z1789,Z1789⟩,⟨Z2658,(R Z6278 u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z330 71),Z3947,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5208 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u46 Z1935 46),(R Z5706 u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R Z2872 u127 127),Z6492,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z515,Z4422,Z515,Z515⟩,⟨(R u57 Z1242 57),(R (R Z5373 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2206,Z5817,Z2206,Z2206⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6738 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z670 46),Z4614,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u126 Z1544 126),Z5504,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2431,Z6052,Z2431,Z2431⟩,⟨Z3428,Z6986,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,(R Z7103 u108 108),(R u1 Z12 1)⟩,⟨(R u71 Z742 71),Z4722,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5531 u93 93) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6128,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨Z189,Z3762,(R Z7594 u28 28),Z189⟩,⟨Z969,(R (R Z4981 u42 42) u106 106),Z969,Z969⟩,⟨Z1825,Z5627,Z1825,Z1825⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6332 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4215 u42 42) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1141 7),(R Z5261 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R Z5736 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),(R Z6558 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z553,Z4485,Z553,Z553⟩,⟨Z1331,(R Z5424 u93 93),Z1331,Z1331⟩,⟨Z2251,Z5866,Z2251,Z2251⟩,⟨(R u126 Z3303 126),Z6810,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3568,(R Z7250 u28 28),(R u65 Z29 65)⟩,⟨Z784,(R (R Z4828 u42 42) u106 106),Z784,Z784⟩,⟨(R u65 Z1695 65),(R (R (R Z5549 u42 42) u93 93) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z6192,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z287,Z3824,(R Z7708 u108 108),Z287⟩,⟨(R u84 Z1013 84),(R Z5006 u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u116 Z1860 116),(R Z5652 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z2809 126),Z6380,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4317,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1191,(R Z5302 u127 127),Z1191,Z1191⟩,⟨Z2054,(R (R Z5766 u42 42) u106 106),Z2054,Z2054⟩,⟨(R u121 Z2960 121),Z6636,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4553 u42 42) u106 106),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1390 u95 95),Z5441,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2332,Z5974,Z2332,Z2332⟩,⟨Z3337,Z6856,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R (R Z7358 u28 28) u108 108),(R u1 Z45 1)⟩,⟨Z873,(R (R Z4865 u42 42) u106 106),Z873,Z873⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5573 u93 93),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2632,Z6242,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z317 7),Z3864,(R Z7762 u28 28),(R u7 Z317 7)⟩,⟨(R Z1070 u93 93),Z5030,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1914,Z5673,Z1914,Z1914⟩,⟨Z2839,(R Z6436 u108 108),Z2839,Z2839⟩⟩,⟨⟨Z487,(R (R (R Z4383 u42 42) u93 93) u106 106),Z487,Z487⟩,⟨(R u84 Z1220 84),(R Z5341 u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2099 57),(R (R (R Z5782 u42 42) u106 106) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3032 57),(R Z6690 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4577 u42 42) u106 106),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1433,(R (R Z5471 u42 42) u106 106),Z1433,Z1433⟩,⟨Z2402,(R Z6014 u108 108),Z2402,Z2402⟩,⟨Z3385,(R Z6897 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3692,(R (R Z7470 u80 80) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z905 84),Z4930,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1793,(R (R (R Z5598 u42 42) u102 102) u106 106),Z1793,Z1793⟩,⟨(R u116 Z2698 116),Z6292,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z334,(R Z4006 u102 102),Z334,Z334⟩,⟨Z1108,(R Z5221 u127 127),Z1108,Z1108⟩,⟨(R Z1947 u54 54),(R (R (R Z5711 u42 42) u102 102) u106 106),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R Z2876 u127 127),Z6506,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z522,(R (R Z4432 u42 42) u106 106),Z522,Z522⟩,⟨(R u57 Z1254 57),(R (R Z5378 u42 42) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2213,Z5824,Z2213,Z2213⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6751,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4648 u127 127),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u31 Z1555 31),(R Z5509 u93 93),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2440,Z6070,Z2440,Z2440⟩,⟨Z3445,Z7039,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3522,(R Z7132 u28 28),(R u1 Z16 1)⟩,⟨Z761,(R (R Z4789 u42 42) u106 106),Z761,Z761⟩,⟨(R (R Z1656 u80 80) u95 95),(R (R Z5535 u93 93) u102 102),(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),Z6148,(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3778,(R Z7608 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4987,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1833,Z5638,Z1833,Z1833⟩,⟨Z2751,(R Z6340 u80 80),Z2751,Z2751⟩⟩,⟨⟨(R u1 Z392 1),Z4244,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R (R Z5270 u42 42) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R (R Z5753 u42 42) u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6602,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z561,Z4498,Z561,Z561⟩,⟨Z1339,(R Z5428 u93 93),Z1339,Z1339⟩,⟨Z2261,(R Z5871 u127 127),Z2261,Z2261⟩,⟨(R Z3315 u127 127),Z6823,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,Z7265,(R u65 Z33 65)⟩,⟨(R u1 Z823 1),Z4840,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),(R Z5554 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),Z6204,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z296 u102 102),Z3828,(R Z7723 u108 108),(R Z296 u102 102)⟩,⟨(R u84 Z1017 84),(R (R Z5011 u102 102) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1873,(R Z5659 u102 102),Z1873,Z1873⟩,⟨Z2825,Z6400,Z2825,Z2825⟩⟩,⟨⟨Z446,(R Z4328 u102 102),Z446,Z446⟩,⟨Z1202,(R Z5311 u127 127),Z1202,Z1202⟩,⟨Z2073,(R (R Z5770 u42 42) u106 106),Z2073,Z2073⟩,⟨(R u121 Z2964 121),Z6652,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z609,(R (R Z4560 u42 42) u106 106),Z609,Z609⟩,⟨Z1421,(R (R (R Z5454 u42 42) u102 102) u106 106),Z1421,Z1421⟩,⟨(R Z2342 u110 110),Z5984,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3353,Z6864,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R Z7418 u80 80),(R u65 Z65 65)⟩,⟨Z884,Z4869,Z884,Z884⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5579 u93 93),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u116 Z2642 116),Z6252,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3880,(R Z7799 u108 108),(R u71 Z321 71)⟩,⟨(R Z1075 u93 93),Z5040,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z1922 u102 102),(R Z5692 u127 127),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2849,(R Z6454 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R Z491 u106 106),(R Z4392 u93 93),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1224,(R Z5352 u102 102),Z1224,Z1224⟩,⟨(R u121 Z2125 121),(R (R Z5786 u42 42) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3048 121),Z6708,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z654,(R (R Z4582 u42 42) u106 106),Z654,Z654⟩,⟨(R u84 Z1438 84),(R Z5480 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2413,Z6028,Z2413,Z2413⟩,⟨Z3412,(R Z6928 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3706,(R Z7526 u28 28),Z141⟩,⟨Z915,Z4944,Z915,Z915⟩,⟨Z1805,(R Z5603 u102 102),Z1805,Z1805⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6300 u80 80),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4030,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1121,(R Z5227 u93 93),Z1121,Z1121⟩,⟨(R u7 Z1986 7),(R (R (R Z5715 u42 42) u102 102) u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6518 u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z535,Z4449,Z535,Z535⟩,⟨(R u121 Z1276 121),Z5384,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2233,Z5832,Z2233,Z2233⟩,⟨(R u126 Z3200 126),Z6757,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z4686,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u31 Z1559 31),(R Z5514 u93 93),(R u31 Z1559 31),(R u31 Z1559 31)⟩,⟨(R Z2451 u127 127),(R Z6086 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3470,(R Z7049 u108 108),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R Z7154 u108 108),(R u65 Z20 65)⟩,⟨Z774,Z4804,Z774,Z774⟩,⟨(R u1 Z1663 1),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2515 57),Z6168,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3786,(R Z7623 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1004 84),Z4994,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1845,Z5643,Z1845,Z1845⟩,⟨Z2766,Z6358,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4274 u42 42) u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1165 71),(R (R Z5274 u42 42) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2036,(R (R Z5757 u42 42) u106 106),Z2036,Z2036⟩,⟨(R u121 Z2952 121),(R Z6614 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z571 u28 28),(R (R (R Z4513 u42 42) u102 102) u106 106),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1355,(R Z5432 u102 102),Z1355,Z1355⟩,⟨Z2267,Z5958,Z2267,Z2267⟩,⟨Z3321,(R Z6835 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,Z7275,(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R Z4852 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1715,(R Z5561 u93 93),Z1715,Z1715⟩,⟨Z2570,(R Z6218 u108 108),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z304 7),Z3835,(R Z7743 u28 28),(R u7 Z304 7)⟩,⟨Z1038,(R (R Z5015 u42 42) u106 106),Z1038,Z1038⟩,⟨Z1885,(R (R Z5664 u42 42) u106 106),Z1885,Z1885⟩,⟨Z2829,(R Z6410 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R Z465 u42 42),Z4350,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R Z1207 u20 20),Z5321,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2078 u102 102),(R (R Z5774 u42 42) u106 106),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3018,(R Z6660 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z621,(R (R Z4564 u42 42) u106 106),Z621,Z621⟩,⟨(R u84 Z1425 84),(R (R Z5463 u102 102) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2347,(R Z5992 u28 28),Z2347,Z2347⟩,⟨Z3372,(R Z6874 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3658,(R (R Z7440 u80 80) u108 108),(R u65 Z69 65)⟩,⟨(R u84 Z891 84),(R Z4882 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1779,(R (R Z5583 u93 93) u127 127),Z1779,Z1779⟩,⟨(R u116 Z2647 116),Z6268,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3886,(R Z7827 u108 108),(R u71 Z326 71)⟩,⟨Z1082,Z5196,Z1082,Z1082⟩,⟨Z1928,(R Z5701 u127 127),Z1928,Z1928⟩,⟨Z2854,Z6472,Z2854,Z2854⟩⟩,⟨⟨Z500,(R Z4408 u93 93),Z500,Z500⟩,⟨Z1228,(R Z5362 u127 127),Z1228,Z1228⟩,⟨Z2189,Z5797,Z2189,Z2189⟩,⟨(R Z3069 u127 127),Z6724,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u46 Z661 46),(R (R (R Z4588 u42 42) u106 106) u127 127),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5487 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2426,Z6040,Z2426,Z2426⟩,⟨Z3422,(R (R Z6942 u80 80) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3727,(R Z7557 u108 108),(R Z165 u20 20)⟩,⟨(R Z938 u20 20),Z4958,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1815,(R (R Z5611 u42 42) u106 106),Z1815,Z1815⟩,⟨(R u116 Z2709 116),(R (R Z6310 u28 28) u80 80),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4067 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1126,(R (R Z5237 u42 42) u106 106),Z1126,Z1126⟩,⟨(R u7 Z1993 7),(R (R Z5724 u102 102) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2911 116),(R Z6538 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z543,Z4462,Z543,Z543⟩,⟨Z1296,(R Z5411 u127 127),Z1296,Z1296⟩,⟨(R Z2238 u108 108),(R Z5842 u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3206 126),(R (R Z6783 u28 28) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4698,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u31 Z1564 31),(R Z5518 u93 93),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u46 Z2456 46),Z6108,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3488,(R Z7075 u80 80),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40293 ok40293)
