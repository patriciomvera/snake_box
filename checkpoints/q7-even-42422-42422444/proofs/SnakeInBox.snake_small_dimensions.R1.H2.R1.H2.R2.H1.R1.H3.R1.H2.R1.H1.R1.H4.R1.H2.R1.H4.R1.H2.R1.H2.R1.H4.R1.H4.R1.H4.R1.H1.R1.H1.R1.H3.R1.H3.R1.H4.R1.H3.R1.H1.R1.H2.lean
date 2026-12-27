import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s13848 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 114358336749576) (lf 155653) (lf 155653)) (lf 7449468967) (lf 131407411765419) (lf 1144024265575612488)) (node (node (lf 79174300680324) (lf 114359276273686) (lf 79174300680324) (lf 79174300680324)) (lf 4765294659) (lf 2039929) (lf 1035911484024733720)) (node (node (lf 84023517438318590189256710) (lf 1071965575314260038) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 14966972619) (lf 3309867) (lf 139646433230876)) (node (lf 53328528744465) (lf 69825498701915) (lf 3219847) (lf 136347495694412))) (node (node (node (lf 1597587) (lf 93467883945996) (lf 1597587) (lf 1597587)) (lf 16174686383) (lf 140203907735787) (lf 128651921014880)) (node (node (lf 1695919) (lf 96767761055776) (lf 1695919) (lf 1695919)) (lf 125907571875973) (lf 140203706269886) (lf 119852807585820)) (node (node (lf 101715094462613) (lf 130855440597066) (lf 101715094462613) (lf 101715094462613)) (lf 114912791167120) (lf 3375425) (lf 6442975284)) (node (lf 11476983971) (lf 1859683) (lf 83571944030232) (lf 1144040757645852768))) (node (node (node (lf 10000375941) (lf 8191075026037589147668) (lf 10000375941) (lf 10000375941)) (lf 11437512784544503578662) (lf 132507191877809) (lf 1053925882802176024)) (node (node (lf 11879456905) (lf 96768029491236) (lf 11879456905) (lf 11879456905)) (lf 44535120437257) (lf 3260681) (lf 5100797980)) (node (lf 15944730714125) (lf 1613973) (lf 3490135) (lf 8855419040162426601526)) (node (lf 56628540203047) (lf 195719848542276) (lf 6442680331) (lf 7305586267904576503816))) (node (node (node (lf 79791760533807327459983364) (lf 8191075027137100775446) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819194011) (lf 8523817079) (lf 83568655597592)) (node (node (lf 12013723795) (lf 107763548586026) (lf 12013723795) (lf 12013723795)) (lf 981897982089117834) (lf 3227927) (lf 126450682920988)) (node (lf 14966595743) (lf 6376087635) (lf 3285391) (lf 1080992560946430016)) (node (lf 101166882275464) (lf 13208400242012121219110) (lf 100064618610742) (lf 93467615510536)))) (node (node (node (node (lf 548899) (lf 7305577262904345001996) (lf 548899) (lf 548899)) (lf 12819243183) (lf 130857655943338) (lf 6443073547)) (node (node (lf 1187979) (lf 7674566195271317061658) (lf 1187979) (lf 1187979)) (lf 13624713411) (lf 3080313) (lf 1026904284635856920)) (node (node (lf 711652314142883974) (lf 108864402407486) (lf 711652314142883974) (lf 711652314142883974)) (lf 16040845519) (lf 3375413) (lf 1053968763756265500)) (node (lf 10805821592) (lf 105784551419033653416149022) (lf 3408255) (lf 119853210615894))) (node (node (node (lf 1409359877) (lf 108861046964236) (lf 1409359877) (lf 1409359877)) (lf 3691421747) (lf 140203907735759) (lf 1117019160485757030)) (node (node (lf 3288473613) (lf 8191210140623480274976) (lf 3288473613) (lf 3288473613)) (lf 56630687883331) (lf 3227907) (lf 4295393308)) (node (lf 10268876937) (lf 1728595) (lf 3547567) (lf 126450683002932)) (node (lf 15235113123) (lf 7181459523) (lf 1080947482513244184) (lf 5460866824533992112136))) (node (node (node (lf 13221798021) (lf 855785094202769428) (lf 13221798021) (lf 13221798021)) (lf 135802505339063) (lf 16174940336) (lf 83567179038744)) (node (node (lf 14027202705) (lf 111061680865316) (lf 14027202705) (lf 14027202705)) (lf 114912455614661) (lf 3326221) (lf 125351036977180)) (node (lf 1302559) (lf 47834326425623) (lf 3342687) (lf 119852807848000)) (node (lf 8486322024707295297670) (lf 125909316706469) (lf 131948911886343) (lf 5903651732698609958920))) (node (node (node (lf 106507) (lf 8191102048734865047574) (lf 106507) (lf 106507)) (lf 35738356211743) (lf 8523800679) (lf 1080947480969347096)) (node (node (lf 7748434236364146507923) (lf 108863462883376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 44535388921869) (lf 3408153) (lf 139646433067036)) (node (lf 14966579351) (lf 122060489244874) (lf 3359091) (lf 109957605933128)) (node (lf 15771984035) (lf 135805189808295) (lf 109960223064128) (lf 936849886690279432)))) (node (node (node (node (lf 1204357) (lf 7231817308207136849932) (lf 1204357) (lf 1204357)) (lf 12819226791) (lf 69826572574827) (lf 9060483158)) (node (node (lf 1695889) (lf 122056126218266) (lf 1695889) (lf 1695889)) (lf 14161600707) (lf 69826438225983) (lf 1116976278525444120)) (node (node (lf 1253401) (lf 114362363281476) (lf 1253401) (lf 1253401)) (lf 62127843418185) (lf 3522869) (lf 125351036977196)) (node (lf 2617548835) (lf 122610177917086) (lf 109960223064075) (lf 1026940568519573594))) (node (node (node (lf 2483134469) (lf 82473304375316) (lf 2483134469) (lf 2483134469)) (lf 1466531) (lf 140203773452495) (lf 83566373601304)) (node (node (lf 5435957257) (lf 108862389141536) (lf 5435957257) (lf 5435957257)) (lf 8486430125394151096454) (lf 3449251) (lf 126450682724380)) (node (lf 1269787) (lf 6107586627) (lf 3424585) (lf 1035953265466703924)) (node (lf 29140078338053) (lf 15369789603) (lf 9060220956) (lf 76974940848136))) (node (node (node (lf 319495) (lf 8191246162823429537812) (lf 319495) (lf 319495)) (lf 9076653869361651826838) (lf 1666396739890462770) (lf 1053925882802307096)) (node (node (lf 5570207763) (lf 104464745218086) (lf 5570207763) (lf 5570207763)) (lf 114912455598217) (lf 3260687) (lf 136347495432220)) (node (lf 2080595991) (lf 12618104422856248672278) (lf 3391845) (lf 6443155520)) (node (lf 12416508041) (lf 125909249589412) (lf 9060401204) (lf 7674566185375712411656))) (node (node (node (lf 1155211) (lf 891813891356016662) (lf 1155211) (lf 1155211)) (lf 17114325175) (lf 7986798647) (lf 900803494800850968)) (node (node (lf 10182728842672787832836) (lf 891820490707484740) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 6375989319) (lf 3490079) (lf 119853210615836)) (node (lf 35736342749209) (lf 794715) (lf 3375481) (lf 119853210615884)) (node (lf 24741897609229) (lf 1108012517094375590) (lf 126452897726528) (lf 8191210127429340741640)))) (node (node (node (node (lf 1204363) (lf 7305631306099873546252) (lf 1204363) (lf 1204363)) (lf 35737416622125) (lf 61030076833839) (lf 1026940568519524359)) (node (node (lf 1433735) (lf 7305676353091263610912) (lf 1433735) (lf 1433735)) (lf 11953832472922519257092) (lf 140203773386943) (lf 8634112137980363456536)) (node (node (lf 18143619751945) (lf 114362497499206) (lf 18143619751945) (lf 18143619751945)) (lf 101553901283135817486237712) (lf 3473719) (lf 6443073580)) (node (lf 11208532131) (lf 6510338081) (lf 83571943833624) (lf 1080989262411497568))) (node (node (node (lf 9463472261) (lf 828750302298767380) (lf 9463472261) (lf 9463472261)) (lf 1387137825643986964) (lf 1974385) (lf 83568655302680)) (node (node (lf 9731940489) (lf 114359947362336) (lf 9731940489) (lf 9731940489)) (lf 1646665) (lf 3383707) (lf 1035927976698888220)) (node (lf 14698111123) (lf 14698569923) (lf 3244369) (lf 100062001201206)) (node (lf 15369281669) (lf 15772442819) (lf 9328754716) (lf 7674512142180183867400))) (node (node (node (lf 1368199) (lf 6493974572352735019030) (lf 1368199) (lf 1368199)) (lf 16711622809) (lf 1859795) (lf 819738699360550936)) (node (node (lf 10403094675) (lf 111061815083046) (lf 10403094675) (lf 10403094675)) (lf 58829979623499) (lf 3227925) (lf 5771984924)) (node (lf 6375858207) (lf 2039961) (lf 3408231) (lf 128649974775872)) (node (lf 12416589961) (lf 61029808365607) (lf 100064618348598) (lf 7305658325498614562824))) (node (node (node (lf 15944059559941) (lf 107762206408726) (lf 15944059559941) (lf 15944059559941)) (lf 1144019320927797406) (lf 16712130743) (lf 1080947480969445400)) (node (node (lf 47830433718291) (lf 1071964475802632260) (lf 47830433718291) (lf 47830433718291)) (lf 14027448519) (lf 3162407) (lf 126450683084828)) (node (lf 35736342732825) (lf 794653) (lf 3473785) (lf 125351037239372)) (node (lf 3288719399) (lf 1630363545429098570) (lf 109960223178824) (lf 8191246156226359771144))))) (node (node (node (node (node (lf 286725) (lf 122054918258696) (lf 286725) (lf 286725)) (lf 7449600047) (lf 129207851638955) (lf 9060401228)) (node (node (lf 9664831626) (lf 122055857782806) (lf 9664831626) (lf 9664831626)) (lf 5033730115) (lf 25233924214) (lf 1143997876692238360)) (node (node (lf 84023517546408279781031942) (lf 13557497930) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16040714443) (lf 3391789) (lf 1035953265466703900)) (node (lf 53330676293657) (lf 69825498701911) (lf 3416479) (lf 139646433230924))) (node (node (node (lf 1597603) (lf 96766418878476) (lf 1597603) (lf 1597603)) (lf 16174686353) (lf 132507192090831) (lf 131950455947360)) (node (node (lf 7600842271574581133446) (lf 936849888300892192) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 15369543813) (lf 3162371) (lf 6442811420)) (node (node (lf 10268893321) (lf 122059750096976) (lf 10268893321) (lf 10268893321)) (lf 1080978823360086160) (lf 3408193) (lf 6443073588)) (node (lf 12013854883) (lf 6913040483) (lf 83571944112152) (lf 1080992560946430048))) (node (node (node (lf 11074117765) (lf 87970862596116) (lf 11074117765) (lf 11074117765)) (lf 11437512784544503578646) (lf 16175186128) (lf 1080947480969052184)) (node (node (lf 14026940553) (lf 8191237164420267802660) (lf 14026940553) (lf 14026940553)) (lf 1477224663142154308) (lf 3293449) (lf 5771886620)) (node (lf 18143888187405) (lf 14094467220) (lf 3211615) (lf 8634103147273783115830)) (node (lf 10846928735012479320070) (lf 195719848542244) (lf 9328918556) (lf 7674521149379438624776))) (node (node (node (lf 9740205138888510980100) (lf 87970996813846) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 104465551409306) (lf 8121147495) (lf 83569326686232)) (node (node (lf 14161207443) (lf 108863060230186) (lf 14161207443) (lf 14161207443)) (lf 1053955576127045770) (lf 3277079) (lf 128649974611996)) (node (lf 10671579287) (lf 6107586635) (lf 3375473) (lf 109956934762568)) (node (lf 101166882259080) (lf 13208400238163494748198) (lf 1035927978913873974) (lf 855785093397463048)))) (node (node (node (node (lf 77978150488493595035746308) (lf 81373255860236) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 16040468655) (lf 129207784521898) (lf 9328918604)) (node (node (lf 1187975) (lf 87971265249306) (lf 1187975) (lf 1187975)) (lf 14161584323) (lf 16712130745) (lf 1035911484024815640)) (node (node (lf 819738705199775878) (lf 114361960628286) (lf 819738705199775878) (lf 819738705199775878)) (lf 1712209) (lf 3391797) (lf 119852807651372)) (node (lf 10805821584) (lf 140202699612367) (lf 3441023) (lf 1035947767908483158))) (node (node (node (lf 2483101701) (lf 114358605185036) (lf 2483101701) (lf 2483101701)) (lf 3557187603) (lf 140203907735727) (lf 1144040758250029158)) (node (node (lf 5435957261) (lf 8191237162221244547104) (lf 5435957261) (lf 5435957261)) (lf 56630687948871) (lf 3260675) (lf 5100699676)) (node (lf 12416393365) (lf 6107619411) (lf 3227973) (lf 119853210615860)) (node (lf 1351717) (lf 15504023779) (lf 1116976279532273688) (lf 5682227753418909384712))) (node (node (node (lf 1105927) (lf 891813891221798932) (lf 1105927) (lf 1105927)) (lf 7010591510958326464662) (lf 974899) (lf 83568655433752)) (node (node (lf 1204243) (lf 114360215797796) (lf 1204243) (lf 1204243)) (lf 13490512069) (lf 3162383) (lf 126450682822684)) (node (lf 2214846491) (lf 52232641372183) (lf 3490145) (lf 6443073600)) (node (lf 11879637157) (lf 15369781444) (lf 100064618266676) (lf 84671522357256))) (node (node (node (lf 221195) (lf 91269531746326) (lf 221195) (lf 221195)) (lf 69823350956087) (lf 8523800663) (lf 1116976278525181976)) (node (node (lf 1220629) (lf 882809992917844030) (lf 1220629) (lf 1220629)) (lf 5436465227) (lf 3490073) (lf 6443155484)) (node (lf 14966841503) (lf 122060489244826) (lf 3391859) (lf 981894676372734024)) (node (lf 1053937981793255562) (lf 1108016365720846534) (lf 9060319296) (lf 999900281473581064)))) (node (node (node (node (lf 1335429) (lf 7305604284502109274124) (lf 1335429) (lf 1335429)) (lf 16040452263) (lf 69826572574823) (lf 136348502523990)) (node (node (lf 1302667) (lf 90170691190816) (lf 1302667) (lf 1302667)) (lf 15235342531) (lf 1720444884563640414) (lf 1143997876692320280)) (node (node (lf 18143619768341) (lf 122058944790596) (lf 18143619768341) (lf 18143619768341)) (lf 62128917192781) (lf 3359031) (lf 131948912050220)) (node (lf 2886000675) (lf 139652943790238) (lf 9060483083) (lf 1080983764853325914))) (node (node (node (lf 4630618117) (lf 7231817312605183361044) (lf 4630618117) (lf 4630618117)) (lf 1466515) (lf 9372026984762365821102) (lf 819738698689249304)) (node (node (lf 3288604689) (lf 7674755349754201849888) (lf 3288604689) (lf 3288604689)) (lf 1035937878814244998) (lf 3482023) (lf 100059853537308)) (node (lf 10404098780955983101962) (lf 1794259) (lf 3457353) (lf 100060658925622)) (node (lf 55528894341157) (lf 15772475619) (lf 109960223064092) (lf 5682263782215928414216))) (node (node (node (lf 581639) (lf 108861583835156) (lf 581639) (lf 581639)) (lf 9076653868811560468630) (lf 2023651) (lf 1080947480969183256)) (node (node (lf 1812127763) (lf 107763280150566) (lf 1812127763) (lf 1812127763)) (lf 13490495625) (lf 3293455) (lf 139646432968732)) (node (lf 4228112411) (lf 12618104419007622332438) (lf 3457381) (lf 119853210615872)) (node (lf 12416589989) (lf 15369535652) (lf 9060483124) (lf 8191075019440519381000))) (node (node (node (lf 1269899) (lf 999900282413105174) (lf 1269899) (lf 1269899)) (lf 17114325167) (lf 7986667575) (lf 8855337958876459368472)) (node (node (lf 10268876947) (lf 936856486981271620) (lf 10268876947) (lf 10268876947)) (lf 7449731143) (lf 3178785) (lf 1026940568519524380)) (node (lf 53328528793625) (lf 745549) (lf 3408249) (lf 1026940568519524428)) (node (lf 26941055082509) (lf 1108016365720617126) (lf 136348502523968) (lf 104462731952136)))) (node (node (node (node (lf 1335435) (lf 8191075021639542636556) (lf 1335435) (lf 1335435)) (lf 35737416605713) (lf 69826438291535) (lf 125353386082400)) (node (node (lf 1695879) (lf 8191120068630932701216) (lf 1695879) (lf 1695879)) (lf 125907571876035) (lf 140204243271902) (lf 8855491081263790243864)) (node (node (lf 1261025489527685140) (lf 122059079008326) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 132505178595529) (lf 3522871) (lf 125351037157420)) (node (lf 11476967587) (lf 53332689952801) (lf 819738704125280280) (lf 1053968763756265568))) (node (node (node (lf 10000343173) (lf 7231844334202947633172) (lf 10000343173) (lf 10000343173)) (lf 169328347742228) (lf 202317723713616) (lf 83569326391320)) (node (node (lf 11879456909) (lf 122056528871456) (lf 11879456909) (lf 11879456909)) (lf 44535120453701) (lf 3178761) (lf 1053942375476805660)) (node (lf 981871590588432522) (lf 14698569875) (lf 3342673) (lf 1080963973643862070)) (node (lf 125355399856260) (lf 15772442787) (lf 9060401180) (lf 8191020976244990836744))) (node (node (node (lf 1630343) (lf 828750302432985110) (lf 1630343) (lf 1630343)) (lf 136351858475160) (lf 1859763) (lf 819738701508034584)) (node (node (lf 12013707411) (lf 114360350015526) (lf 12013707411) (lf 12013707411)) (lf 99739700883462732043010058) (lf 3277077) (lf 119852807847964)) (node (lf 86441664369572614550798358) (lf 16711753881) (lf 3457383) (lf 131948912312384)) (node (lf 101166882275492) (lf 56631493189671) (lf 900819990092513334) (lf 8191102041038283653128))) (node (node (node (lf 80999653353768227677749252) (lf 7674737329858134196246) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 175926223028272) (lf 17114783975) (lf 981868287690981400)) (node (node (lf 47832447000599) (lf 936857586492899398) (lf 47832447000599) (lf 47832447000599)) (lf 14966989007) (lf 3211559) (lf 128649974775836)) (node (lf 53328528777241) (lf 630813) (lf 3506553) (lf 126450683084876)) (node (lf 7449485359) (lf 1630361895557480490) (lf 109960223260744) (lf 108860778528776))))) (node (node (node (node (node (lf 548869) (lf 8781650052977196253192) (lf 548869) (lf 548869)) (lf 11879702699) (lf 130857656139978) (lf 119856096297036)) (node (node (lf 9463480452) (lf 7231844337501482516506) (lf 9463480452) (lf 9463480452)) (lf 5570601027) (lf 25233924214) (lf 981868288093667352)) (node (node (lf 100615582834835) (lf 13960151120) (lf 100615582834835) (lf 100615582834835)) (lf 14966972615) (lf 3178801) (lf 1053967664244621340)) (node (lf 53330676293649) (lf 69825498701903) (lf 3359103) (lf 1117019159478976588))) (node (node (node (lf 7158066364012550996100) (lf 12349177868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 131953275027600) (lf 140203907735783) (lf 136348502524000)) (node (node (lf 1187857) (lf 999900283084193824) (lf 1187857) (lf 1187857)) (lf 1026930679425286276) (lf 3187075) (lf 128649974349852)) (node (node (lf 12416393367) (lf 130855843250256) (lf 12416393367) (lf 12416393367)) (lf 1080978823360086160) (lf 3440961) (lf 126450682921012)) (node (lf 15235080355) (lf 7181475939) (lf 83571944194072) (lf 1117021358502264928))) (node (node (node (lf 13221601413) (lf 90169885884436) (lf 13221601413) (lf 13221601413)) (lf 11437512780695877238806) (lf 16175186096) (lf 1116976278524887064)) (node (node (lf 11879587985) (lf 8191246171619522560036) (lf 11879587985) (lf 11879587985)) (lf 1477220814650114056) (lf 3178765) (lf 119852807749660)) (node (lf 2214830101) (lf 52232641470535) (lf 3277151) (lf 981894675969933376)) (node (lf 10847144907794593103878) (lf 1603336999258325028) (lf 9060483116) (lf 8191029983444245594120))) (node (node (node (lf 10268844169) (lf 90170020102166) (lf 10268844169) (lf 10268844169)) (lf 1564735) (lf 8121147479) (lf 1026904284635594776)) (node (node (lf 12013756563) (lf 999900284157935664) (lf 12013756563) (lf 12013756563)) (lf 1053962173398212746) (lf 3293463) (lf 131948912148508)) (node (lf 14966579355) (lf 52232909840411) (lf 3457393) (lf 981894675969966152)) (node (lf 1400875) (lf 127008828350631) (lf 1116992772206690358) (lf 882806691161735176)))) (node (node (node (node (lf 1106053) (lf 5903633720499123699724) (lf 1106053) (lf 1106053)) (lf 11745452199) (lf 1957999) (lf 126450682920971)) (node (node (lf 1302673) (lf 107762474844186) (lf 1302673) (lf 1302673)) (lf 15235326147) (lf 16712122552) (lf 1053925882802733080)) (node (node (lf 819742003801809030) (lf 108864805060676) (lf 819742003801809030) (lf 819742003801809030)) (lf 62128917192783) (lf 3424565) (lf 1053942375476805676)) (node (lf 88521290481808) (lf 140202699612319) (lf 3506559) (lf 131948912312406))) (node (node (node (lf 4630585349) (lf 828744804740546580) (lf 4630585349) (lf 4630585349)) (lf 1499315) (lf 140203773485287) (lf 1144050653854679160)) (node (node (lf 2214731785) (lf 107762877497376) (lf 2214731785) (lf 2214731785)) (lf 98531217785703672605851654) (lf 3293443) (lf 119852807651356)) (node (lf 10805780617) (lf 5839151171) (lf 3162439) (lf 1080983764853276724)) (node (lf 29140078338083) (lf 15772459235) (lf 1143997877296545816) (lf 5903588682303826657288))) (node (node (node (lf 73735) (lf 999900282278887444) (lf 73735) (lf 73735)) (lf 9076653869361651925142) (lf 811059) (lf 83569326522392)) (node (node (lf 1543675923) (lf 999900283486847014) (lf 1543675923) (lf 1543675923)) (lf 14027399367) (lf 3211535) (lf 128649974513692)) (node (lf 2214846487) (lf 65427317907479) (lf 3514795) (lf 125351037075520)) (node (lf 12416508069) (lf 15369781412) (lf 9060220980) (lf 828750301493461000))) (node (node (node (lf 352267) (lf 855785094336987158) (lf 352267) (lf 352267)) (lf 11732696719620923834398) (lf 8523800631) (lf 1143997876692058136)) (node (node (lf 29138736029715) (lf 891817192172601406) (lf 29138736029715) (lf 29138736029715)) (lf 5436465223) (lf 3244315) (lf 125351037157404)) (node (lf 1318945) (lf 122060489179290) (lf 3424627) (lf 6443155532)) (node (lf 26941055131685) (lf 1108016365720846502) (lf 9060401216) (lf 12349145096)))) (node (node (node (node (lf 1597573) (lf 84671790792716) (lf 1597573) (lf 1597573)) (lf 16040583343) (lf 69826438324327) (lf 139647037456470)) (node (node (lf 1695883) (lf 8191102054232423186464) (lf 1695883) (lf 1695883)) (lf 15235375299) (lf 1720444884563640382) (lf 8486529178191163850776)) (node (node (lf 13745439023113) (lf 130855037943876) (lf 13745439023113) (lf 13745439023113)) (lf 62128917192777) (lf 3408183) (lf 109957605818412)) (node (lf 3422871587) (lf 139652943691934) (lf 136348502523915) (lf 1117012562409160794))) (node (node (node (lf 2483200005) (lf 7305604288900155785236) (lf 2483200005) (lf 2483200005)) (lf 169328347856932) (lf 9372026984762097385646) (lf 83567178907672)) (node (node (lf 5436088337) (lf 111061412429856) (lf 5436088337) (lf 5436088337)) (lf 1035941177416278150) (lf 3514795) (lf 100060658843676)) (node (lf 10671579283) (lf 1728707) (lf 3490121) (lf 981884780365217846)) (node (lf 55528894275589) (lf 15504007363) (lf 9060319260) (lf 5903624711100845686792))) (node (node (node (lf 1122439) (lf 114359142055956) (lf 1122439) (lf 1122439)) (lf 12416639129) (lf 2023635) (lf 83567984410648)) (node (node (lf 5570224147) (lf 8191246172719034187814) (lf 5570224147) (lf 5570224147)) (lf 14027399305) (lf 3178773) (lf 109956263641116)) (node (lf 6375596059) (lf 2040009) (lf 3506533) (lf 1026940568519524416)) (node (lf 11879620745) (lf 1892455) (lf 136348502523956) (lf 87970057289736))) (node (node (node (lf 1400971) (lf 12349259798) (lf 1400971) (lf 1400971)) (lf 17114325151) (lf 17114800375) (lf 83569326784536)) (node (node (lf 10268876933) (lf 999906881764573252) (lf 10268876933) (lf 10268876933)) (lf 7449862223) (lf 3244321) (lf 1117012562409111580)) (node (lf 53330676293663) (lf 745501) (lf 3424633) (lf 1080983764853276748)) (node (lf 1351106279510458404) (lf 1925227) (lf 139647037456448) (lf 107761266884616)))) (node (node (node (node (lf 1597579) (lf 87970325725196) (lf 1597579) (lf 1597579)) (lf 62126769446957) (lf 69826438291503) (lf 126452897726560)) (node (node (lf 1433759) (lf 7305703374689027883040) (lf 1433759) (lf 1433759)) (lf 15369543875) (lf 140204243271870) (lf 4295327772)) (node (node (lf 1261021641035644936) (lf 130855172161606) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 132505178546321) (lf 3244351) (lf 131948912230444)) (node (lf 12013838499) (lf 6510223393) (lf 83571943931928) (lf 1080990361923141728))) (node (node (node (lf 11074084997) (lf 7305631310497920057364) (lf 11074084997) (lf 11074084997)) (lf 1499191) (lf 202317723713584) (lf 1026904284635299864)) (node (node (lf 14026940557) (lf 130852622024736) (lf 14026940557) (lf 14026940557)) (lf 40136939708425) (lf 3211529) (lf 1080963973643681820)) (node (lf 18143888236565) (lf 1728709) (lf 3359063) (lf 1035927976699150390)) (node (lf 1368103) (lf 8634112179769926238370) (lf 119856096296988) (lf 81372987424776))) (node (node (node (lf 1122313) (lf 7305631311597431685142) (lf 1122313) (lf 1122313)) (lf 1564843) (lf 135255098540210) (lf 8412535036313332006936)) (node (node (lf 14161191059) (lf 122056931524646) (lf 14161191059) (lf 14161191059)) (lf 120410416439491) (lf 3162391) (lf 6443073564)) (node (lf 10805829787) (lf 16644636824) (lf 3539303) (lf 136347495694400)) (node (lf 96768164659336) (lf 61029808136231) (lf 100064618446902) (lf 91268592222216))) (node (node (node (lf 81000833945388945089052676) (lf 8191246163922941165590) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 175926223028256) (lf 17114783927) (lf 83569326866456)) (node (node (lf 47832447049751) (lf 999907981276201030) (lf 47832447049751) (lf 47832447049751)) (lf 16040730831) (lf 3227943) (lf 131948912312348)) (node (lf 53330676293661) (lf 1826911) (lf 3539321) (lf 128649974775884)) (node (lf 3154468903) (lf 131407411962059) (lf 1035937874518523976) (lf 111059801817096))))) (node (node (node (node (node (lf 286739) (lf 130851011411976) (lf 286739) (lf 286739)) (lf 11879702695) (lf 130857656139946) (lf 9060483148)) (node (node (lf 81605370723245044590002182) (lf 7305631313796454940698) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 13356277955) (lf 25233924214) (lf 9371927857734559154200)) (node (node (lf 6715326495144419672198) (lf 14899675230) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16040714439) (lf 3244337) (lf 1080989262411497500)) (node (lf 87046200935750735069642768) (lf 69825364451415) (lf 3383707) (lf 1117021358502264908))) (node (node (node (lf 1089541) (lf 7674737324360576057356) (lf 1089541) (lf 1089541)) (lf 1466419) (lf 132507192058063) (lf 139647037456480)) (node (node (lf 2214731789) (lf 12349341728) (lf 2214731789) (lf 2214731789)) (lf 56630687899719) (lf 3195139) (lf 100059182432284)) (node (node (lf 88520954912905) (lf 130856782774366) (lf 88520954912905) (lf 88520954912905)) (lf 131955422724240) (lf 3522881) (lf 128649974612020)) (node (lf 12013887651) (lf 7181492323) (lf 1035911486239457304) (lf 1144046255204073568))) (node (node (node (lf 11074183301) (lf 8191102047635353419796) (lf 11074183301) (lf 11074183301)) (lf 105015777091735) (lf 132507124760752) (lf 1143997876691763224)) (node (node (lf 14027071633) (lf 108862657576996) (lf 14027071633) (lf 14027071633)) (lf 1477224663142154248) (lf 3195149) (lf 6442975260)) (node (lf 10477894764999764770828) (lf 52232641470487) (lf 3318163) (lf 109957605818432)) (node (lf 10847144912193109417990) (lf 195719848296484) (lf 125351036813319) (lf 82472499068936))) (node (node (node (lf 7379382255801213173892) (lf 828753600967917590) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 35738356211759) (lf 8121147447) (lf 1053925882802470936)) (node (node (lf 14161240211) (lf 107763951239216) (lf 14161240211) (lf 14161240211)) (lf 44535388921925) (lf 3326231) (lf 136347495530524)) (node (lf 12819095703) (lf 122610245066907) (lf 3482023) (lf 109957605851208)) (node (lf 10994736874783047434250) (lf 131407143297191) (lf 1144014369970962486) (lf 891813890416492552)))) (node (node (node (node (lf 1138821) (lf 828744804203675660) (lf 1138821) (lf 1138821)) (lf 16040452267) (lf 62129856929895) (lf 139647037456460)) (node (node (lf 1433745) (lf 114359544709146) (lf 1433745) (lf 1433745)) (lf 13624729795) (lf 2089087) (lf 1080947480969609240)) (node (node (lf 819742003734659206) (lf 111063828348996) (lf 819742003734659206) (lf 819742003734659206)) (lf 53331750395977) (lf 3473717) (lf 6442975276)) (node (lf 10805772432) (lf 139652943790286) (lf 3539327) (lf 1080992560946430038))) (node (node (node (lf 1409392645) (lf 7674521155976508391444) (lf 1409392645) (lf 1409392645)) (lf 12282388627) (lf 131407411994831) (lf 83565836730392)) (node (node (lf 3288473609) (lf 8191246169420499304480) (lf 3288473609) (lf 3288473609)) (lf 927851487757353094) (lf 3318163) (lf 6442876956)) (node (lf 12416458905) (lf 5839151123) (lf 3293511) (lf 128649974775860)) (node (lf 55528894275619) (lf 15369789635) (lf 9060122652) (lf 7305541231908302716936))) (node (node (node (lf 188423) (lf 12349243412) (lf 188423) (lf 188423)) (lf 9076626847213796245654) (lf 679987) (lf 1026904284635430936)) (node (node (lf 1812111379) (lf 8191210143922015158310) (lf 1812111379) (lf 1812111379)) (lf 14027399365) (lf 3244303) (lf 131948912050204)) (node (lf 6375612447) (lf 12618104422856248672326) (lf 3375461) (lf 126450682921024)) (node (lf 12416589991) (lf 125909249589412) (lf 109960223064116) (lf 7305631303900850290696))) (node (node (node (lf 614411) (lf 882806692101259286) (lf 614411) (lf 614411)) (lf 12819292319) (lf 7986798679) (lf 900803493458673688)) (node (node (lf 29139004497941) (lf 999903583229689918) (lf 29139004497941) (lf 29139004497941)) (lf 7449747535) (lf 3391773) (lf 126450683002908)) (node (lf 18144022470681) (lf 120410617757850) (lf 3252619) (lf 131948912230476)) (node (lf 26941055131661) (lf 1071983720075411622) (lf 9060483136) (lf 1071957875511640072)))) (node (node (node (node (lf 1204359) (lf 7231844329804901122060) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 61030076833871) (lf 119855827910746)) (node (node (lf 1302663) (lf 91270202834976) (lf 1302663) (lf 1302663)) (lf 1613893) (lf 1720444884563509310) (lf 8634103130781108699160)) (node (node (lf 18143619768329) (lf 111063962566726) (lf 18143619768329) (lf 18143619768329)) (lf 101553310987325458780586000) (lf 3424567) (lf 5771984940)) (node (lf 6644097059) (lf 6510338129) (lf 139647037456395) (lf 1144034160576036954))) (node (node (node (lf 4630814725) (lf 84672327663636) (lf 4630814725) (lf 4630814725)) (lf 169328347856916) (lf 9372022478413690945710) (lf 83567984214040)) (node (node (lf 5436219409) (lf 8191291205416773091360) (lf 5436219409) (lf 5436219409)) (lf 1035941177349128326) (lf 3547567) (lf 100062001020956)) (node (lf 14698143899) (lf 1728659) (lf 3244363) (lf 100062001102902)) (node (lf 15369281699) (lf 15504007331) (lf 5100503051) (lf 828743704423596040))) (node (node (node (lf 1237127) (lf 6272613643467817746454) (lf 1237127) (lf 1237127)) (lf 16711622839) (lf 2023603) (lf 83569326587928)) (node (node (lf 10134659219) (lf 108862791794726) (lf 10134659219) (lf 10134659219)) (lf 936859236700815496) (lf 3195157) (lf 109957605818396)) (node (lf 6375596055) (lf 1646745) (lf 3539301) (lf 125351037239360)) (node (lf 12416491657) (lf 61029808365639) (lf 139647037456436) (lf 8191093033839028895752))) (node (node (node (lf 1663115) (lf 8191210135125922136086) (lf 1663115) (lf 1663115)) (lf 140200551833775) (lf 16712130791) (lf 1026904284635693080)) (node (node (lf 83572884127876) (lf 13154844740) (lf 83572884127876) (lf 83572884127876)) (lf 14027448523) (lf 3277089) (lf 125351037239324)) (node (lf 18143888220177) (lf 794701) (lf 3449251) (lf 1144034160575987788)) (node (lf 1351106279510458380) (lf 61030076604459) (lf 109960223096904) (lf 7674737322161552801800)))) (node (node (node (node (lf 1335443) (lf 90169349013516) (lf 1335443) (lf 1335443)) (lf 11216124826914795126800) (lf 132507192090855) (lf 126450683084811)) (node (node (lf 1695903) (lf 8191147090228696973344) (lf 1695903) (lf 1695903)) (lf 15369576645) (lf 140204243140798) (lf 5100634140)) (node (node (lf 1261025489527685128) (lf 114362765934666) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 131955422773448) (lf 3350935) (lf 119853210615852)) (node (lf 15235063971) (lf 1585320401457250336) (lf 900803497418096664) (lf 1117019159478976608))) (node (node (node (lf 13221568645) (lf 7674566191972782178324) (lf 13221568645) (lf 13221568645)) (lf 34638307581975) (lf 202317723467824) (lf 1035911484024258584)) (node (node (lf 10805715081) (lf 93469494558756) (lf 10805715081) (lf 10805715081)) (lf 44535120453641) (lf 3227913) (lf 109955995140124)) (node (lf 18143888236557) (lf 14161584277) (lf 3408215) (lf 8412697182392592056374)) (node (lf 56628540137507) (lf 55531981545509) (lf 9060483100) (lf 828744803935240200))) (node (node (node (lf 9739988966106397196292) (lf 7674566193072293806102) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1466523) (lf 2023543) (lf 8633895965198249279512)) (node (node (lf 10403111059) (lf 96768432144426) (lf 10403111059) (lf 10403111059)) (lf 129207314800843) (lf 3211543) (lf 125351037075484)) (node (lf 12819112095) (lf 1794139) (lf 3391851) (lf 139646433230912)) (node (lf 101166211170440) (lf 13208400242012121219142) (lf 100064618528822) (lf 6494019600652427411464))) (node (node (node (lf 81000834017446539126980612) (lf 108861718052886) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 175926222913568) (lf 16577781943) (lf 1026904284635775000)) (node (node (lf 84022336846697872777953286) (lf 13289062470) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 13893198023) (lf 3309863) (lf 136347495694364)) (node (lf 35736342700049) (lf 53332690034775) (lf 3187075) (lf 131948912312396)) (node (lf 4228243495) (lf 131407411962027) (lf 1117002667811340360) (lf 8191291192222633558024))))))
set_option maxRecDepth 524288 in
private def p13848 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x25f2204c07700ea10224d3c467134d251e4a3858a934f090c24381a50af906a62a3858a834f069c0d4845c894701440c884a281a7034c2b549a588d21252062c0c502be028a4d1c0c502c2028a4d0c3070569267e412802f109d00f601e80668b0b16142b84937926e12124cec4b30af1266e1d183a70e8526661f381c8894b02c42524997894e12f22b5c04f0ad5265623f845c93270c1415a498f85fe263a4c8c3a30785263e14782b0931b144411a498b86660d0a4c4c22904d6090a4c3c3ad080926161d883af0049187e19983688a5b14b430f460d8856028a0fbc21d03ed0fee1d683cc80df066c0f5406d80de01b41fd452d86ee18321fdc3a507f5137614382cb055d0ab6156852d00c5131626e84c493070ecc2024433876610ca4c0c2870ad925fe25d806287730eec1dc497d86660dba4bdc09d031925be149829108b92506214849a926b0c1415b4587850e159a2c1c12101ed16060b481068aff00340404577875a0f2a204c421081115be0508320842b08240b58972831f05ac10a818e88170eb4205452f8a5e061a2b6c305055d15a61bb81868acf0be4157419f846a142c291827a801704040cf800a8ac30be4190455b80460a92279c52909e5154e0ce81ba897f12fc03144ff805213fa2a6c12f0319152e0af818c80830104038428d805213fc02f428b851a0a2c22e445780be25a44a04251818e0c82125c24b08ae09420e3c051038d001602980048387053449a410383fe040a07fc14d01fd001e0a6800680c70134031405f809a017a030c04d00c101fe02881c280d301a403f42ad80a60ab2080c04f02010b6e03782da80fb01a403e41e780da079a2a3c5770ad914c62bb85308a2f15dc28b45038b06140a277c58309dd12a62b784a889b315bc26c45298afe151a251c57f0945149e29485268a2314a4288415b8a9a056a2a4c54d0a9514d62a685348a8b159c2ad45338ace14ca28fc5670aa511462c3845089ef147c2a444f18ac21512255c56109ed129e2c084a688a315a4228415b89e2056a005c4ab001512a6254800a894f129c00544a38946002a4a0c0d3009e25ba099c14b02650b8603a8940841b01d4106408580ee0b82038c07101090b8e03b82e2839301640e441eb80ea07aa158c05b0561041e02b8106821b015c086410f80ae043a033c05500cd020e03880828217015c085410980ae0422073c07301cd04ee039813a8567016c15942b580b60ad249fc28f127d04b601f812c9257016449544ff897a135e2c084d701e104ce03580cf027a04ca1dcc3b900490ade02d82b689a31084250407b80d202a40f9803100f512b600584ad09fd03fe066811301fd03a608280e885a300fc16841c580a20712043c4d1010d25ce06482fb0145136e2b084da8a5b14b425d41c7838e021a4b5c075040a028a2b5c08712e60402081c15300d6040a000c23f0001040e069823f0205132e04384cb0afe12ec03145478996021a272c5830ad61142261c047025603da252c04d0056017a003c117015a07e4000c04d0002151c27f81c3000e000c4b54001809a130c2728000838f12940e3496d8016021c4b684a68a03151c2804979841610da4bbc0a1064914ae2b7852a899b1334043458d8416110a29dc57504fd132629d851f099115d62ba8524895b151c25645758aee15d2269c4d3010d15062a0854d0b1925c6089823692cb257411a496188d60e0c24b45858b0e16144b0454f85fa028a123c05702ce091c08344fd8ade13f2297c4f5097f15bc25f4103809e021c4b981028a0b257424241278076049a263c581098d13e6282821e895f11444b2854e894b25c427e42e580ee0b92002c4f909fe129425784bb0a5e0012267c4cf010d001600280628003017c00080fe92eb01dc17b80a289c315bc270497389c225c62b784ce800b001415644dd8afe137249ac04f005602b408b805f010e24d425d408180e202024b7c15101fd14b62bf852c92db160426644f389e6061a4b5c0ff00be25a626e857f0975259e2c084d692cb161c2b44963895e13fa2afc5830abd14160438505126b15fc265456584ae1232259c4b30ac9146e2308934896f109424e41a5896e146a0d1c1a3034a117225cc4b90b092586230849692bf121c11b895d8ae6142e2c1850a896315d4258852504f512e625c8571090d256e063818a92b303ac11b495788c2121a4aac19d0049254e236849692a3060c13e494f84fa090c290c5210a27161c289450d8a1a09f42588524929b16142c38508929708a411b494981f6090a2b6c56d08a113ae23a849c81cb039422e44b5896a13aa4a3c4b10a2e090a29ec5870a7925162bb850c9287007c01083bc928306a410781ea8ac711cc07d8350841b08340f54327892610ec2c285870ac50c7e18f8091064d24ee236826b0481138e147893a855f016c157412780aa02fc0938066833f1584271419d833a067c22e493f80b60bfc15742d388861124105818f8612028a096c0bf00aa04b416980668313063c0468188927b02740c5493b80ee0bfc170439380ee0a2449d438f8726027c1c742d180aa030c168806692770bdc1704939890a0f0c49bc5730aa3160c2a84935890a12542b889338b0e1612498c465090d039e073813a925f119c243492d866a0cdc012492b834208340e441f5843a07d2494c2a70585) (q (ReplayFast.packedGroup 6 0x93c04c859a849f015c15f85d9110102662bf8099049e045427f424f849e065c2d0852f0011168612782b906b912e625c84928aff093c04c857f02261eb22bfc197049e0afc4e789c6849f065c12784ff0136025c2d08611054e0d2c30e857f0622188c3e28539072915fe12784ff0b42181a27fc2b9139a13fa2bac35f072113fe02a8800849f17640cb8099049e04bc08885750afe0afc41580ad0052017c0a184fe8aeb0afc45c424f8aea093a3d6c5a10b4915d60cb82b90136022c15f8321120914be1a585a2832f016c0cb88fe89af135c26f44ed8aea12220cbc54d032d0a3610e827e832f016c458828d0b42065c2978099015a00a427687ab80b6015c43f428d8a5e17640cb809900ae016c43d80cd023202b414644ff819a046427f452f8132050c02d857f105113b60a6852e832f015402d80570f8202643f381970a9a1f3c0a680cd0226040427084f5057227343fb80b50b42061c0a1857f0f5d13660a180a700f90e6e07884d909d90d361e584590685065e2ec805500b602643f3819704b2015402d87f701321f9c0cb80570f8204bc3e787b307360d3431287ad052e1eaa3d9c05b00aa0264075809b012e1fe400485a107221894199846506860a5c3d6c4830f660b120cbc05500b6015c3e082b9012e022c1ae8009139a1fdc0cb818d0f9d065e089839b0b49026615c809b01160c8404c81970f57016c02a87fb0fea0aec40041fd83f207f43ef452f822e14bc02f41978f560b040cb87ac80d307cc03447ab832e026402d890c89ef15e424444e7871213dc2734197857e0af404c82b90f55026615c809b011620e41a081970682026241cc34100b6214a409c19100fd1ffe209826b1349000600088d68b0b16144ab452b88ce1416282894a87e711f42954197857e0fca0cac197032a11423e4c48308a215c23dac3ab07991ece29a857a800307fc00047ad8572026c045805b064224623d5c9cd12210fce190885487df0fcc22983ee8a9b025c045854c8f530af447945d9857227322bfc08b0afd168618785a08b6b16d44438141103116d60a1813d102516a608a887e8a7311ec29c40d382a2034a2d0c3790b6916761d183c0880310043da87a9027e1eca200c4010f5a05043e44401828604f43d543c783660f1a192c097011604440c687b6855b1f343f3424f80aa1fb204cc0550f79002604c832500120ab407d83550bb6095c12742ad864a1672004c325012e022c04c8111031a100402b88628007002400182ac8b3b0d542fc440186aa270a192c09701160264088818d064a1f142d0848d0802271c4a7859b01f6095c2ec459b80ae01543e3440180b6015c15f887f022e22c204cc59b04b2167419280990f8a168415c8097011616940c685a90a72100402d839d1161167619280990f8a026c04b83948b370c9404c87c50136025c20183948133026c04c80971072100c12782790b3618043ff89cb0bd1166e04b809904f2026c1ad859d072a16b42cd826b11dd20e612c859f86aa167a3ffc59b06b6176a3dbc05700aa1eda3e6c2bf058223c23e2c05b00aa246c15f88028b53169418a85a8833f08a40cf47c3931a26422d0c09b012e1682219c3f108660fca193c46908260c9a2d0c47507290c9604d8097064a0e542d047b78f861f143db805700aa044c3df47c580ae1f0c02a87cc8f871f0c08b811910591f0e41c811510b51ee63e181130f7116862d08111012e022c0c685a106aa01543e289cd0ffd1f163e281171175273e04b808b0319273604d808b06411f1602b88828f77015c02a87c50fa6044c3dd484d8fd621cc08a884c91bb2374493c91b07ba249a2d0c3590b42093c2cd83250b5a026c04c80970b3a09e44e5c26b072a23ba127c05900ae11e4116824e8b430c942d085ac939309ac4a9827b138b149c2c745a180b2015412b85990b3a166c114826b08da125c2c4858f0a16149c11a89c504f50c961ac83250a6f169424cc3770b410c964e484990806095c2ec8537030611d404d808b00b6015c02a83550c2217ec07d87c30f820c9415385390c3914de20182571392176424c89cb0be2016c02b805506aa17b42f480fb0a6d272e201847504ae27242ec85390136022c02b83550bda0c9407d88808bb317840c185d89393126404b8359011606344e3c0550fa927160d5821703b9099e25182670a51270e2fd859f030617a2417c117023220ba24cc359011611d4201825701360d541908498929f18440c185ec8a73016c02c842507e5126604b808b031a016c02c80571246236c48c88811172045c2cd8401047e0fcc24c890a8a6f0a9c3e0452b80b2015c138822d04a5100e23a848c8803169c2cf82a70b45099e1338240862f016c02c82eb87560fc216dc40108060faa002c0050389054e0a88153129d080610081c481730c5c25f8538807300e405c806685330bac17382db053214ac29b49c1885e0ecc1f549bf851202124dec47d09390ff622e830307fa0a5417149bb8ae615441e049b9884a11ec24d49b7874a0f02150c3ab07950a6e14d82a1004926d6135827c93670f0c4c6c98d0aad12de23d84b6936301dc039836c935f25f41c8460588ee12322dec5bd12fa18122dec97d0b7a0dcc2dc460586f60dd430249ad8786143e28f850e935708a4077823693530e941e1494988e625224bec07700e6) (ReplayFast.packedGroup 6 0x47a03cc06913ea189423284830ae224cc2bc84b30ae6157c2a8805b00b2015c02a83ef10fe1f1c206807908f6189c24a85ee80f327d431284b90c46016404c805b07de103418b83f10c360e841d9862107860f0421d83f900560bb405c406993ea189423284830af212cc2b9855f0a16026402d80590bc201e430e84b907de11fc47c8623081a0c5c1d083b30c3618842e98131127224dc1fc843b09ca08dc01a836300d101e62f089f50c4a11942418573132e01e43d583db07ba01fc272813193ea189402c8057044e094c13283f30a36189a03fc9f50c4a119424185730a1602642fd85d30f2a0a7c100861a80f316944fa862508ca120c2b8853d0ae6142c04b808b00b6015c02a85d3031a01e43e0885d06a6046414140798bc227d4312899708fa189c2e985ef0136025c1ca84550b4a1194241857309de15c42c9804b07b60f7415482ab0a3608340ff8159068a0e1c22881950c2e08ac03f836b09f613f42df8131094e133c0bc80ef00f2051a4cbc05700b221aa031c99700c527d604c83550bf527ce210898693e30a7c1e544b980b601641f78539081a189c28d826508b6178413585ee88b7016c02c805708fe23e422d8252895b0a7c15040a9832212b425c4031815200c20a9c14b02a5153e01d8066818f031c2a749ef81de257a306c4290c19082e10589a2925f24bc221424d849a073412949ed875e0a741e549ad854626b247cc47f07e123d614e8335068523ae47588f5092223e24f2c07713c927ae17d839493d30814105840693b302344ec48e591ca11124f3c8e50fd5058e0b18108820f058c06f810693cb0a240124101819a0402286c50d04692626236898881a70d2c06949e193a60dba3f5c4490fd61112472c08f012210da3f5c2fd06411f1617d83208d0b23343f588e510e6001c452467b8cf61a141c3867c8d0f1a1c341c37f0d05037628b858a81b7036c06e845c8e43024404f818c8a8306cc39042e784d6146a13cc08f011a09e205cc2e70171113614382b287f30e941fc440f841209e21e8c1b30f8a11341e14201852e08021dbc40f07a109ce139842b09390ed61da83b689ef11ac07d83ff0a820d421e1c4f70785147e0c180fb10b5109621289b9088a085422144f78a3e13da3e4c4670f911e9e04384f107110a6614c89e107211e860e481dc8f3b1e743d087a68f8706cc3e149e381d6046a4a6c3ff129a259233dc381070619ea274c50b09d127862758309053126ce11481b31365277e12c84028f8708a43e149dd8892075416b49db81220e524ecc09f0641275e071810a8ac70cac1bf856293ab087421e42198436086404347a1881e1e824e9c30105c52746214831b0885273e1d583ce939b00fc0ee4995875626524d6c1b907a517de04c85f706ee17ea4c6c30106062642393c3770e4d257611882330049256610281ea8f0f0ddc3c3487b85120b8a429c231076211723bac3770ee91e56194844f0f291ece1f883ed060e0aba3cac95906850a2e012823105151df643d823a8ca31c344d586508d2f1d0c4d586968dc71b8c37d42e585ca112e22583790dc70ddc371444b8efa0dec37d42e588962574172444b86660dac225885300e11dde13589608ea703bc0bc87b28deb1bd43ca472b8e561e541ba86fe8e570dc437ac3790de91ab635686af06ea1caa356c37106f21ab23a5c3770eed1d263a4874b06e61d4a3a4c37106ee1d22225c98d089516be1bc85ae8f070ec40db83cc88971de439187830dbe0e944d6837708961a8a4d6c69f0db206cc23289388f071b7c1d2837b06f21c64225c1b31272112c3e24721935a08ea354c6a906f21c823bcc7790dce0ddc37f477986f60de43c046df8ef20ddc1bc86de8d831b043a5837b0d8d1b061bb83790d811de63bc837b0ded1ba6374878306f61c02374c37706f21ba2391c9cd0e460dec35749cd86ee0de435549cb8666271e02480470685066e0cd81ea896312c424249c3845a098a0cfc26b033d24de49b89b683370ec40cd47c984521f224ddc13704ea0dac22a849e88e308a4238845092f3088c224458d8b1a1122497c979089123be477892e934b088c051499982fa05e432b456588f215924c8c4750935263614a807192ba0b8a021c04300e125a60d98965845208d24aec2f70606110a3d9c26b0f65255e19d813906d5253e13888f388fa127a477c22912c9221e0be81790d1121ee4ae84888c6318c4364464182fa1902429c015051220e61a183591057036407b45ff813217fa3efc0990bd114ee29d8486892b11b41358494852b0a5414483ca8f9f058c06f813a8f8b259424447b38a1a252a3d7c47707d51e7620884150f3913b6276827e8f5b11d44a043d1854e0f7a0cdc19b07a105760ae80a28b9f02642e7463182f61992223c20f088d18260c186308c0f083c222429988ea127a141c44f046d02e605880b880d30a0c14c4031806201a2062c209018913660b08394805f00bc26c45d9842626621ffc26b12a503fe02780fe85c30ffc17045c18b820dec30445a1860a13722bfc43f133a1222001c0af000514be4b48060800b02f404140038006001225cc19103fe01fa230c33306d50a2e22e828b076f0edc012420d88c212e20d0c1a1041913fe0b38278833306640e4424f808a0202100c463074626ec242419787ba080204cc099032e))) (q (ReplayFast.packedGroup 6 0x22741a58858802f0eb4203400d88421112003c421080d000e00b800d000600b400383550b9d001e02580fb000e00241be849f04ca018c23980990452090c28b852506aa25442f4402d801a08f401685990b5624c42b9850b04b625940d5805900aa077a016c00d0006123c07d823d0132018c04b808b00b2015c02a818d04b61edc21e885b0f7e219c1a08229030605cc0c0886f0be600b44d381ff04da12fc28e404b8132167a006c00300c60fcc21d4003802e003404d8097072a018c02580610006016c088812b025e095403f80b90bcd016e0068017000e012c030800300c6120404d8097072a0d4c066825a8007018c498857d0a4e026c04b839501f209542a680030b5a18ac2fa818304fa099422d40038132119402d805900aa0e0c106840d015e17c400185a681f301fc2f385e3041a103405740cd926215c4499846500b6016402b838312c20834132840d04a6089c49380cc81730d1404c805900ae01541c1820d01f221a444a87db0172211a07cc05b00ae0f741fc88af10fa214405cc0ad01fe00a42974061801a005c0258063126215c449980610eee0bcc05c40cd80b6016402b88d510d20f5c1a484508173003411e848104b502be02d805907dd01861a980628097018c49885711266026c04b839500c2012c1a9406180c6026c04b839506a624c42b8893300b6016402b838312c2083447e88cd04ca103418b824b07de178a025c0590706012c4b0401786c6018a006c00d0c2600240668062801b018c04c800d02b20022006c061001a03ec04d8097072a018c02b81311105003600680610136025c1ca8063002e04c40888063012e022c02b818d0be61eec0c18841022a218200bc063001201fc12b8324801b005c0068061022203da054c46b128e2582030c0610172018c004835b0401018603185ab032a0022025c2831199001e0038061015e00240a3804b08fa17fc1ab85e500c6025c045805701f9012e0258007015e026c04b839500120184031805b015222bc0c180b90b5502a6057805b0136025c1ca804b0a9a23f2025c007015e026c04b839500120184031808b00b217fc02583570b5606340c188948097001c05780090bfe0d5c00380af028e026c04b8395001218b403085d50b2a018c045805700aa012c2d5818d03061f4c43088a5022a08e407d80f904b621042c4847f04920d042858629115222ac11d82a9005a02a20a3c007015e002430940af800e018c057861308ea033604c8158815f001c0308063012e022c02b80af026211f42f280cd01fb16ac0c6825b0a3d0336057800701730d5c2ff40af80c6001c03084750132051c1ad847900c60e0c23a85e7012e022c02b818d032a060c07d848b10b5018603185f3001211d42fa83830bd9001e03180070732018c1bc837700c216ec03180070706177423e860e80c3001c0318061072e0de422f809908aa08f4114895f01d60d0c2d98481012e022c1ab818d04b60b3c45140618b5e018a003c0af00c6026c04b806108fa0e5400383770bd5001e11e845f090e15f4293805900ae015405c827d04f605b410b86850492233c3f8800710ed02e602c805704ca09541254061813202bc03083570bb501861ed806108f6117c24385711266026405783ff06ae1802030c06308be121c2bd83db06f202e42b8853d0a2615cc2858099015e044424985cf0bb617f42c8822912ca257c06680fd00c215f4293857b0a9206141cf80b704fd03f60ba80fd04d2054c0ad40cd819a0cbc1a84061806a026402d805900aa012c07884d509b613040308267069e1f6419684a284cf0aac154826687c307041f0449386ae02ba1edc0af05e70d5c3ef40b987b602be05780970a6e022c0c6845f00c60de404c809b091e025c1ca805b00b201542d880038b0a08341018183112a22bc3e9853b05e60c5c00140af890202bc05c825b09260c942d14493815e02e422f80eb0ba214142ef40b988fa1852057c08b012e0634031845f0136016c02c805700aa124c23f847d0c5617d41ca85d70b2e16b40c1809910c2225445787d30a7603e41548115015e02e43be449380c6022c04b818d0932120412d8017001a03dc3db443d80ae173428f85ca88770ddc2ee43f980b601543fc83dd10090f6e04c83570bf10f0e11489ee86c70ddc301435386ee183a1a2c40d04190c5e1ee820c8507015c11f88728473117c24b8493047e0f742f2847f0c51080604c8146832b16b41c185a282b30d540a3c5f907061802098c62d0706184a03fc5df0706179a031c0630c2101e621e8069933a1212031c06300f201a42f0407980f227d431282550b4a24c42be85270ae6142c2f785d3013217ec0458097031a018c232805900ae015403f811f04ca1df411b822704a6114c2e289f10366186a08fc11502261f5203fc05900aa12c413e8217022607740d5877c80f327d4312846500b2015c02a81e10496085c13284b10bdd01a607d85a501320d5c2fd4063813217ec1ab806900c608a42e9406380f218743d582a9132e0f6c03481bf13ea16943128465090615ec25a85730a16154404c85fb00ae1394194832f0b3601fc03180ad023603ac1a182cf1101018e04c8593009602e403180290472174a03fc0990bf6164c02d805500960c2c03f80b900c600b41e2861b053e0b5a05cc02b094625fa03fc0b1016a) (q (ReplayFast.packedGroup 6 0x6dc012420583d6081422344db826205e40be868a88af115c26d44ef93b2256a275c5bd07a60f3415184b68317024404f818a89d30dec39244e786f61d3a270c2fb0885136e37c837b0ef5115e1bc8456863b02344ed431b86360c7405144d5842a110a265c39502ca0dba264c0491399102e199840a885f05ac051440b9396154a054c0fb01510bfe21789c105fe260a129c22d02d20594148825286a326e41a8840a898b1084221411b82f6046a25fc08f127903964a180e483b70a5c06dc7950f9103060ef81db007e030403340bb8176020a001c00301b50576001815c8673000c19c405f8006017a079c00301e507a600181e8876b000c1da44b9800625d225bc00313090926001824882db000c0b640c78006031a257c0030c1912a600189e48933000c4ae428b80060a2a249c00312d5031600180c4842b000c10a42d380060b4a051c003014500960018024890f000c49642618842134424d845508a60dac130800684ff000c2108443001a102413f8405042a114c1d643f386ee1daa1dcc913121e0d94446429b88ba000c1dc41e583ca0a6a1dbc3a7076d000e00183570bed0cfe49289a11231036e06d833f07e5117e13883ac82bb01cc0ae433b904a050c453412382460482069c22d08bd01ae03580d286730cec19c802488ff22f445883dd112d0d4e1a987e288bf04ec131443d8f3a1e8a136c43d0dca0de43bf422f85ca187a0aac91511c20fdc487405580aa00ec136405f893a055424f4029805202b408c805e81d308bc07443db87b609f222dc37908b510fe1ba843e830b061440e813d1029116e1b883770db5115e1bb86e0887f0dcc36e4019803203da21ec37706f61bf221dc843023e218a1f6c3ed0eb21bec0bc868c884b1a3c334817d0c850d3e35f81830dad03d61958387069d03ce07980f50049102e20584b682a30ecc0a8442385aa0f02069c2f101a5102e29c8424880f0e344dd4161850e05821fcc4e70201063e0c781e087e7011c4aa42ad855a23ea1f6c3ed02f6060c36643ed8c82199a1bec0fb06f90fae23b87b5039a0baa1f4c7270e5d0006000892e806313ec263803100f506f60de821703b50f9607d8244823703ec08d4211842207221edc5210481012e4228893103e219446488cb05d2012a1ebc14d030d021617b8084823703bc08d84e912950f164b782b2878304a405843ad88421272154c22105510e7e2328788872f143c1e2437d8912046c25a857a83e31bc41bd87708043008400a80f683db07c4411881f03da208214dc40d002d07a60f4829b0aed02f61678342810302f404041fb816607ea0f8c37d11be07c4460437d83e607bc45f4319850e0aba0fdc1fb099d0c1e17d8390856f0f941f4845c85230684131427f8936114c2024201802a019a0b3c307056d04960b3810e820f049408341c78446112406181e2831f06640f1416185220d0a081c4c9063102c6061854e80c7000413f82fb13b20e52000c001005700ac3b3837b0dad00ae1bc83770da9002633783770ce1000622480630002030401f835900cd000600480b10886107c4c9800100560afc3e340b18886108c13f81690729002600484430892107c4c9800106a200ac15f80b10fe6088c0c740b18886107c4c9800100560afc22480b1047e1f740e787ec8163110c20f8993000200ac15f87ed0012110c211858d0892107c4c9800106a2268c01582bf0faa053405a82ed0446073c16987dd02ca1f2c0ff806b02060a9c0e3402b8012110c211858d08920d444d18801117202b4482897905a6063c0b481651216220444781170162074c465802b08ad02c6224823f039e236a031c443083e264c00080630162244415e880081630afc15d87f480c71124221841f132600040ec8905057623da000c0090886108c2c6844906a2269448c80630ff602c4224814902d205ac0b0887f121222c408b88ff039e0002031c44903b223fa004c27f00120804031427f8812108413f899106fa00221b1c40d0616110a1adc7b50f41083610683fe86a704544244351812a024c4d741958b6a06521a4c35506410d1619e845c864b01d403982711385007600e800f0549099e23d83b304cd0c8e03a8077081502fe05f803c862f12bc1e042f383f20712164c3a308e10aa62158444851f0c7422442838cf61a1c349427f8842110c124844484db036c0124267885a0faa132c0130ab5092e33a837b0c75082e240835c82ab0c24105415188f610b41f6414b82a2052c0aa88608493264410a84ea80630dec0184243883e260a11cc2f9056908364e289b48353236448b83dd124105060d48141027a205a0d4c811028622120cac809107a04fc41a418d9086202c09f8836830b050c0a0888a80d301a421f4175803e03da0b6c3ad13d225ca0b1c35f0275056e164858681af035c2c14159811a027c19141478022051a0a9c1690219051e01082a482631be431f81830d95037e06f816282430434085808d0022019a07ec2ff051e0ada07cc383019b03340c1817d0c710336330817b0d8502e605c875f0cda05ec36940b981721c040bc86928173060c0be8646815f013c028824481371384254832d0201026609080d70215025e0b3810c811701240dd407f853e0f4a030c3790e31016e0d4849680b311b44a3895280af0134265404b805e131407f402d913e) (ReplayFast.packedGroup 6 0x4be0978188852b0bec2174175802605d2137c35f071d06f60d581bc81bb11b412080dd12a507361d58477039909863b183770ed1090e1d98243127e1eba10ac271093905ee11d872282db05ec2688421060215dc2218445137e0e340b6417b852a0b8c4e9830309410476137817b023a1d6a042c421081209fc00684c501920bdc0428261000e114c10a83ac84c3124c1c68260810b09fc26280850046005414a81bb06f9104639081df12f610d2200c0cd0cf90926220824884a31c8412843f9811e15ba1fbc83f0fa2045442f434f869e05ec0bc874684030ad4159809104010fc60b082b287db15941ae43df8666015a008c01f002206ea1e3c1790dd50586010816087871e1c3d243bf92120f7446843b786f21a821d2c52106f9022e132808a86fb01840cb86de80c30e9439183d100c20df435543a988fa117a1d2c72306ee0dec1e886a286fb0f4434f437186e210fa04dc04f01350dd628783c686e7030c3f5433989520ce20cbc3fb0b7a0f341e982a3096e015c0b9c13902e5005e2108016832305940514031832200c40cb436382ae0fe2092c0c90641043e08781250a09084641787b881db072410880ec848f1604123849e86af054c24f420b82ca127a0ffc1ff0415072e0e584448307060c0bc86a285cf0b9c1ab81830dfd0d5e33582e70da10d4e05081c885730ae43224141807e0d0a08fc141023e1ef2141c61f05050c8e01f806686271e7c1bb878485e71c8426c41df811e024421a406d83c601b40ef42e782f605e43ae42b98d2205f433542ad814210aa155c09d011a089208bc7ed114e045c43a428b86a621b20cac3650ff9050621d8119022e20c209fc19508020af40a0880b051604fc419428b90760af441e426d915a1fd408b8878823f047c3e3420b8ce619bc189867083ff07fc34783110ce9081e08a887083ff0c3c18a867880d707e403541db857a235a0aac1ff02aa0af40ed41ff8ffa1f841fb8806839b07343d941db923a245c1fb88e282ef0ab40bb87a90fd107160c8803105e506063f68905057e23fa0bfc993134226420bbc7cd05761f9202bc057077e0de41ba877082e70ccc0b8828906dd03b6109849c806b0fc401a844a80af0dec1b983770de100d639186c102e600d402b826d06ae00ac0bb8467090a15cc285894b01d60b9c37488f50af21514076845708f606041bc837b06ea182c0bf87708303119c24285730a16252c07588f50302170c36e837302fe1bc20c0c8f506ee0dc42dc86db02ff0ccc4c58171054604e4145405788ce12140b988ef035601fc3da802b08ae0e9c1e1829702ee119c24285790a8a0e9c299805682e71b7c0ed872282e30ccc4f0846082df05ec387411d82f209ba06dc971131101b610381c880af0a9c494836307bd00d601a83f0806f195c1bb8654806b082c208803500ae1b042978483006e0e9c0c4829f09020f0c12d83a5114d00de0c4848109b600da02bc48103120fb401bc25b114d00d610584110a5e00d40b780db07c214ec24185790a8a0aac19182b90af612d42b8853d0ae6157c2a889a9136e01b401b829702e2047424185790a8a0aac191857b096a015c075898b0e9105c60b9863481b705bc01a820b082214bc241857b096a05dc06d81ff0389036e29784830af215141558323057215ec25a85730abe142c2a889a9136e01b401b829701b605c40bf818082e305c4075898b0d59060631d83770c6d05de1db86eb06ee1b620b7c3a907d104761bc866280af03ec1be811d02de05dc02b417381f61b1c2b186c5131603ac1be811d030205cc02b43e18d860de43a8417f86f60de433a417181f60df408e817102fe015a155c3a7082e0aac1ef43b786f60de43b64323874e10641f04035882214bc24185730a1611ac29784830ae20c8c01a83b703b613a2191c6ef0e520c8c340446b8e121a644d583e8806b14b434a80350e610f0e2b9850b0ae21e54238403591de00d429543bf8a921b6a1dbc6b103b61c0a137c6cf03061bf2098c13109b6139a06dc8ef052e0efc06d425389f6221c318875683d309bc12940f588d603d204dc0d5013501d603a81e88647119c1e1416d864605b2076c46f076d00d601a8513045202bc07644fb8d9218f40c186f68823082c240825b0312229c24485730a16104414f89cf03561c8c4b283f088230fb420886df03b613ec32c86b302f61cda27dc4fb06f2153227dc6b7030618ca208c6a9074b266430486ae83b712242b9850b0aa20e940ed89b6875312242b9850b07520f4434b87048753194435242459226246c15e880283ff0a5c1f886df08ce24dc22541c583fe147a076c0ed038907fe07d82450dee1b241b8818303fe1bca122c37906ea1d5c3c8888703ff278c4c541c58a2603ec4a48245032207fc0e284fb094e0ea4196845085cf1044173454986e21b7210ac215093514e61c6861e826b08cc13a813504c514be23185388a4306ac29783f18a4215221dac3b507e115360bc865a8a931ad41bb86b68a771d341bd86c88a731194233873c8a6f0aa40e4412b82560d0a290c3790a4114be47787228a430dec39c451f8c7a0dec33b451d8a12144c49d451b845a1172282c169093d0d161e4834488570244112416782ce24d424d42eb87560bac14387b284ef09dc21589bc89fb0ddc1bd86f886730ce41b444478372)))) (q (q (ReplayFast.packedGroup 6 0x39c07240658056077405282cb0022130c158813b027d010e2de831b06a2030c25784b90f8a1584034804300c206a4117803505b20192081c1030685056e0f680f6800f0d44495800708a60eec076411186a21e0c29b40e9861e00aa032c0e906f20192021c04306250416021872a81ff010c3bc40e980861e02032c0430dcd01861e1804386fa018436f815b00860c0c1e5404389020a7c1ae85bd053e0e940d584890ae6142c391823504aa080c2268043104a056c4cf8111045608ec01589ed047a06dc4d68487088e0414074887501fe229c0c584ef097e0574032818081ff050c26b80fe82b712242b9850b035603ac0bd413d86d600d209ac333006903ce210847d002d035e4c5803481970da401a40bb88c200d2052c4c903ba0cf42a940a388e60f9200ac013002a0ef2049c9c70aa502260bb802a80ff08a4135850c80fb0c44015406b816601e201ac45b03e100ce059814f00f100b61f385d900460ac2000c003005a000401a831d13d60b4a000c355013e0734016800100c60c8409288e4805b00b403581d3091a114c1e5805703721e0c019406b80ae0fec117405f8682047a023c15f081d00b6016844905aa0dca016c02d08920b3422282fd02b60a841d6402d86aa011c0168577088a000c4f3404787d61812016c449059e017c2458047005a0fea02fc1e1033a078a023c449059e111417e83f9000610da01ac093012a0e52019c957053900960b6816505a5005e222849d09aa126a004c041014612bc22282090939000e2de8033000611144f882e1051e27c44d68034800700cc00481fd002e27b43f5808900ae0ccc1ae800313160a8c0b984b7027a0092019c1fd13da010401984ad053e01fc0b389dd0882032424e849b02d608244d78294806707f4004803300ae25f41ae800393da03cc1d883cb00060f32019c1fd0082049421c801713da0b8c1578047006602ec0cb81d5030223fc482884f104a267c48182ed06760ba403e404783fa01042de805e80670d3400b81fd00820a8c0e983cd07620d5c2de8032808310a427089408067088c0928035088500260fe83550806005c1398009067a214c1ab802d0066088c0348041088500d601a84b6808316f42758035826a12ba019c3cd05461fac2248089018612dc0b9819106b500b615189ed068a074c24c80890fd500260fe827306b206244f6835106aa05fc2018017091e0f2c1e9819b08b20c0c4e38047008206740eb81d301ae20e406581350fd611240b88307014a083c0198261006a00241bf834f005a1c52019c189073603dc0a781db006623a447181ef105100ce03582bd032600cc3d8420f848a0624004834f117507f600b81fd08ea11f410841fd88a627b41e683cb002e25f40b984468327014415e82f105021f840fe819303c9076e46981db0fb9080e24485730a16065c0d58723046a089c4ca8335066e16f4223400b84b6002a0fdc25b09e507de12d81fa83cf096c3d3409b84b6026a0f2c25b12d9070e12d8218835b096c251411984b615aa071c25b094d021e12d8086816b096c26640b184b614a2053c25b099d021612d84d280f3096c27c407584b6070a035c88d11ce09b443c806b11a501a619087c50f5900d60538069006a0e4c0154035806a0fcc3b24035806a01d4138847d075223cc4e881e9072100d601a80850162065c0d580788163046405a80b10e1502d61e882b880f31cb4477874080eb1dd43c9406985321bd4053872305720f4417b8069081a01d4159875480eb065c0d58075006a10b40f2407588fa08b4138824d00ea1f3c131407585c2083c22e806f01c601d2034c21507a200d41fa82670eaa1cfc12d8467043a0f4430c88ef096214ac242807900d206b410182690ae615f417785030a4e0a3405a84d30a02079c0fb81430de5099e01a8197130e06ac271826703cb23bc39a82e703c90bde3a2821d05ee1daa159c21d056601e2173c46508c61e2a15cc3b70e3d0ace17b839e85330d543b2835507e504663c883770ee5029e3a58796805f04640538143029e00a425e84c1098e12ac017425d8fba1fec1ee8806832311e4138894f075207a414c416d85f6064200bc01713e609740b6425b8b820de41bb85b681630f44391401981620b441a1400f801e0062108c0350e55060e10883f682fb096c0c488a7074a0b9c15c416f811e25da0b0c37512d1050615982b500460d4a062c161055d017e062805e80cf050403340f781ee18bc324817d0c9903de0c1816f0d3900b607b802d03de226444d834b10ad0126024855286731e743cd41f5875607d20e6c2a1039718140e581cc853b26c419c40a98152113c27b41cd85420a740e642ff88ee0bfc1c741f588ee0bac1e741e5890a15cc2bc8503096607d40f289d4875b0ac422683af07950e7612a835c839b18140e687b4873722c445682bd0fa90e4e1aa872a842b11f410a4243883e090a0cec565033903de40d881906962032023c04701ed0d5e0f589590c0d025e04b835681a709c4069438f87560f2c26e83ea860711641e483428597008c00a81ba84271af420986b883970b2c1f5419d8332084c0e5413d833a0f32099c4cb071d033e067813d073604ca094c35f0725040e094854e815708a428e894a80fb02ac081807c805f15a4017430183560fea17bc57f073a13b208ec11d0849) (q (ReplayFast.packedGroup 6 0x83403589c880ff000413581550c9e171c03f40bd84d6055432985c900ff00cc4a440618e3a000438d405b87c211a413587c3074608a420d8413083a1034061805107ba00cc4c4805b04f6148c292850b09ca14c411b83290e3a03040758115088602f4185806080b7106c1f0846904d61f0c20e841301860144019898900d60834114827d0a46142c11b83a309ca01fc02d83770e2d01ae0a6806a8067069428b858f0a4a125c13e803304f5030e1d1822904d611a4073824101ba053c28c85170a8a14941f1827b00a601aa060c00107c2055401b867f0c9606cc2228217033d00460698010817f05dc00840b382d6004204cc099002102be0e880108153057400840a783b20042044c1cf0021021e0eb801080fb056c219407985ae0172037c12f002101b6218830502c9016e17a834702ae03442a881b5035e0d842ce8389050a038c2a14059874601640d781b50166016c0d9822908da01b40288053015e14642a283e280db02cc02c814f045201e404387ff09560e642c4858b030e142c28b80da80b7053c114846d05ea0e1424a85890b16142c272851712962624089809b09ea0f5a02cc3a304d608a4236894d07fe037402c805b041a06bc0d981b50b1201440e0814d0166142c4a58971013613d428380a7030e087c186832680bb0394054403d87c2100406683c680230554008813f07d9004609f815500ba05b4000803d02460044085405d82aa0172012c0410049017601e810d020e056c04e805d0556063a02ec03d027e048a01ec13f02da055402e8001007a01b4095816f011101b602e800102820ad415681e0807b01b402e815f000202fc100803d0186077c13c831d120a1ba40c5807d02fd01b602e816d027e1e0c1e9806d02aa01bc06040898192063a037c1c9011e0c8a02ec15501d200dc0c9805d0cfe197433286890706063202ec05d02aa03a401b816d00de1a2c32d83a313661932037c8a702aa022403781308113229c1cc890680df055409f899311fe00b4066405d82da04fc0aa8721056a03a40448251120a03cc02e806f03fd03ce09f815504a205b4390813f056a04aa044c155027e0d040938251011103a60aa813f0326123c0b680e90e4205f415a811701e60d04093808881e7241409f81550e420ad424782f301e601bc2088139025a06244754139909a0a2c24887ee80df04fc15a8155020e112422a822306860a5c191806f0301045e0aa813f04a103a64538155027e045c07484230326123c16880d704de00e40ca880f105a21cc0a18138832b045c07484230226213a074c16d02aa04fc08b8201120a23fc03ec13f00ae21d445388f702260d04427403581d200d403e40e980061e34074876e8327057c374419180060c7a0c6c22904d625344e481bd01b90326064822480fb01f43b6418b82aa04fc18f81ff1209062602b88fe830b0ce4209843c830323c419187e682ff23f4480849111d905f613c854a819724fc4c980ca82f7027c0b140ff870e1ba2054c0a91221001e00380fe8003000407f417785fe03fa0b9c1f501fd05c612180fe82db181407f416b87d603fa031c06301fd059e4c680fe82cb264407f415f880603fa0aec48b01fd056e23b80fe820f123407f40d381fe095c12c810702a6034a09bc02d08260cfa050c09f0122028417d813682232604088415586b203fa09fc35501fd04f62b280fe827706140c64139870e0e04375401f839603fa008c01f002201b209bc4b900d1039609b87f500ae1fea054c919009e2002020c0a90772010407241378082010c4864081810203fa095c06f11fd01de03b86830d2501de1c383810cf901ce0398076822324fc034410589320a6a079c043040e212a037c06f0fd903b601189d30279039e114846d07b50396447892306ca247a070c8b711660d94444407780ee008a06cc0d902c5034e4eb813c818f275c08580e108b902a640181950f95029645c88b100861f52045c38304d602a2040c355063d01be021890480d304d4065402b858a00aa032c2c300550186163802a80af0aec015404f857a00aa021c2bf00550106160802a806b0c54015402d854e00aa012c36d0069008e1b7803480370b7c01a4017826e00d200ac2dd0069004e1c58034801b04e401a40078002001a005c04f001500261cd802a8007000c002c47501fd000e00184490446110c2de84af000a0e3402b400786aa0992002c49b093e09d4257400386a20014003847d04ee000c1928271045a03cc4a7829103d202941b380250636068c22e80150aca06ec1ce81c6800f00141a88007001a09cc0768231001209d4105829080130d44076801b002e11040208013010204440cc892b00120c6c06380c3005600b4132839b02b6277c07f400d800a001c23a806106a224ac00185bd055207240cc802300e2003429c8104801b11d41a88455063600ac11c8265068605f4211800d02aa11040f14005800a027c0468349000a101c082400d88aa04aa002c2a9000a003413f80c90971001602185bd000a0c6c27780ff049201a4048806f00ca1b8a037c35100ca01bc27e86e080df00041a883a703ba01bc04582cb056200044ef847500221234261802b01ca034c1cd824701ee094c08f8037136618ca072c4750002102a032c00108ea12341a88065006a102c0ee406588ea0d7c03240a58276) (ReplayFast.packedGroup 6 0x112422180a7084e03141ca887b023e0a0c015400b8102001400189eb027e05c4172837100d100260aa813f06820024415803b001601e4006800f01b200444f5801300d1004609f834102aa0024415803b0016064403c400f827e0554004882b00760d0400589d900f100360aa8009105600ec1a0800b00f2027c06c80a08017002409f8155004224fc157856d00d2027c06c4009800a04fc0ad815502ea003c010834101d60f7c150800b018a00241e080a70a9e02bc02a8449011e01f40a883a101da00340aa825301ee1504391400982aa04fc00580c5068201e418f800502b605541a082a100de04fc00580c50012094c07b8723036600f41ef80930042000c0b88071017204cc0348387006d002e002813f02aa0084048854f0016159c17e831f07de02243f5400b800a04fc0aa8021068201e449f806d0ada0104014400582aa04fc0028011014e002a008c3df0031002e002813f010e00e400582b5002200f4098802d118e20a447481f301ed0046002813f010e00e400582b500de22e445888a11126207402b88ad064602bc0478897089200c40e288bd005a00d421a400d810e00e403788b911622284449881d1116014c02b82ed016e22b41a08323027a02bc09d808d0242225c03d857503f2131c0a580b4801704fc00283df012205540084005800a04fc054800b078a08e449f844d13260ad41198024801704fc0aa800500de0034052800b04de00ac07f803c801702a40aa813d012e04fc0068079068201bc08f80a5001605540ff803d026200b448c400d8102002e0aa813f002e0054002800304de01bc06f800b001a22ec02f8076802f05541f84015800a000c137813f002a08e449f844d008100560aa8005000609bc09f806f001600340528129117622d41b2888a801b0014001826f027e00f409880ff005a246a005c003027e00140378032800b04fc00280690176002c006801387be02a418f8125088a097c1fe400d8016001403480fd017600341ef807300de01e401580a5015205541a080df007a04c408f802d002a005c009800303fd005e42a87f7005e209a00ac28907be0114082887a80270554002806901fa01bc05280b90176037c03c8341023e00ac07c824a8017001403480fd017601bc05080150036059c03c80a500e205541a0811d01be00f405c8131023e07fc09b400580de001418280a100260c2409f80a502aa00f405c8131005a002c48e400587be00140118017063a0e540b4813f01fa0c8402e804700c621ea00bc003027a05540a98046800b003400b8395000a000c09e810f008f04fc4c9815500de0c7c052805d007a04c41a0811f005a07fc48c402582f60092021c11f03fd00de46187d7009e2312019c26f001200f407f891b1226013c4014029826a24fc01480688057248c4018043123500a6182893f026500461918102801704fc09e80110016104c1ea821306f61cea008c13d02aa0044005841507aa123c206802907d200dc0318443088a018404488dd09220efc023847f02f21a9a014c001027a055400584150052197c3a1899b0e1a150407786ba8053002c09e840d0022106c20e83d5091e018c221844500c2085c11080a70112097446e8491077e09ec20784ff008e148c0a4850b009a11fc05680850162258c25d8029047601d4409886a8023002c09e873306ee1cda005c723001601641ee803300ca0ca41d183d507c20cac196832f00d60a5c2ce805b0aaa155c0da81ad0a6a144425d894b027e032c0158051002216a2035c32b065208f43ca83430a12026409f8933019621fc11f834712a501961d1822908d20b2427283170a1214fc14b894b01d6035c07a83e080b70e5c4b2405180ca1294015403380b2014403f800b074608a420d8413083a11a4135803313120304035852309ca0d1c02d4059801608a420e808b04d624ec05580e70a2a145c285852512ca09ec0a280588117002c09f807f074608a420a841308d20f541f0802d07c615642ae84e5034a0ca419582410146124438980cb1236018c0aa866680ff1f0c005406185f2263c15882930809002e030800b02aa19943ab83e102361b22030c00b082610540008761081a01842848513130e08a40aa866907c208f41ea840d129203ec05180fd09220f7443f8153124d018618089648017105420983d5091e002c000815500fe259403081ab07f61a6c045818480ff08a428489450a26030c49d4061800225940d583fb0f1d002e03082290836104c20e8469081a01fc02883d9037e02f44c480c3128a151c4b2894b0362026c4e480c9068e055c06a81010016137c198896701e20de41b140c993920d1c3a986ec813701842068469083a104c20d807f018625144b281b100a20f640df80bd131208a42a380d51296085c10d809b041a055c1a381190ea61114383409b829a25c404d81f6818711a420e841b00c201441ec81bf017a262413585250b1609f413d83ff0436053c11483990186252c2848451068e0d840f340c3822605140fd40bd84d608a428a81a50a2e142c272858f0a4a25944a580d107fe09f413d81b1029e086c0e181e509e20cb41988399071101fe13582291276039c06e85170a4a09ec10b8399088a1e62030c41300c21c44000871280c3104c03f806080d709f4035827a80ff08a420d8413083a11a403f80bc8183))) (q (ReplayFast.packedGroup 3 0x58428d80c700950036005808d0012055409f83df00cd002e0048005027e056c1ef8343001e0c64143809500160bac1518499056d002e0028155027e0f7c0048343001e0c64048832300da0a1c08885a1127e0034005806f028e0a940848163004e005407088550306033c03b8890802b00240aa813f00de010a007c011001d004e002813f02e602fc0d0401187be00140ad80b30125003e1ef80090686003c00f8004801f0f7c0048343001a002c0aa813f00de051c00e8109001e029408f82530e4603dc0ff81b31195003e002815b007e02bc1da400d800a0554005813f00020f7c0048343028e04240b8800300de) (q (ReplayFast.packedGroup 2 0x4fc03783df000605c44ec8079014a21ec01e813300d203fc01540018012001409f817100020034005808d02b6055403783df13b2020c03c80a5000e012407b820503d90026006806f000a04fc0ad800b02b202943918079052e023404e800902aa0f7c127801101ee07b40d3801303d6094c1d982db0366) (ReplayFast.packedGroup 0 0x27e0554005809f018a002c00082ab001a002c04f800502aa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13848 : (runProg 6 (evenMask 217) (s13848,get4 s13848 0) p13848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h84 h93 h94 h102 h106 h107 h108 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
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
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have good : Claims4 f s13848 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6876 u52 52) u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1148 7),Z2761,Z4510⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z7285 u52 52) u116 116),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,(R u1 Z1663 1),Z3071,(R Z4871 u107 107)⟩,⟨⟨Z515,(R Z7753 u28 28),Z515,Z515⟩,(R u71 Z2018 71),Z3524,(R (R Z5041 u78 78) u112 112)⟩,⟨Z776,Z2404,Z3868,(R (R Z5736 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z6980 u52 52) u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z1215 84),Z2853,(R Z4658 u112 112)⟩,⟨⟨(R u71 Z332 71),(R (R Z7442 u52 52) u116 116),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1754,(R (R Z3261 u125 125) u128 128),(R (R Z4929 u78 78) u86 86)⟩,⟨⟨Z575,(R (R Z7842 u52 52) u116 116),Z575,Z575⟩,(R (R Z2078 u102 102) u112 112),Z3614,(R (R (R Z5345 u90 90) u96 96) u112 112)⟩,⟨(R u65 Z849 65),Z2507,(R Z4006 u102 102),(R Z5846 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7079,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1363 u28 28),Z2914,(R Z4747 u78 78)⟩,⟨⟨(R u71 Z366 71),(R (R Z7520 u52 52) u116 116),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1831,Z3355,(R (R (R Z4980 u78 78) u96 96) u102 102)⟩,⟨Z657,(R u108 (R u106 Z2177 106) 108),Z3722,Z5485⟩,⟨Z935,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4095 u78 78) u112 112),Z6757⟩⟩,⟨⟨⟨Z163,Z7199,Z163,Z163⟩,(R u93 Z1487 93),(R u57 Z3019 57),(R (R Z4829 u96 96) u107 107)⟩,⟨⟨(R u65 Z427 65),(R (R Z7665 u52 52) u116 116),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1919 u102 102),Z3425,(R (R Z5007 u78 78) u102 102)⟩,⟨(R u71 Z740 71),(R u46 Z2296 46),Z3823,(R Z5647 u96 96)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z2635 u52 52),(R Z4342 u112 112),(R (R Z6827 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6894,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1163 71),(R (R Z2769 u118 118) u125 125),(R (R Z4527 u102 102) u112 112)⟩,⟨⟨(R u71 Z318 71),Z7302,(R u71 Z318 71),(R u71 Z318 71)⟩,(R u65 Z1692 65),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4883 u112 112)⟩,⟨⟨(R Z541 u107 107),(R (R Z7780 u52 52) u116 116),(R Z541 u107 107),(R Z541 u107 107)⟩,(R u71 Z2023 71),Z3563,(R Z5047 u78 78)⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z2423,Z3882,(R (R Z5789 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7020 u52 52) u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u57 Z1239 57),Z2859,Z4702⟩,⟨⟨(R u7 Z337 7),Z7458,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1779,Z3321,(R (R (R Z4939 u78 78) u90 90) u96 96)⟩,⟨(R u108 Z587 108),Z2083,Z3620,(R (R Z5385 u90 90) u107 107)⟩,⟨(R u65 Z856 65),(R u57 Z2524 57),Z4038,Z6713⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7128 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1374,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z4771 u86 86) u96 96)⟩,⟨⟨(R u71 Z370 71),(R (R Z7555 u52 52) u116 116),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1845,Z3380,(R (R Z4985 u78 78) u96 96)⟩,⟨Z705,Z2204,Z3757,(R (R Z5600 u96 96) u102 102)⟩,⟨Z969,Z2596,(R Z4241 u86 86),Z6764⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7224,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1559,(R u57 Z3029 57),(R Z4835 u96 96)⟩,⟨⟨Z436,(R (R Z7716 u52 52) u116 116),Z436,Z436⟩,Z1928,Z3433,(R (R Z5011 u78 78) u102 102)⟩,⟨(R u71 Z749 71),(R (R Z2342 u110 110) u125 125),Z3833,(R (R Z5673 u107 107) u112 112)⟩,⟨(R u93 Z1067 93),Z2659,(R Z4422 u96 96),(R Z6843 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6924,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1172 71),Z2827,(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R u71 Z322 71),(R (R Z7395 u52 52) u116 116),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u65 Z1700 65),Z3231,(R Z4887 u112 112)⟩,⟨⟨Z546,(R (R Z7810 u52 52) u116 116),Z546,Z546⟩,Z2042,Z3570,(R (R Z5241 u86 86) u96 96)⟩,⟨(R u1 Z814 1),(R (R Z2449 u107 107) u112 112),Z3927,(R Z5817 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7051 u52 52) u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u121 (R u93 Z1279 93) 121),Z2868,(R (R Z4735 u78 78) u90 90)⟩,⟨⟨(R u7 Z341 7),(R (R Z7472 u52 52) u116 116),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1814,Z3333,(R (R Z4947 u78 78) u90 90)⟩,⟨Z599,(R u57 Z2100 57),Z3654,(R Z5403 u90 90)⟩,⟨Z881,(R u121 Z2542 121),(R (R Z4070 u78 78) u96 96),(R (R Z6729 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7155,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1392,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4780 u86 86)⟩,⟨⟨(R u1 Z396 1),(R (R Z7603 u52 52) u116 116),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1857,Z3386,(R (R Z4989 u78 78) u96 96)⟩,⟨(R u7 Z716 7),(R Z2212 u44 44),Z3776,(R (R (R Z5618 u96 96) u107 107) u112 112)⟩,⟨(R u84 Z1004 84),(R (R Z2611 u118 118) u122 122),(R (R Z4278 u90 90) u107 107),Z6788⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7250 u28 28),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u93 Z1592 93),(R u57 Z3033 57),(R Z4842 u112 112)⟩,⟨⟨(R Z462 u42 42),(R Z7741 u28 28),(R Z462 u42 42),(R Z462 u42 42)⟩,(R u7 Z1995 7),Z3465,(R (R Z5029 u78 78) u112 112)⟩,⟨Z764,(R u62 (R u46 Z2351 46) 62),Z3858,(R (R Z5725 u102 102) u112 112)⟩,⟨Z1082,(R Z2663 u116 116),(R Z4450 u96 96),Z6853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6939,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1184,Z2838,Z4625⟩,⟨⟨(R u71 Z328 71),Z7427,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1734 u42 42),Z3257,Z4894⟩,⟨⟨Z557,(R (R Z7825 u52 52) u116 116),Z557,Z557⟩,Z2053,Z3577,(R (R (R Z5261 u86 86) u102 102) u112 112)⟩,⟨(R u65 Z840 65),(R u46 Z2458 46),(R Z3986 u90 90),(R Z5840 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7072 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1312 u28 28) u58 58),Z2878,(R (R Z4742 u78 78) u107 107)⟩,⟨⟨(R u71 Z361 71),(R (R Z7481 u52 52) u116 116),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1818,Z3341,(R Z4961 u78 78)⟩,⟨(R u93 Z644 93),(R u121 Z2126 121),Z3691,(R (R Z5457 u102 102) u112 112)⟩,⟨(R u84 Z906 84),(R u121 Z2550 121),(R (R Z4080 u78 78) u102 102),Z6743⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7191,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1440 84),(R u121 Z2961 121),(R Z4800 u96 96)⟩,⟨⟨(R u65 Z418 65),(R (R Z7621 u52 52) u116 116),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1879,Z3415,(R (R (R Z5003 u78 78) u102 102) u107 107)⟩,⟨(R u7 Z725 7),(R u108 (R u106 Z2284 106) 108),Z3786,(R (R Z5634 u96 96) u112 112)⟩,⟨(R u84 Z1013 84),Z2626,(R Z4318 u96 96),Z6811⟩⟩,⟨⟨⟨Z258,(R (R Z7270 u52 52) u116 116),Z258,Z258⟩,(R Z1604 u96 96),(R u121 Z3048 121),(R Z4856 u102 102)⟩,⟨⟨Z497,(R Z7747 u28 28),Z497,Z497⟩,(R u71 Z2010 71),Z3498,(R (R Z5037 u78 78) u112 112)⟩,⟨Z770,(R u62 (R u46 Z2364 46) 62),Z3862,(R (R Z5732 u102 102) u112 112)⟩,⟨(R u7 Z1135 7),(R (R Z2740 u54 54) u61 61),(R Z4478 u107 107),Z6866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6881 u52 52) u116 116),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1149 7),Z2764,(R (R Z4518 u102 102) u107 107)⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R (R Z7290 u52 52) u116 116),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,(R u1 Z1666 1),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4875 u107 107)⟩,⟨⟨Z519,(R (R (R Z7757 u28 28) u52 52) u116 116),Z519,Z519⟩,(R u71 Z2019 71),Z3528,(R Z5042 u78 78)⟩,⟨Z777,Z2407,Z3875,(R (R Z5737 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z6990 u52 52) u116 116),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1227 84),Z2854,(R Z4662 u112 112)⟩,⟨⟨(R u71 Z333 71),(R Z7448 u28 28),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u106 Z1758 106),Z3317,(R (R (R Z4930 u78 78) u86 86) u112 112)⟩,⟨⟨(R u108 Z581 108),(R (R Z7846 u52 52) u116 116),(R u108 Z581 108),(R u108 Z581 108)⟩,(R Z2079 u102 102),Z3615,(R (R (R Z5366 u90 90) u102 102) u112 112)⟩,⟨(R u65 Z851 65),(R u57 Z2509 57),(R Z4014 u107 107),(R Z5847 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7080 u52 52) u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1364 u28 28),(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z4748 u78 78)⟩,⟨⟨(R u71 Z367 71),Z7543,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1839 u44 44) u52 52),Z3357,(R (R (R Z4982 u78 78) u96 96) u107 107)⟩,⟨Z663,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3752,Z5495⟩,⟨(R Z938 u20 20),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4096 u78 78) u112 112),Z6759⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z7200 u52 52) u116 116),(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R u93 Z1499 93) u125 125),(R u57 Z3020 57),(R (R Z4831 u96 96) u112 112)⟩,⟨⟨(R u65 Z428 65),(R (R Z7671 u52 52) u116 116),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1920 u102 102),Z3427,(R (R Z5008 u78 78) u102 102)⟩,⟨(R u71 Z742 71),(R u46 Z2300 46),Z3826,(R (R Z5654 u102 102) u107 107)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z2637 u52 52),Z4350,(R Z6839 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6899 u52 52) u116 116),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u71 Z1165 71),(R (R Z2770 u118 118) u125 125),(R (R Z4528 u102 102) u112 112)⟩,⟨⟨(R u71 Z319 71),(R (R Z7305 u52 52) u116 116),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u65 Z1694 65),(R u108 Z3107 108),(R Z4884 u112 112)⟩,⟨⟨(R Z543 u107 107),(R (R Z7789 u52 52) u116 116),(R Z543 u107 107),(R Z543 u107 107)⟩,Z2030,Z3564,(R (R Z5200 u86 86) u90 90)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z2441,Z3883,(R Z5791 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7029 u52 52) u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 Z1245 57),Z2860,Z4706⟩,⟨⟨(R u7 Z338 7),Z7465,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1782,Z3323,(R (R (R Z4941 u78 78) u90 90) u102 102)⟩,⟨(R u108 Z588 108),(R u57 Z2095 57),Z3635,(R (R Z5390 u90 90) u112 112)⟩,⟨Z864,(R u121 Z2535 121),Z4042,Z6715⟩⟩,⟨⟨⟨Z88,(R Z7130 u28 28),Z88,Z88⟩,Z1388,(R u57 Z2941 57),(R (R Z4775 u86 86) u107 107)⟩,⟨⟨Z387,(R (R Z7559 u52 52) u116 116),Z387,Z387⟩,(R u108 Z1846 108),Z3382,(R (R Z4986 u78 78) u96 96)⟩,⟨(R u7 Z707 7),Z2207,Z3762,(R (R (R Z5601 u96 96) u102 102) u112 112)⟩,⟨(R u84 Z997 84),(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z4254 u90 90),(R (R Z6777 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z7225 u52 52) u116 116),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1560,(R u57 Z3030 57),(R Z4836 u96 96)⟩,⟨⟨Z440,(R Z7733 u28 28),Z440,Z440⟩,(R u7 Z1981 7),Z3437,(R (R (R Z5022 u78 78) u107 107) u112 112)⟩,⟨(R u71 Z751 71),(R (R Z2344 u110 110) u125 125),Z3835,(R Z5680 u112 112)⟩,⟨(R Z1072 u86 86),(R Z2660 u116 116),(R (R Z4426 u96 96) u102 102),(R Z6845 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6925,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1174 71),Z2830,(R Z4614 u107 107)⟩,⟨⟨(R u71 Z324 71),(R (R Z7409 u52 52) u116 116),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u65 Z1701 65),(R (R Z3232 u61 61) u64 64),(R Z4888 u112 112)⟩,⟨⟨Z547,(R (R Z7815 u52 52) u116 116),Z547,Z547⟩,Z2044,Z3572,(R (R Z5244 u86 86) u96 96)⟩,⟨(R u1 Z823 1),(R (R Z2450 u107 107) u112 112),(R Z3947 u112 112),(R Z5820 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7060,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u121 (R u93 Z1280 93) 121),Z2875,(R Z4736 u78 78)⟩,⟨⟨(R u7 Z342 7),Z7474,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1815 u107 107),Z3335,(R (R Z4953 u78 78) u96 96)⟩,⟨(R Z620 u29 29),(R u121 (R u106 Z2115 106) 121),Z3656,(R (R Z5432 u96 96) u102 102)⟩,⟨Z882,(R u121 Z2544 121),(R Z4074 u78 78),Z6732⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z7156 u52 52) u116 116),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1393,(R u121 Z2955 121),(R Z4781 u86 86)⟩,⟨⟨(R u1 Z398 1),(R (R Z7610 u52 52) u116 116),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u108 Z1859 108),Z3388,(R (R Z4990 u78 78) u96 96)⟩,⟨(R u7 Z719 7),(R Z2213 u44 44),Z3780,(R (R Z5625 u96 96) u112 112)⟩,⟨(R u84 Z1007 84),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z4286 u90 90) u112 112),Z6790⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z7254 u28 28),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u93 Z1594 93),(R u57 Z3034 57),Z4846⟩,⟨⟨(R u106 Z470 106),(R Z7743 u28 28),(R u106 Z470 106),(R u106 Z470 106)⟩,(R u7 Z1996 7),Z3469,(R Z5030 u78 78)⟩,⟨Z765,(R u62 (R u46 Z2356 46) 62),Z3859,(R Z5726 u102 102)⟩,⟨Z1088,(R Z2664 u116 116),(R Z4462 u96 96),(R (R Z6854 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6943,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1196,Z2842,(R Z4650 u112 112)⟩,⟨⟨(R u71 Z329 71),Z7431,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1741,(R (R Z3258 u125 125) u128 128),Z4898⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z7830 u52 52) u116 116),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z2062,Z3579,(R (R Z5279 u86 86) u107 107)⟩,⟨(R u65 Z843 65),Z2463,Z3990,(R Z5843 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7074,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4744 u78 78) u112 112)⟩,⟨⟨(R u71 Z363 71),(R (R Z7486 u52 52) u116 116),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1819,Z3351,(R Z4962 u78 78)⟩,⟨(R Z647 u78 78),(R u121 Z2128 121),Z3696,(R Z5461 u102 102)⟩,⟨(R (R Z915 u86 86) u90 90),(R u121 Z2551 121),(R (R Z4086 u78 78) u107 107),Z6745⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z7192 u28 28),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1443 u90 90) u96 96),(R u121 Z2962 121),(R Z4806 u112 112)⟩,⟨⟨(R u65 Z421 65),(R (R Z7625 u52 52) u116 116),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1893,Z3417,(R (R Z5004 u78 78) u102 102)⟩,⟨Z728,(R u108 Z2288 108),Z3789,(R (R Z5635 u96 96) u112 112)⟩,⟨(R (R u84 Z1018 84) u116 116),Z2629,Z4322,Z6815⟩⟩,⟨⟨⟨Z268,Z7273,Z268,Z268⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z3055 121),(R Z4868 u107 107)⟩,⟨⟨Z503,(R Z7749 u28 28),Z503,Z503⟩,(R u71 Z2012 71),Z3500,(R (R Z5038 u78 78) u112 112)⟩,⟨Z771,(R u62 (R u46 Z2368 46) 62),Z3863,(R (R Z5733 u102 102) u112 112)⟩,⟨(R u7 Z1139 7),(R (R Z2744 u54 54) u61 61),(R Z4486 u112 112),(R (R Z6867 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6882,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1158 71),(R (R Z2766 u118 118) u125 125),(R Z4524 u102 102)⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z7299,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,(R u1 Z1668 1),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4876 u112 112)⟩,⟨⟨Z522,(R (R (R Z7761 u28 28) u52 52) u116 116),Z522,Z522⟩,(R u71 Z2021 71),Z3545,(R Z5043 u78 78)⟩,⟨Z778,Z2409,Z3880,(R Z5745 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1232 u86 86) u96 96),Z2856,(R Z4666 u112 112)⟩,⟨⟨Z334,(R Z7450 u28 28),Z334,Z334⟩,(R Z1761 u102 102),Z3318,(R (R Z4933 u78 78) u86 86)⟩,⟨⟨(R u108 Z582 108),(R (R Z7848 u52 52) u116 116),(R u108 Z582 108),(R u108 Z582 108)⟩,(R Z2081 u112 112),Z3616,(R (R Z5368 u90 90) u102 102)⟩,⟨(R u65 Z853 65),(R u57 Z2512 57),(R Z4022 u112 112),(R Z5848 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7093 u52 52) u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1365 u28 28),(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z4749 u78 78)⟩,⟨⟨(R u71 Z368 71),Z7549,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1842 u44 44) u52 52),Z3372,(R (R Z4983 u78 78) u96 96)⟩,⟨(R u46 Z665 46),Z2200,Z3754,(R Z5590 u96 96)⟩,⟨(R Z940 u20 20),(R (R Z2584 u52 52) u58 58),(R (R Z4226 u86 86) u112 112),Z6761⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z7213 u52 52) u116 116),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1553,(R u57 Z3021 57),(R Z4832 u96 96)⟩,⟨⟨(R u65 Z430 65),(R Z7694 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1921 u102 102),Z3428,(R (R Z5009 u78 78) u102 102)⟩,⟨(R u71 Z746 71),Z2310,Z3829,(R Z5655 u102 102)⟩,⟨Z1023,Z2655,Z4362,(R Z6840 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6902,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1167 71),Z2825,(R Z4535 u102 102)⟩,⟨⟨(R u71 Z320 71),(R (R Z7375 u52 52) u116 116),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u65 Z1695 65),(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z4885 u112 112)⟩,⟨⟨(R Z544 u107 107),(R (R Z7801 u52 52) u116 116),(R Z544 u107 107),(R Z544 u107 107)⟩,Z2038,Z3566,(R Z5218 u86 86)⟩,⟨(R (R Z809 u96 96) u112 112),Z2443,Z3885,(R (R Z5799 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7043 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 (R u93 Z1274 93) 121),Z2862,Z4730⟩,⟨⟨(R u7 Z339 7),(R (R Z7466 u52 52) u116 116),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1788,Z3325,(R (R Z4944 u78 78) u90 90)⟩,⟨(R u108 Z590 108),(R u57 Z2097 57),Z3642,(R Z5394 u90 90)⟩,⟨Z869,(R u121 Z2538 121),Z4046,Z6716⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7134 u28 28),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1390,(R u57 Z2946 57),(R (R Z4777 u86 86) u112 112)⟩,⟨⟨(R u1 Z389 1),(R Z7594 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u108 Z1849 108),Z3384,(R (R Z4987 u78 78) u96 96)⟩,⟨(R u7 Z710 7),Z2208,Z3763,(R (R Z5602 u96 96) u102 102)⟩,⟨(R u84 Z998 84),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z4262 u90 90) u96 96),(R Z6783 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7248 u28 28),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1577 u29 29),(R u57 Z3031 57),(R Z4837 u96 96)⟩,⟨⟨Z443,(R Z7734 u28 28),Z443,Z443⟩,(R u7 Z1984 7),Z3445,(R (R Z5023 u78 78) u107 107)⟩,⟨Z758,(R (R Z2345 u110 110) u125 125),Z3837,(R (R (R Z5718 u102 102) u107 107) u112 112)⟩,⟨Z1077,(R Z2661 u116 116),(R (R Z4434 u96 96) u107 107),(R (R (R Z6846 u28 28) u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6930 u52 52) u116 116),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1175 71),Z2836,(R Z4618 u107 107)⟩,⟨⟨(R u71 Z326 71),Z7420,(R u71 Z326 71),(R u71 Z326 71)⟩,(R u65 Z1704 65),(R (R Z3233 u61 61) u64 64),Z4889⟩,⟨⟨Z548,(R (R Z7817 u52 52) u116 116),Z548,Z548⟩,Z2047,Z3574,(R (R Z5251 u86 86) u112 112)⟩,⟨(R u1 Z825 1),(R (R Z2452 u107 107) u112 112),Z3967,(R Z5821 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7061,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2876,(R (R Z4738 u78 78) u96 96)⟩,⟨⟨(R u7 Z343 7),(R (R Z7477 u52 52) u116 116),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1816 u107 107),Z3337,(R (R Z4955 u78 78) u102 102)⟩,⟨(R u93 Z637 93),(R u121 (R u106 Z2117 106) 121),Z3658,(R Z5435 u96 96)⟩,⟨Z884,(R u121 Z2547 121),(R (R Z4078 u78 78) u102 102),Z6733⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z7165 u52 52) u116 116),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1428 84),(R u121 Z2956 121),(R (R Z4788 u90 90) u102 102)⟩,⟨⟨(R u1 Z402 1),Z7615,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u108 Z1862 108),Z3412,(R (R Z4991 u78 78) u102 102)⟩,⟨(R u7 Z720 7),(R u108 (R u106 Z2282 106) 108),Z3782,(R Z5626 u96 96)⟩,⟨(R u84 Z1008 84),Z2613,(R Z4306 u90 90),(R (R Z6791 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u93 Z1595 93),(R u121 Z3045 121),(R (R Z4852 u102 102) u112 112)⟩,⟨⟨(R u106 Z481 106),(R Z7745 u28 28),(R u106 Z481 106),(R u106 Z481 106)⟩,(R u7 Z1997 7),Z3471,(R Z5034 u78 78)⟩,⟨Z768,(R u62 (R u46 Z2358 46) 62),Z3860,(R Z5729 u102 102)⟩,⟨(R (R Z1098 u30 30) u54 54),Z2719,(R Z4466 u96 96),(R (R Z6861 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6944 u52 52) u116 116),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1197,Z2843,(R Z4654 u112 112)⟩,⟨⟨(R u71 Z330 71),Z7437,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u106 Z1746 106),(R (R Z3259 u125 125) u128 128),(R (R (R Z4924 u78 78) u86 86) u96 96)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z7832 u52 52) u116 116),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z2075,Z3609,(R (R Z5282 u86 86) u107 107)⟩,⟨(R u65 Z845 65),(R u46 Z2469 46),(R Z3998 u96 96),(R Z5844 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7075,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1341,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4745 u78 78)⟩,⟨⟨(R u71 Z364 71),(R (R Z7488 u52 52) u116 116),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1822,Z3352,(R Z4963 u78 78)⟩,⟨Z653,(R u108 (R u106 Z2164 106) 108),Z3716,(R Z5476 u107 107)⟩,⟨Z917,Z2556,(R Z4092 u78 78),(R (R Z6746 u52 52) u116 116)⟩⟩,⟨⟨⟨Z141,Z7195,Z141,Z141⟩,(R u94 (R u93 Z1475 93) 94),(R (R (R u121 Z2964 121) u122 122) u125 125),Z4807⟩,⟨⟨(R u65 Z422 65),(R (R Z7630 u52 52) u116 116),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1908,Z3422,(R (R (R Z5005 u78 78) u102 102) u112 112)⟩,⟨(R u71 Z733 71),(R (R u108 (R Z2293 u107 107) 108) u112 112),Z3792,(R (R Z5636 u96 96) u112 112)⟩,⟨(R (R u84 Z1019 84) u116 116),Z2632,(R Z4326 u102 102),(R (R Z6816 u52 52) u116 116)⟩⟩,⟨⟨⟨Z269,Z7275,Z269,Z269⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z3057 121),(R (R Z4869 u107 107) u112 112)⟩,⟨⟨Z512,(R Z7751 u28 28),Z512,Z512⟩,(R u71 Z2013 71),Z3501,(R (R Z5039 u78 78) u112 112)⟩,⟨Z774,Z2401,Z3864,(R (R Z5734 u102 102) u112 112)⟩,⟨(R u7 Z1141 7),Z2757,Z4494,(R (R Z6872 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6883 u52 52) u116 116),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1161 71),(R (R Z2767 u118 118) u125 125),(R (R Z4526 u102 102) u112 112)⟩,⟨⟨(R u7 Z317 7),Z7300,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u65 Z1689 65),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4882⟩,⟨⟨Z540,(R (R (R Z7766 u28 28) u52 52) u116 116),Z540,Z540⟩,(R u71 Z2022 71),Z3547,(R Z5044 u78 78)⟩,⟨Z780,Z2413,Z3881,(R Z5748 u102 102)⟩⟩,⟨⟨⟨Z35,Z7017,Z35,Z35⟩,Z1235,Z2857,(R Z4670 u112 112)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1773,Z3319,(R (R Z4937 u78 78) u90 90)⟩,⟨⟨Z583,(R (R Z7852 u52 52) u116 116),Z583,Z583⟩,(R (R Z2082 u102 102) u112 112),Z3619,(R (R Z5369 u90 90) u102 102)⟩,⟨(R u65 Z854 65),(R u57 Z2518 57),Z4030,(R Z5851 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7104,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1373,(R (R Z2927 u116 116) u118 118),(R Z4750 u78 78)⟩,⟨⟨(R u71 Z369 71),(R (R Z7550 u52 52) u116 116),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1843 u44 44) u52 52),Z3373,(R (R (R Z4984 u78 78) u96 96) u112 112)⟩,⟨(R Z673 u30 30),Z2202,Z3756,(R (R Z5591 u96 96) u112 112)⟩,⟨(R Z942 u20 20),(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4229 u86 86),(R (R Z6762 u52 52) u116 116)⟩⟩,⟨⟨⟨Z189,(R Z7217 u28 28),Z189,Z189⟩,Z1558,(R u57 Z3022 57),(R Z4834 u96 96)⟩,⟨⟨(R u65 Z431 65),(R (R Z7710 u52 52) u116 116),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1925,Z3430,(R (R Z5010 u78 78) u102 102)⟩,⟨(R u71 Z748 71),Z2334,Z3830,(R (R Z5656 u102 102) u112 112)⟩,⟨(R Z1049 u29 29),Z2658,Z4366,(R Z6841 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6907 u28 28),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u71 Z1171 71),Z2826,(R Z4550 u102 102)⟩,⟨⟨(R u71 Z321 71),(R (R Z7390 u52 52) u116 116),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u65 Z1698 65),Z3211,(R Z4886 u112 112)⟩,⟨⟨(R Z545 u107 107),(R (R Z7806 u52 52) u116 116),(R Z545 u107 107),(R Z545 u107 107)⟩,Z2041,Z3568,(R (R (R Z5240 u86 86) u96 96) u112 112)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z2448 u107 107) u112 112),Z3886,(R Z5811 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7048,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u121 Z1277 121),Z2863,(R (R Z4734 u78 78) u86 86)⟩,⟨⟨(R u7 Z340 7),Z7471,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1813 u107 107),Z3326,(R (R (R Z4945 u78 78) u90 90) u112 112)⟩,⟨(R u108 Z591 108),(R u57 Z2099 57),Z3649,(R (R Z5399 u90 90) u112 112)⟩,⟨Z873,(R u121 Z2541 121),(R (R Z4058 u78 78) u90 90),Z6724⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1391,(R u57 Z2947 57),(R Z4778 u86 86)⟩,⟨⟨(R u1 Z392 1),Z7602,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u108 Z1855 108),Z3385,(R (R Z4988 u78 78) u96 96)⟩,⟨(R u7 Z714 7),(R Z2210 u44 44),Z3775,(R (R Z5603 u96 96) u102 102)⟩,⟨(R u84 Z1001 84),(R (R Z2610 u116 116) u122 122),(R Z4266 u90 90),Z6786⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7249 u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u93 Z1591 93),(R u57 Z3032 57),(R Z4838 u102 102)⟩,⟨⟨Z452,(R Z7738 u28 28),Z452,Z452⟩,(R u7 Z1987 7),Z3452,(R (R Z5024 u78 78) u107 107)⟩,⟨Z759,(R (R Z2346 u110 110) u125 125),Z3854,(R (R Z5722 u102 102) u107 107)⟩,⟨Z1079,(R Z2662 u116 116),(R (R Z4442 u96 96) u112 112),(R Z6847 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6938,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,Z2837,(R Z4622 u112 112)⟩,⟨⟨(R u71 Z327 71),(R (R Z7421 u52 52) u116 116),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1712,(R (R Z3234 u61 61) u64 64),Z4890⟩,⟨⟨Z551,(R (R Z7821 u52 52) u116 116),Z551,Z551⟩,Z2052,Z3575,(R (R (R Z5259 u86 86) u102 102) u107 107)⟩,⟨(R u1 Z827 1),(R u46 Z2456 46),Z3971,(R Z5822 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7066 u52 52) u116 116),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2877,(R (R Z4740 u78 78) u102 102)⟩,⟨⟨(R u7 Z344 7),Z7480,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1817 u107 107),Z3339,(R (R Z4959 u78 78) u112 112)⟩,⟨(R u93 Z641 93),(R u121 (R u106 Z2119 106) 121),Z3665,(R (R Z5436 u96 96) u112 112)⟩,⟨(R u84 Z894 84),(R u121 Z2548 121),(R (R Z4079 u78 78) u102 102),(R Z6738 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7190,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1429 84),(R u121 Z2957 121),(R (R Z4792 u90 90) u112 112)⟩,⟨⟨(R u65 Z415 65),(R (R Z7616 u52 52) u116 116),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1867 u116 116),Z3413,(R (R Z4995 u78 78) u112 112)⟩,⟨(R u7 Z723 7),(R u108 (R u106 Z2283 106) 108),Z3783,(R (R Z5632 u96 96) u112 112)⟩,⟨(R u84 Z1010 84),Z2625,(R Z4310 u90 90),Z6803⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z7262,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1597,(R u121 Z3046 121),(R Z4853 u102 102)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z7746 u28 28) u52 52) u116 116),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,(R u71 Z2007 71),Z3472,(R (R Z5036 u78 78) u112 112)⟩,⟨Z769,(R u62 (R u46 Z2362 46) 62),Z3861,(R Z5731 u102 102)⟩,⟨(R (R Z1100 u30 30) u54 54),Z2735,(R Z4470 u102 102),Z6864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6957 u52 52) u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1205 u20 20),Z2852,(R Z4655 u112 112)⟩,⟨⟨(R u71 Z331 71),Z7441,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u106 Z1752 106),(R (R Z3260 u125 125) u128 128),(R (R (R Z4926 u78 78) u86 86) u102 102)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z7835 u52 52) u116 116),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R Z2077 u102 102) u112 112),Z3613,(R (R Z5285 u86 86) u112 112)⟩,⟨(R u65 Z847 65),(R (R Z2479 u44 44) u64 64),Z4002,(R Z5845 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7077,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1358,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4746 u78 78)⟩,⟨⟨(R u71 Z365 71),(R (R Z7510 u52 52) u116 116),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1825,Z3353,(R (R Z4979 u78 78) u96 96)⟩,⟨Z654,(R u106 Z2171 106),Z3718,Z5482⟩,⟨Z932,Z2570,(R (R Z4094 u78 78) u112 112),(R Z6754 u28 28)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z7197,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u94 (R u93 Z1479 93) 94),Z3018,Z4809⟩,⟨⟨(R u65 Z424 65),(R (R Z7641 u52 52) u116 116),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1911,Z3424,(R (R Z5006 u78 78) u102 102)⟩,⟨(R u71 Z739 71),Z2295,Z3803,(R (R Z5637 u96 96) u112 112)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z2634 u52 52),(R Z4334 u107 107),Z6818⟩⟩,⟨⟨⟨Z270,(R (R Z7276 u52 52) u116 116),Z270,Z270⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z3059 121),(R Z4870 u107 107)⟩,⟨⟨Z514,(R (R (R Z7752 u28 28) u52 52) u116 116),Z514,Z514⟩,(R u71 Z2016 71),Z3505,(R (R Z5040 u78 78) u112 112)⟩,⟨Z775,Z2402,Z3866,(R (R Z5735 u102 102) u112 112)⟩,⟨(R u7 Z1146 7),Z2758,Z4506,Z6875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13848 ok13848)
